//! Checked row views and independent ordered reductions.

use super::{CANONICAL_NAN, ReductionError};

#[cfg(feature = "simd")]
mod lanes;

/// An immutable, checked rectangular view of binary64 rows.
///
/// Element `(row, column)` is `data[row * row_stride + column * column_stride]`.
/// Construction establishes that every element is addressable without integer
/// overflow; evaluation does not repeat that validation. Strides count elements,
/// not bytes. Zero strides explicitly repeat inputs; read-only rows may overlap.
/// Negative strides are not represented. Slice the input to select an origin.
///
/// This is a reduction input, not an owning matrix. It allocates nothing and
/// may be reused with multiple outputs or shared dot-product vectors.
///
/// The immutable borrow prevents stale validation and input/output aliasing:
///
/// ```compile_fail
/// use morphiq_numerics::reduce::{RowBatch, sum_rows_into};
/// let mut data = [1.0, 2.0];
/// let rows = RowBatch::row_major(&data, 2, 1).unwrap();
/// sum_rows_into(rows, &mut data).unwrap();
/// ```
#[derive(Clone, Copy, Debug)]
pub struct RowBatch<'a> {
    data: &'a [f64],
    rows: usize,
    columns: usize,
    row_stride: usize,
    column_stride: usize,
}

/// Complete pair rows borrowed from one original owner, including every
/// imaginary partner. Only the checked view owner can create this capability.
pub(crate) struct NativePairRows<'a> {
    data: &'a [f64],
    row_stride: usize,
    columns: usize,
}

impl<'a> NativePairRows<'a> {
    #[inline]
    pub(crate) fn columns(&self) -> usize {
        self.columns
    }

    #[inline]
    pub(crate) fn row(&self, row: usize) -> &'a [f64] {
        let start = row * self.row_stride;
        &self.data[start..start + 2 * self.columns]
    }
}

/// One original column-major component span. Two components are admitted
/// independently, so their backing allocations and origins need not agree.
#[derive(Clone, Copy)]
pub(crate) struct ColumnMajorRows<'a> {
    data: &'a [f64],
    rows: usize,
    columns: usize,
}

impl<'a> ColumnMajorRows<'a> {
    #[inline]
    pub(crate) fn rows(self) -> usize {
        self.rows
    }

    #[inline]
    pub(crate) fn columns(self) -> core::slice::ChunksExact<'a, f64> {
        self.data.chunks_exact(self.rows)
    }

    /// The number of logical columns.
    #[inline]
    pub(crate) fn column_count(self) -> usize {
        self.columns
    }

    /// Every row's element of one logical column, `column < column_count()`.
    #[inline]
    pub(crate) fn column(self, column: usize) -> &'a [f64] {
        &self.data[column * self.rows..][..self.rows]
    }

    #[inline]
    pub(crate) fn view(self) -> RowBatch<'a> {
        RowBatch {
            data: self.data,
            rows: self.rows,
            columns: self.columns,
            row_stride: 1,
            column_stride: self.rows,
        }
    }
}

impl<'a> RowBatch<'a> {
    /// Borrow an entire row-major buffer with exactly `rows * columns` elements.
    ///
    /// # Errors
    /// [`ReductionError::Shape`] for a size mismatch or dimension-product overflow.
    #[inline]
    pub fn row_major(data: &'a [f64], rows: usize, columns: usize) -> Result<Self, ReductionError> {
        Self::contiguous(data, rows, columns, columns, 1)
    }

    /// Borrow an entire column-major buffer with exactly `rows * columns` elements.
    ///
    /// Independent rows are adjacent at each column, which permits contiguous
    /// SIMD loading without changing any row's accumulation order.
    ///
    /// # Errors
    /// [`ReductionError::Shape`] for a size mismatch or dimension-product overflow.
    #[inline]
    pub fn column_major(
        data: &'a [f64],
        rows: usize,
        columns: usize,
    ) -> Result<Self, ReductionError> {
        Self::contiguous(data, rows, columns, 1, rows)
    }

    #[inline]
    fn contiguous(
        data: &'a [f64],
        rows: usize,
        columns: usize,
        row_stride: usize,
        column_stride: usize,
    ) -> Result<Self, ReductionError> {
        if rows.checked_mul(columns) != Some(data.len()) {
            return Err(ReductionError::Shape);
        }
        Self::strided(data, rows, columns, row_stride, column_stride)
    }

    /// Borrow a strided view; unused padding and trailing storage are permitted.
    ///
    /// No elements are accessed when either dimension is zero, including when
    /// strides are very large. For a nonempty view, the last logical offset
    /// must be representable and strictly below `data.len()`. Zero strides
    /// permit repeated rows/components without duplicating storage.
    ///
    /// # Errors
    /// [`ReductionError::Shape`] if any required offset overflows or is outside
    /// the supplied slice. Validation is O(1) and does not inspect input values.
    #[inline]
    pub fn strided(
        data: &'a [f64],
        rows: usize,
        columns: usize,
        row_stride: usize,
        column_stride: usize,
    ) -> Result<Self, ReductionError> {
        if rows != 0 && columns != 0 {
            let last = (rows - 1)
                .checked_mul(row_stride)
                .and_then(|r| (columns - 1).checked_mul(column_stride)?.checked_add(r));
            if !last.is_some_and(|last| last < data.len()) {
                return Err(ReductionError::Shape);
            }
        }
        Ok(Self {
            data,
            rows,
            columns,
            row_stride,
            column_stride,
        })
    }

    /// Number of independent reductions (and required output elements).
    #[must_use]
    pub const fn rows(self) -> usize {
        self.rows
    }

    /// Number of terms in each row.
    #[must_use]
    pub const fn columns(self) -> usize {
        self.columns
    }

    #[inline]
    pub(crate) fn value(self, row: usize, column: usize) -> f64 {
        self.data[row * self.row_stride + column * self.column_stride]
    }

    /// Minimal borrowed span of a logical row and its element stride.
    /// Callers establish `row < rows`; construction already checked the extent.
    #[inline]
    pub(crate) fn row_storage(self, row: usize) -> (&'a [f64], usize) {
        if self.columns == 0 {
            return (&self.data[..0], self.column_stride);
        }
        let start = row * self.row_stride;
        let end = start + (self.columns - 1) * self.column_stride + 1;
        (&self.data[start..end], self.column_stride)
    }

    /// Borrow the first logical row when its components are contiguous.
    #[inline]
    pub(crate) fn first_contiguous_row(self) -> Option<&'a [f64]> {
        if self.rows != 0 && self.column_stride == 1 {
            self.data.get(..self.columns)
        } else {
            None
        }
    }

    /// A complete pair row, borrowed only from this view's original storage.
    /// Address equality checks the imaginary origin; it never grants access
    /// beyond either borrow. Minimal 2*n-1 real spans deliberately return None.
    #[inline]
    pub(crate) fn native_pair_row(self, imaginary: RowBatch<'_>, row: usize) -> Option<&'a [f64]> {
        if self.rows != imaginary.rows
            || self.columns != imaginary.columns
            || row >= self.rows
            || self.columns == 0
            || self.column_stride != 2
            || imaginary.column_stride != 2
        {
            return None;
        }
        // The local row guard plus construction's checked extent prove both
        // row-start products fit and address the original component storage.
        // The extra partner extent is a new capability and still needs checks.
        let start = row * self.row_stride;
        let end = start.checked_add(self.columns.checked_mul(2)?)?;
        let pairs = self.data.get(start..end)?;
        let imaginary_first = &imaginary.data[row * imaginary.row_stride];
        core::ptr::eq(&pairs[1], imaginary_first).then_some(pairs)
    }

    /// Resolve the pair geometry once for every row, including overlapping
    /// and broadcast rows. Matching addresses never extend the real borrow.
    #[inline]
    pub(crate) fn native_pair_rows(self, imaginary: RowBatch<'_>) -> Option<NativePairRows<'a>> {
        if self.rows == 0
            || self.columns == 0
            || self.rows != imaginary.rows
            || self.columns != imaginary.columns
            || self.row_stride != imaginary.row_stride
            || self.column_stride != 2
            || imaginary.column_stride != 2
        {
            return None;
        }
        let end = (self.rows - 1)
            .checked_mul(self.row_stride)?
            .checked_add(self.columns.checked_mul(2)?)?;
        let data = self.data.get(..end)?;
        if !core::ptr::eq(&data[1], &imaginary.data[0]) {
            return None;
        }
        Some(NativePairRows {
            data,
            row_stride: self.row_stride,
            columns: self.columns,
        })
    }

    #[inline]
    pub(crate) fn column_major_rows(self) -> Option<ColumnMajorRows<'a>> {
        if self.row_stride != 1 || self.column_stride != self.rows {
            return None;
        }
        let data = self.data.get(..self.rows.checked_mul(self.columns)?)?;
        Some(ColumnMajorRows {
            data,
            rows: self.rows,
            columns: self.columns,
        })
    }
}

/// Write each row's [`super::sum`] result, bit for bit.
///
/// Add from the first term left to right. An empty row produces `+0`, while a
/// singleton `-0` stays negative. NaNs use the first original row payload.
/// Work is O(rows * columns + rows), with constant bounded stack storage and no
/// allocation or packing. With `simd`, lanes evaluate independent rows, not a
/// reduction tree. The scalar error bound applies separately to every row.
///
/// # Errors
/// [`ReductionError::Shape`] if `out.len() != rows.rows()`, before any write.
///
/// ```
/// use morphiq_numerics::reduce::{RowBatch, sum_rows_into};
/// let rows = RowBatch::row_major(&[1.0, 2.0, 3.0, 4.0], 2, 2).unwrap();
/// let mut out = [0.0; 2];
/// sum_rows_into(rows, &mut out).unwrap();
/// assert_eq!(out, [3.0, 7.0]);
/// ```
pub fn sum_rows_into(rows: RowBatch<'_>, out: &mut [f64]) -> Result<(), ReductionError> {
    evaluate(rows, Sum, out)
}

/// Dot every row with one shared vector, preserving [`super::dot`]'s bits.
///
/// Products and additions round separately; no FMA accumulation. A NaN result
/// uses the first input NaN by column, row operand before shared-vector operand,
/// unchanged; an arithmetic-created NaN is canonical. Each row has the scalar
/// bound and its hypotheses. Inputs may overlap, since both are immutable.
///
/// # Errors
/// [`ReductionError::Shape`] for a shared-vector/column or output/row length
/// mismatch. The entire output stays unchanged.
pub fn dot_rows_into(
    rows: RowBatch<'_>,
    shared: &[f64],
    out: &mut [f64],
) -> Result<(), ReductionError> {
    if shared.len() != rows.columns {
        return Err(ReductionError::Shape);
    }
    evaluate(rows, Dot(shared), out)
}

/// Write each row's [`super::sum_squares`] result, bit for bit.
///
/// Each square and each ordered addition round separately, with the scalar
/// bound and its hypotheses. Empty rows produce positive zero.
///
/// # Errors
/// [`ReductionError::Shape`] if the output length differs from the row count,
/// leaving the entire output unchanged.
pub fn sum_squares_rows_into(rows: RowBatch<'_>, out: &mut [f64]) -> Result<(), ReductionError> {
    evaluate(rows, Squares, out)
}

/// Write each row's [`super::max_abs`] result, bit for bit.
///
/// Empty/all-zero rows produce `+0`. A NaN anywhere returns the first original
/// NaN in that row, unchanged, including its sign and signaling payload.
/// NaNs are not omitted. Finite maxima and infinite magnitudes are exact.
///
/// # Errors
/// [`ReductionError::Shape`] if the output length differs from the row count,
/// leaving the entire output unchanged.
pub fn max_abs_rows_into(rows: RowBatch<'_>, out: &mut [f64]) -> Result<(), ReductionError> {
    evaluate(rows, Maximum, out)
}

/// Write each row's [`super::complex_energy`] result from two component views.
///
/// The views have equal logical shapes, but can have different storage and
/// strides. Real precedes imaginary for NaNs at the same column. Each row uses
/// separately rounded squares, pair addition, and left-to-right accumulation,
/// with the existing complex-energy bound, including its underflow term.
///
/// Split and interleaved storage require no packing. Native pair arrays can
/// be borrowed through safe `as_flattened()`:
///
/// ```
/// use morphiq_numerics::reduce::{RowBatch, complex_energy_rows_into};
/// let pairs = [[3.0, 4.0], [0.0, 0.0], [5.0, 12.0], [0.0, 0.0]];
/// let data = pairs.as_flattened();
/// let re = RowBatch::strided(data, 2, 2, 4, 2).unwrap();
/// let im = RowBatch::strided(&data[1..], 2, 2, 4, 2).unwrap();
/// let mut out = [0.0; 2];
/// complex_energy_rows_into(re, im, &mut out).unwrap();
/// assert_eq!(out, [25.0, 169.0]);
/// ```
///
/// # Errors
/// [`ReductionError::Shape`] if component shapes differ or the output length
/// differs from the row count. The entire output stays unchanged.
pub fn complex_energy_rows_into(
    real: RowBatch<'_>,
    imaginary: RowBatch<'_>,
    out: &mut [f64],
) -> Result<(), ReductionError> {
    if real.rows != imaginary.rows || real.columns != imaginary.columns {
        return Err(ReductionError::Shape);
    }
    evaluate(real, Complex(imaginary), out)
}

// Private, fixed operations, not a callback-defined map/reduce API. The public
// boundary validates secondary shapes before constructing these kernel inputs.
trait Operation {
    // Sum's measured bottleneck is its dependent additions. Keep other
    // operations on their existing schedule until separately qualified.
    #[cfg(feature = "simd")]
    const INTERLEAVE_PACKETS: bool = false;

    fn term(&self, value: f64, row: usize, column: usize) -> f64;

    fn contiguous(&self, _rows: RowBatch<'_>, _out: &mut [f64]) -> bool {
        false
    }

    #[cfg(target_arch = "aarch64")]
    fn contiguous_tail(&self, rows: RowBatch<'_>, row: usize) -> f64
    where
        Self: Sized,
    {
        scalar_row(rows, self, row)
    }

    fn combine(&self, accumulated: f64, term: f64) -> f64 {
        accumulated + term
    }

    fn other(&self, _row: usize, _column: usize) -> Option<f64> {
        None
    }

    #[cfg(feature = "simd")]
    fn vector_term<K: morphiq_numerics_arch::Simd>(
        &self,
        k: K,
        value: K::F,
        row: usize,
        column: usize,
    ) -> K::F;

    #[cfg(feature = "simd")]
    #[inline(always)]
    fn vector_combine<K: morphiq_numerics_arch::Simd>(
        &self,
        k: K,
        accumulated: K::F,
        term: K::F,
    ) -> K::F {
        k.add(accumulated, term)
    }
}

struct Sum;
struct Squares;
struct Maximum;
struct Dot<'a>(&'a [f64]);
struct Complex<'a>(RowBatch<'a>);

impl Operation for Sum {
    #[cfg(feature = "simd")]
    const INTERLEAVE_PACKETS: bool = true;

    #[cfg(target_arch = "aarch64")]
    fn contiguous(&self, rows: RowBatch<'_>, out: &mut [f64]) -> bool {
        ordered_contiguous_rows(rows, self, out)
    }

    #[cfg(target_arch = "aarch64")]
    fn contiguous_tail(&self, rows: RowBatch<'_>, row: usize) -> f64 {
        super::sum(contiguous_row(rows, row))
    }

    #[inline]
    fn term(&self, value: f64, _: usize, _: usize) -> f64 {
        value
    }

    #[cfg(feature = "simd")]
    #[inline(always)]
    fn vector_term<K: morphiq_numerics_arch::Simd>(
        &self,
        _: K,
        value: K::F,
        _: usize,
        _: usize,
    ) -> K::F {
        value
    }
}

impl Operation for Squares {
    #[cfg(target_arch = "aarch64")]
    fn contiguous(&self, rows: RowBatch<'_>, out: &mut [f64]) -> bool {
        ordered_contiguous_rows(rows, self, out)
    }

    #[cfg(target_arch = "aarch64")]
    fn contiguous_tail(&self, rows: RowBatch<'_>, row: usize) -> f64 {
        super::sum_squares(contiguous_row(rows, row))
    }

    #[inline]
    fn term(&self, value: f64, _: usize, _: usize) -> f64 {
        value * value
    }

    #[cfg(feature = "simd")]
    #[inline(always)]
    fn vector_term<K: morphiq_numerics_arch::Simd>(
        &self,
        k: K,
        value: K::F,
        _: usize,
        _: usize,
    ) -> K::F {
        k.mul(value, value)
    }
}

impl Operation for Maximum {
    #[cfg(target_arch = "aarch64")]
    fn contiguous(&self, rows: RowBatch<'_>, out: &mut [f64]) -> bool {
        ordered_contiguous_rows(rows, self, out)
    }

    #[cfg(target_arch = "aarch64")]
    fn contiguous_tail(&self, rows: RowBatch<'_>, row: usize) -> f64 {
        super::max_abs(contiguous_row(rows, row))
    }

    #[cfg(not(target_arch = "aarch64"))]
    fn contiguous(&self, rows: RowBatch<'_>, out: &mut [f64]) -> bool {
        if rows.column_stride != 1 {
            return false;
        }
        // The checked view owns the extent, and evaluate owns the output shape.
        for (row, value) in out.iter_mut().enumerate() {
            let start = row * rows.row_stride;
            *value = super::max_abs(&rows.data[start..start + rows.columns]);
        }
        true
    }

    #[inline]
    fn term(&self, value: f64, _: usize, _: usize) -> f64 {
        value.abs()
    }

    #[inline]
    fn combine(&self, accumulated: f64, term: f64) -> f64 {
        // term() clears the sign, so encoding order is magnitude order, with
        // NaNs above infinity. finish() restores the first original NaN's bits.
        f64::from_bits(accumulated.to_bits().max(term.to_bits()))
    }

    #[cfg(feature = "simd")]
    #[inline(always)]
    fn vector_term<K: morphiq_numerics_arch::Simd>(
        &self,
        k: K,
        value: K::F,
        _: usize,
        _: usize,
    ) -> K::F {
        k.abs(value)
    }

    #[cfg(feature = "simd")]
    #[inline(always)]
    fn vector_combine<K: morphiq_numerics_arch::Simd>(
        &self,
        k: K,
        accumulated: K::F,
        term: K::F,
    ) -> K::F {
        let replace = k.or_m(
            k.not_m(k.le(term, k.splat(f64::INFINITY))),
            k.lt(accumulated, term),
        );
        k.select(replace, term, accumulated)
    }
}

impl Operation for Dot<'_> {
    #[cfg(target_arch = "aarch64")]
    fn contiguous(&self, rows: RowBatch<'_>, out: &mut [f64]) -> bool {
        ordered_contiguous_rows(rows, self, out)
    }

    #[cfg(target_arch = "aarch64")]
    fn contiguous_tail(&self, rows: RowBatch<'_>, row: usize) -> f64 {
        super::dot(contiguous_row(rows, row), self.0)
    }

    #[inline]
    fn term(&self, value: f64, _: usize, column: usize) -> f64 {
        value * self.0[column]
    }

    #[inline]
    fn other(&self, _: usize, column: usize) -> Option<f64> {
        Some(self.0[column])
    }

    #[cfg(feature = "simd")]
    #[inline(always)]
    fn vector_term<K: morphiq_numerics_arch::Simd>(
        &self,
        k: K,
        value: K::F,
        _: usize,
        column: usize,
    ) -> K::F {
        k.mul(value, k.splat(self.0[column]))
    }
}

impl Operation for Complex<'_> {
    #[cfg(target_arch = "aarch64")]
    fn contiguous(&self, rows: RowBatch<'_>, out: &mut [f64]) -> bool {
        if self.0.column_stride != 1 {
            return false;
        }
        ordered_contiguous_rows(rows, self, out)
    }

    #[cfg(target_arch = "aarch64")]
    fn contiguous_tail(&self, rows: RowBatch<'_>, row: usize) -> f64 {
        super::complex_energy(
            contiguous_row(rows, row)
                .iter()
                .zip(contiguous_row(self.0, row))
                .map(|(&re, &im)| [re, im]),
        )
    }

    #[inline]
    fn term(&self, value: f64, row: usize, column: usize) -> f64 {
        let imaginary = self.0.value(row, column);
        value * value + imaginary * imaginary
    }

    #[inline]
    fn other(&self, row: usize, column: usize) -> Option<f64> {
        Some(self.0.value(row, column))
    }

    #[cfg(feature = "simd")]
    #[inline(always)]
    fn vector_term<K: morphiq_numerics_arch::Simd>(
        &self,
        k: K,
        value: K::F,
        row: usize,
        column: usize,
    ) -> K::F {
        let imaginary = lanes::load(k, self.0, row, column);
        k.add(k.mul(value, value), k.mul(imaginary, imaginary))
    }
}

fn evaluate<O: Operation>(
    rows: RowBatch<'_>,
    operation: O,
    out: &mut [f64],
) -> Result<(), ReductionError> {
    if out.len() != rows.rows {
        return Err(ReductionError::Shape);
    }
    if rows.columns == 0 || rows.rows == 0 {
        out.fill(0.0);
        return Ok(());
    }
    if operation.contiguous(rows, out) {
        return Ok(());
    }
    #[cfg(feature = "simd")]
    lanes::evaluate(rows, operation, out);
    #[cfg(all(not(feature = "simd"), target_arch = "aarch64"))]
    scalar_rows(rows, &operation, out);
    #[cfg(all(not(feature = "simd"), not(target_arch = "aarch64")))]
    for (row, value) in out.iter_mut().enumerate() {
        *value = scalar_row(rows, &operation, row);
    }
    Ok(())
}

#[cfg(all(not(feature = "simd"), target_arch = "aarch64"))]
fn scalar_rows<O: Operation>(rows: RowBatch<'_>, operation: &O, out: &mut [f64]) {
    // Interleave independent rows, not partial sums of the same row. Strided
    // columns can reuse nearby input cache lines without packing the views.
    let (groups, tail) = out.as_chunks_mut::<4>();
    for (group, output) in groups.iter_mut().enumerate() {
        let row = group * 4;
        let mut totals: [f64; 4] = core::array::from_fn(|offset| {
            operation.term(rows.value(row + offset, 0), row + offset, 0)
        });
        for column in 1..rows.columns {
            for (offset, total) in totals.iter_mut().enumerate() {
                *total = operation.combine(
                    *total,
                    operation.term(rows.value(row + offset, column), row + offset, column),
                );
            }
        }
        for (offset, (output, total)) in output.iter_mut().zip(totals).enumerate() {
            *output = finish(rows, operation, row + offset, total);
        }
    }
    let start = rows.rows - tail.len();
    for (offset, output) in tail.iter_mut().enumerate() {
        *output = scalar_row(rows, operation, start + offset);
    }
}

#[cfg(target_arch = "aarch64")]
fn contiguous_row(rows: RowBatch<'_>, row: usize) -> &[f64] {
    let start = row * rows.row_stride;
    &rows.data[start..start + rows.columns]
}

#[cfg(target_arch = "aarch64")]
fn ordered_contiguous_rows<O: Operation>(
    rows: RowBatch<'_>,
    operation: &O,
    out: &mut [f64],
) -> bool {
    if rows.column_stride != 1 {
        return false;
    }
    // Slicing establishes each row's extent once, outside the element loop.
    // Four independent scalar recurrences overlap addition latency without
    // gather checks, horizontal reductions or input-alignment assumptions.
    let (groups, tail) = out.as_chunks_mut::<4>();
    for (group, output) in groups.iter_mut().enumerate() {
        let row = group * 4;
        let (a, b, c, d) = (
            contiguous_row(rows, row),
            contiguous_row(rows, row + 1),
            contiguous_row(rows, row + 2),
            contiguous_row(rows, row + 3),
        );
        let (mut sa, mut sb, mut sc, mut sd) = (
            operation.term(a[0], row, 0),
            operation.term(b[0], row + 1, 0),
            operation.term(c[0], row + 2, 0),
            operation.term(d[0], row + 3, 0),
        );
        let (ap, at) = a[1..].as_chunks::<2>();
        let (bp, bt) = b[1..].as_chunks::<2>();
        let (cp, ct) = c[1..].as_chunks::<2>();
        let (dp, dt) = d[1..].as_chunks::<2>();
        // Consecutive loads can pair; each row still has one ordered accumulator.
        for (pair, (((a, b), c), d)) in ap.iter().zip(bp).zip(cp).zip(dp).enumerate() {
            let column = 1 + 2 * pair;
            sa = operation.combine(sa, operation.term(a[0], row, column));
            sb = operation.combine(sb, operation.term(b[0], row + 1, column));
            sc = operation.combine(sc, operation.term(c[0], row + 2, column));
            sd = operation.combine(sd, operation.term(d[0], row + 3, column));
            sa = operation.combine(sa, operation.term(a[1], row, column + 1));
            sb = operation.combine(sb, operation.term(b[1], row + 1, column + 1));
            sc = operation.combine(sc, operation.term(c[1], row + 2, column + 1));
            sd = operation.combine(sd, operation.term(d[1], row + 3, column + 1));
        }
        if let Some(&a) = at.first() {
            let column = rows.columns - 1;
            sa = operation.combine(sa, operation.term(a, row, column));
            sb = operation.combine(sb, operation.term(bt[0], row + 1, column));
            sc = operation.combine(sc, operation.term(ct[0], row + 2, column));
            sd = operation.combine(sd, operation.term(dt[0], row + 3, column));
        }
        output[0] = finish(rows, operation, row, sa);
        output[1] = finish(rows, operation, row + 1, sb);
        output[2] = finish(rows, operation, row + 2, sc);
        output[3] = finish(rows, operation, row + 3, sd);
    }
    // The remainder has fewer than four rows and uses the same row origin.
    let start = rows.rows - tail.len();
    for (offset, output) in tail.iter_mut().enumerate() {
        *output = operation.contiguous_tail(rows, start + offset);
    }
    true
}

fn scalar_row<O: Operation>(rows: RowBatch<'_>, operation: &O, row: usize) -> f64 {
    let mut total = operation.term(rows.value(row, 0), row, 0);
    for column in 1..rows.columns {
        total = operation.combine(total, operation.term(rows.value(row, column), row, column));
    }
    finish(rows, operation, row, total)
}

#[inline]
fn finish<O: Operation>(rows: RowBatch<'_>, operation: &O, row: usize, result: f64) -> f64 {
    if result.is_nan() {
        first_nan(rows, operation, row)
    } else {
        result
    }
}

#[cold]
fn first_nan<O: Operation>(rows: RowBatch<'_>, operation: &O, row: usize) -> f64 {
    for column in 0..rows.columns {
        let value = rows.value(row, column);
        if value.is_nan() {
            return value;
        }
        if let Some(value) = operation.other(row, column)
            && value.is_nan()
        {
            return value;
        }
    }
    f64::from_bits(CANONICAL_NAN)
}
