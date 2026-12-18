//! Borrowed squared energies with fixed grouping and per-output certificates.
//!
//! Thirty-two logical residues and an adjacent balanced merge define the bits,
//! independently of storage layout, SIMD width and enabled features. Products,
//! pair additions and accumulation additions round separately.
//! The opt-in [`complex_energy_fused`] uses a distinct component graph.
//!
//! For an admitted length, each finite tree result has the accelerated bound
//! in `docs/fast-reductions.md`. Other outputs use their existing ordered owner.
//! A finite ordered fallback need not satisfy the accelerated bound. Finiteness
//! of the returned value alone does not identify which guarantee applies.

use crate::reduce::{ColumnMajorRows, NativePairRows, ReductionError, RowBatch};
use morphiq_numerics_arch::{Simd, WithSimd};

mod fused;
mod lanes;

pub use fused::complex_energy_fused;

const PARTIALS: usize = 32;
// Exactly the common premise (K(n) + 2) * 2^-53 < 1, not a speed cutoff.
const MAX_LENGTH: u128 = (1_u128 << 58) - 256;

/// Independently certified squared distance and reference energy.
///
/// Unlike [`crate::reduce::EnergyPair`], these fields need not have ordered
/// reduction bits. Each field follows the piecewise contract of
/// [`distance_energy`]; failure of one certificate does not downgrade the other.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct EnergyPair {
    /// Squared distance, targeting the original exact differences.
    pub squared_distance: f64,
    /// Squared energy of `y`, independent of the values of `x`.
    pub reference_energy: f64,
}

#[inline]
fn supported_length(n: usize) -> bool {
    n as u128 <= MAX_LENGTH
}

#[inline]
fn merge(mut partials: [f64; PARTIALS]) -> f64 {
    for stride in [1, 2, 4, 8, 16] {
        for start in (0..PARTIALS).step_by(2 * stride) {
            partials[start] += partials[start + stride];
        }
    }
    partials[0]
}

#[inline]
fn distance_core(x: &[f64], y: &[f64]) -> EnergyPair {
    if x.len() <= PARTIALS + 1 {
        return morphiq_numerics_arch::dispatch(lanes::ShortDistance { x, y });
    }
    distance_core_long(x, y)
}

const HALF: usize = PARTIALS / 2;

/// Residues `LO..LO + HALF` of the blocks after the first, in block order.
///
/// The partials are rebuilt by value each block, not updated in place, so the
/// compiler keeps them in registers rather than in a stack array.
#[inline(always)]
fn accumulate_half<const LO: usize>(
    xr: &[[f64; PARTIALS]],
    yr: &[[f64; PARTIALS]],
    distance: &[f64; PARTIALS],
    energy: &[f64; PARTIALS],
) -> ([f64; HALF], [f64; HALF]) {
    let mut distance: [f64; HALF] = core::array::from_fn(|i| distance[LO + i]);
    let mut energy: [f64; HALF] = core::array::from_fn(|i| energy[LO + i]);
    for (x, y) in xr.iter().zip(yr) {
        distance = core::array::from_fn(|i| {
            let d = x[LO + i] - y[LO + i];
            distance[i] + d * d
        });
        energy = core::array::from_fn(|i| energy[i] + y[LO + i] * y[LO + i]);
    }
    (distance, energy)
}

#[inline]
fn distance_core_long(x: &[f64], y: &[f64]) -> EnergyPair {
    if lanes::TINY_ASSISTS && morphiq_numerics_arch::dispatch(lanes::LeadingTiny { x, y }) {
        return scaled_distance_core_long(x, y);
    }
    distance_core_long_plain(x, y)
}

/// A long row that starts with a tiny component (`lanes::ScaledLongDistance`).
#[cold]
#[inline(never)]
fn scaled_distance_core_long(x: &[f64], y: &[f64]) -> EnergyPair {
    morphiq_numerics_arch::dispatch(lanes::ScaledLongDistance { x, y })
        .unwrap_or_else(|| distance_core_long_plain(x, y))
}

#[inline(never)]
fn distance_core_long_plain(x: &[f64], y: &[f64]) -> EnergyPair {
    let (xb, xt) = x.as_chunks::<PARTIALS>();
    let (yb, yt) = y.as_chunks::<PARTIALS>();
    let (mut distance, mut energy) = if let Some((x, y)) = xb.first().zip(yb.first()) {
        (
            core::array::from_fn(|lane| {
                let d = x[lane] - y[lane];
                d * d
            }),
            core::array::from_fn(|lane| y[lane] * y[lane]),
        )
    } else {
        (
            core::array::from_fn(|lane| {
                if lane < x.len() {
                    let d = x[lane] - y[lane];
                    d * d
                } else {
                    0.0
                }
            }),
            core::array::from_fn(|lane| {
                if lane < y.len() {
                    y[lane] * y[lane]
                } else {
                    0.0
                }
            }),
        )
    };
    // Each residue still accumulates its terms in block order. Splitting the
    // residues into two passes changes no bits; it bounds the live partials
    // to what the narrowest x86 register file holds.
    let (xr, yr) = (
        xb.get(1..).unwrap_or_default(),
        yb.get(1..).unwrap_or_default(),
    );
    let low = accumulate_half::<0>(xr, yr, &distance, &energy);
    let high = accumulate_half::<HALF>(xr, yr, &distance, &energy);
    distance = core::array::from_fn(|lane| {
        if lane < HALF {
            low.0[lane]
        } else {
            high.0[lane - HALF]
        }
    });
    energy = core::array::from_fn(|lane| {
        if lane < HALF {
            low.1[lane]
        } else {
            high.1[lane - HALF]
        }
    });
    // With no full block, the short row was completely seeded above.
    if !xb.is_empty() {
        for lane in 0..PARTIALS {
            if lane < xt.len() {
                let d = xt[lane] - yt[lane];
                distance[lane] += d * d;
                energy[lane] += yt[lane] * yt[lane];
            }
        }
    }
    EnergyPair {
        squared_distance: merge(distance),
        reference_energy: merge(energy),
    }
}

fn ordered_pair(x: &[f64], y: &[f64]) -> Result<EnergyPair, ReductionError> {
    let pair = crate::reduce::distance_energy(x, y)?;
    Ok(EnergyPair {
        squared_distance: pair.squared_distance,
        reference_energy: pair.reference_energy,
    })
}

/// Squared distance and reference energy with independent fast certificates.
///
/// Form `RN(RN(x-y)^2)` and `RN(y*y)`. Accumulate each into its logical
/// index modulo 32, in order, then merge adjacent partials in five levels.
/// Empty inputs return positive zeros.
///
/// For `n <= 2^58-256`, a finite tree result selects that output's accelerated
/// bound. Any other output uses the corresponding ordered-owner result.
/// At most one shared ordered evaluation is performed. A NaN in `x`, for
/// example, does not replace certified reference energy with ordered energy.
/// Original NaN sign/signaling payloads and arithmetic-created NaNs follow the
/// existing ordered owner, bit for bit.
///
/// The public guarantee is piecewise: a finite fallback has the ordered
/// budget only under its own hypotheses, not the tighter fast budget. See
/// `docs/fast-reductions.md` for the domains and underflow allowances.
/// This does not promise [`crate::reduce::sum_squares`]`(y)`'s bits.
///
/// Work is O(n), with constant stack storage, no allocation or packing.
/// Inputs are borrowed immutably and may overlap. A NaN output costs one O(n)
/// payload scan; only an infinite output needs the O(n) ordered recomputation.
///
/// # Errors
///
/// [`ReductionError::Shape`] if lengths differ, before evaluation.
#[inline]
pub fn distance_energy(x: &[f64], y: &[f64]) -> Result<EnergyPair, ReductionError> {
    if x.len() != y.len() {
        return Err(ReductionError::Shape);
    }
    if x.is_empty() {
        return Ok(EnergyPair {
            squared_distance: 0.0,
            reference_energy: 0.0,
        });
    }
    // The first reference NaN fixes both owner results without evaluating
    // either tree. Distance selects x before y at the same logical index.
    // FastReduceScan.first_reference_nan_pair proves the entry equivalence.
    if y[0].is_nan() {
        return Ok(EnergyPair {
            squared_distance: if x[0].is_nan() { x[0] } else { y[0] },
            reference_energy: y[0],
        });
    }
    if let ([x0], [y0]) = (x, y) {
        // The two square terms are nonnegative, including +0 after underflow.
        // Adding their positive-zero siblings cannot change a non-NaN term.
        let difference = x0 - y0;
        let fast = EnergyPair {
            squared_distance: difference * difference,
            reference_energy: y0 * y0,
        };
        return Ok(finish_distance_pair(fast, x, y));
    }
    Ok(distance_energy_general(x, y))
}

// Keep the SIMD remainder and its stack storage outside the singleton entry.
// The public entry has checked equal lengths; private results carry no error tag.
#[inline(never)]
fn distance_energy_general(x: &[f64], y: &[f64]) -> EnergyPair {
    if !supported_length(x.len()) {
        return ordered_pair(x, y).expect("equal lengths checked by the public entry");
    }
    finish_distance_pair(distance_core(x, y), x, y)
}

#[inline(always)]
fn finish_distance_pair(fast: EnergyPair, x: &[f64], y: &[f64]) -> EnergyPair {
    if fast.squared_distance.is_finite() && fast.reference_energy.is_finite() {
        return fast;
    }
    pair_fallback(fast, x, y)
}

/// The ordered owner's result for each uncertified output of [`distance_energy`].
///
/// Every tree term is a square, or the positive-zero padding. When not NaN it
/// is nonnegative or `+inf`, and adding such values never creates a NaN. A NaN
/// tree output therefore has a NaN term, so the ordered owner's total is NaN
/// too, and that owner returns its first original NaN: `x` before `y` at each
/// index for the distance, `y` alone for the reference energy, or the
/// canonical NaN for `inf - inf`. Select it directly with the owner's own scan
/// (`FastReduceScan.pair_scan_entry_eq`). Only an infinite output needs the
/// ordered value, and one evaluation serves both outputs.
#[cold]
#[inline(never)]
fn pair_fallback(fast: EnergyPair, x: &[f64], y: &[f64]) -> EnergyPair {
    let mut pair = fast;
    if fast.squared_distance.is_nan() {
        pair.squared_distance = first_dense_pair_nan(x, y);
    }
    if fast.reference_energy.is_nan() {
        pair.reference_energy = first_dense_nan(y);
    }
    let distance_infinite = fast.squared_distance.is_infinite();
    let energy_infinite = fast.reference_energy.is_infinite();
    if distance_infinite || energy_infinite {
        let ordered = ordered_pair(x, y).expect("equal lengths checked by the public entry");
        if distance_infinite {
            pair.squared_distance = ordered.squared_distance;
        }
        if energy_infinite {
            pair.reference_energy = ordered.reference_energy;
        }
    }
    pair
}

fn complex_core(real: RowBatch<'_>, imaginary: RowBatch<'_>, row: usize) -> f64 {
    if real.columns() == 0 {
        return 0.0;
    }
    let (re, rs) = real.row_storage(row);
    let (im, is) = imaginary.row_storage(row);
    match (rs, is) {
        (1, 1) => complex_chunks::<1, 1>(re, im, real.columns()),
        (1, 2) => complex_chunks::<1, 2>(re, im, real.columns()),
        (2, 1) => complex_chunks::<2, 1>(re, im, real.columns()),
        (2, 2) => complex_chunks::<2, 2>(re, im, real.columns()),
        _ => {
            // Checked logical indices cover positive, zero and independent
            // strides uniformly. No cycling producer state or zip truncation
            // is needed for an immutable view with a known column count.
            let columns = real.columns();
            let term = |column| {
                let re = re[column * rs];
                let im = im[column * is];
                re * re + im * im
            };
            let mut partials =
                core::array::from_fn(|column| if column < columns { term(column) } else { 0.0 });
            for column in PARTIALS..columns {
                partials[column % PARTIALS] += term(column);
            }
            merge(partials)
        }
    }
}

fn component_parts<const STRIDE: usize>(
    storage: &[f64],
    columns: usize,
) -> (impl ExactSizeIterator<Item = &[f64]>, &[f64]) {
    let blocks = columns / PARTIALS;
    let tail = if columns.is_multiple_of(PARTIALS) {
        // A minimal strided span need not contain the physical one-past
        // offset columns*STRIDE. There is no tail input to address.
        &storage[..0]
    } else {
        &storage[blocks * PARTIALS * STRIDE..]
    };
    let blocks = (0..blocks).map(move |block| {
        let start = block * PARTIALS * STRIDE;
        // Only the last indexed component is required, not its partner.
        &storage[start..][..(PARTIALS - 1) * STRIDE + 1]
    });
    (blocks, tail)
}

fn complex_chunks<const RS: usize, const IS: usize>(
    real: &[f64],
    imaginary: &[f64],
    columns: usize,
) -> f64 {
    let (mut real, re_tail) = component_parts::<RS>(real, columns);
    let (mut imaginary, im_tail) = component_parts::<IS>(imaginary, columns);
    let mut partials = if let Some((re, im)) = real.next().zip(imaginary.next()) {
        core::array::from_fn(|lane| {
            let re = re[lane * RS];
            let im = im[lane * IS];
            re * re + im * im
        })
    } else {
        let mut terms = re_tail.iter().step_by(RS).zip(im_tail.iter().step_by(IS));
        return merge(core::array::from_fn(|_| {
            terms.next().map_or(0.0, |(&re, &im)| re * re + im * im)
        }));
    };
    for (re, im) in real.zip(imaginary) {
        for (lane, partial) in partials.iter_mut().enumerate() {
            let re = re[lane * RS];
            let im = im[lane * IS];
            *partial += re * re + im * im;
        }
    }
    for (lane, (&re, &im)) in re_tail
        .iter()
        .step_by(RS)
        .zip(im_tail.iter().step_by(IS))
        .enumerate()
    {
        partials[lane] += re * re + im * im;
    }
    merge(partials)
}

#[cold]
#[inline(never)]
fn ordered_complex_row(real: &RowBatch<'_>, imaginary: &RowBatch<'_>, row: usize) -> f64 {
    crate::reduce::complex_energy(
        (0..real.columns()).map(|column| [real.value(row, column), imaginary.value(row, column)]),
    )
}

/// Complex squared energy of one immutable vector of `[real, imaginary]` pairs.
///
/// Form separately rounded component squares and their rounded sum, accumulate
/// into 32 logical residues in order, then merge adjacent partials in five
/// levels. The result is bit-identical to [`complex_energy_rows_into`] on the
/// same logical row, independently of features or neighboring rows.
///
/// Empty input returns positive zero. For `n <= 2^58-256`, a finite tree result
/// selects the accelerated bound in `docs/fast-reductions.md`. Otherwise the
/// original ordered [`crate::reduce::complex_energy`] owner supplies the result
/// and its own budget, not the accelerated bound. First original NaN precedence
/// is pair index, real before imaginary, retaining sign and signaling payload.
///
/// The pair slice makes incomplete component pairs unrepresentable. Work is
/// O(n), with constant stack storage, no allocation, packing or input mutation.
/// A NaN result costs one payload scan; an infinite one, an ordered recomputation.
///
/// ```
/// assert_eq!(morphiq_numerics::fast::reduce::complex_energy(
///     &[[3.0, 4.0], [5.0, 12.0]]
/// ), 194.0);
/// ```
#[must_use]
#[inline]
pub fn complex_energy(pairs: &[[f64; 2]]) -> f64 {
    if pairs.is_empty() {
        return 0.0;
    }
    let storage = pairs.as_flattened();
    if !supported_length(pairs.len()) {
        return ordered_pair_row(storage);
    }
    run_single_pair(storage)
}

// Independent component adaptation has its own state and checked spans. Keep
// it out of the native-pair driver: that driver should not prepare these spans
// or reconstruct the checked view owners merely to support alternate layouts.
// This boundary carries no vector ABI; lanes::complex enters vectorize inside
// its selected row kernel's boundary. With runtime detection it inlines into
// `ComplexRows::with` instead, for the reason given at `lanes::short_entry`.
#[cfg_attr(all(target_arch = "x86_64", feature = "std"), inline(always))]
#[cfg_attr(not(all(target_arch = "x86_64", feature = "std")), inline(never))]
fn independent_complex_row<S: Simd>(
    s: S,
    real: &RowBatch<'_>,
    imaginary: &RowBatch<'_>,
    row: usize,
) -> f64 {
    let (re, rs) = real.row_storage(row);
    let (im, is) = imaginary.row_storage(row);
    let columns = real.columns();
    if rs == 1 && is == 1 {
        lanes::complex::<S, false>(s, re, im, columns)
    } else if S::LANES == 1 || columns == 0 {
        complex_core(*real, *imaginary, row)
    } else {
        use lanes::{ANY, TWO, UNIT};
        let (re, im) = ((re, rs), (im, is));
        match (rs, is) {
            (1, 2) => lanes::strided::<S, UNIT, TWO>(s, re, im, columns),
            (2, 1) => lanes::strided::<S, TWO, UNIT>(s, re, im, columns),
            (2, 2) => lanes::strided::<S, TWO, TWO>(s, re, im, columns),
            (1, _) => lanes::strided::<S, UNIT, ANY>(s, re, im, columns),
            (_, 1) => lanes::strided::<S, ANY, UNIT>(s, re, im, columns),
            (2, _) => lanes::strided::<S, TWO, ANY>(s, re, im, columns),
            (_, 2) => lanes::strided::<S, ANY, TWO>(s, re, im, columns),
            _ => lanes::strided::<S, ANY, ANY>(s, re, im, columns),
        }
    }
}

/// Complex squared energies from independently laid-out checked components.
///
/// Form `RN(RN(re*re)+RN(im*im))` at each logical column, then use the same
/// 32-residue/five-level merge as [`distance_energy`]. Strides, alignment,
/// neighboring rows and features do not change a row's selected bits.
/// Empty rows produce positive zero. No input-sized temporary or packing is
/// used; native pairs can use the existing safe flattened component views.
///
/// Each row independently uses its finite tree result when its column count
/// is at most `2^58-256`. Otherwise that row is evaluated by the ordered
/// [`crate::reduce::complex_energy`] owner. First original NaN precedence is
/// logical column order, real before imaginary. Original sign/signaling bits
/// are retained by that owner. A finite ordered fallback does not inherit the
/// accelerated error budget; see `docs/fast-reductions.md`.
///
/// Work is O(rows * columns + rows), with constant stack storage and no
/// allocation. A NaN row costs one payload scan; an infinite row, one ordered
/// recomputation.
///
/// # Errors
///
/// [`ReductionError::Shape`] for unequal component shapes or an output/row
/// length mismatch. All checks precede writes; the entire output is unchanged.
// Keep the checked facade visible to Rust callers so already-constructed view
// values need not cross another aggregate ABI. Arithmetic and independent
// adaptation retain their own callable boundaries below this facade.
#[cfg_attr(target_arch = "aarch64", inline(always))]
#[cfg_attr(not(target_arch = "aarch64"), inline)]
pub fn complex_energy_rows_into(
    real: RowBatch<'_>,
    imaginary: RowBatch<'_>,
    out: &mut [f64],
) -> Result<(), ReductionError> {
    if real.rows() != imaginary.rows()
        || real.columns() != imaginary.columns()
        || out.len() != real.rows()
    {
        return Err(ReductionError::Shape);
    }
    if real.columns() == 0 {
        out.fill(0.0);
        return Ok(());
    }
    // Keep a single contiguous result beside the public shape checks.
    // Unit column strides exclude the stride-two native-pair capability.
    if let [value] = out
        && supported_length(real.columns())
        && let Some((re, im)) = real
            .first_contiguous_row()
            .zip(imaginary.first_contiguous_row())
    {
        let fast = morphiq_numerics_arch::dispatch(SingleSplit { re, im });
        // SingleSplit already restored the original NaN payload.
        *value = if !fast.is_infinite() {
            fast
        } else {
            ordered_complex_row(&real, &imaginary, 0)
        };
        return Ok(());
    }
    run_complex_rows(&real, &imaginary, out);
    Ok(())
}

// The remaining layouts borrow the checked views. Keep pair and column
// planning out of the single contiguous path.
#[inline(never)]
fn run_complex_rows(real: &RowBatch<'_>, imaginary: &RowBatch<'_>, out: &mut [f64]) {
    if supported_length(real.columns()) {
        if let [value] = out {
            if let Some(pairs) = real.native_pair_row(*imaginary, 0) {
                *value = run_single_pair(pairs);
                return;
            }
        } else if let Some(pairs) = real.native_pair_rows(*imaginary) {
            run_pair_rows(pairs, out);
            return;
        }
        if let Some((real, imaginary)) = real.column_major_rows().zip(imaginary.column_major_rows())
        {
            // Keep long-row column offsets out of the short packet loop.
            if real.column_count() > PARTIALS + 1 {
                run_column_rows::<true>(real, imaginary, out);
            } else {
                run_column_rows::<false>(real, imaginary, out);
            }
            return;
        }
    }
    run_independent_rows(real, imaginary, out);
}

// The public shape check and checked row borrows give equal-length slices.
// The same spans feed the arithmetic and the exceptional payload scan.
struct SingleSplit<'a> {
    re: &'a [f64],
    im: &'a [f64],
}

impl WithSimd for SingleSplit<'_> {
    type Output = f64;

    #[inline(always)]
    fn with<S: Simd>(self, s: S) -> f64 {
        let columns = self.re.len();
        let fast = if S::LANES == 1 {
            complex_chunks::<1, 1>(self.re, self.im, columns)
        } else {
            lanes::complex::<S, false>(s, self.re, self.im, columns)
        };
        if !fast.is_nan() {
            return fast;
        }
        if S::LANES == 4 && cfg!(target_arch = "x86_64") {
            let (re, rt) = self.re.as_chunks::<4>();
            let (im, it) = self.im.as_chunks::<4>();
            for (a, b) in re.iter().zip(im) {
                let x = s.load_partial(a);
                let y = s.load_partial(b);
                // Self-comparison is ordered even for infinity. Bit i is set
                // exactly when either component of column i is a NaN.
                let mask = s.mask_bits(s.not_m(s.and_m(s.le(x, x), s.le(y, y))));
                if mask != 0 {
                    // The low set bit selects the earliest column. Read its
                    // original bits, giving real precedence within the column.
                    let i = mask.trailing_zeros() as usize;
                    return if a[i].is_nan() { a[i] } else { b[i] };
                }
            }
            return first_split_nan(rt, it);
        }
        first_split_nan(self.re, self.im)
    }
}

#[cold]
#[inline(never)]
fn first_split_nan(re: &[f64], im: &[f64]) -> f64 {
    for (&re, &im) in re.iter().zip(im) {
        if re.is_nan() {
            return re;
        }
        if im.is_nan() {
            return im;
        }
    }
    f64::from_bits(crate::reduce::CANONICAL_NAN)
}

/// A single result has no batch plan to amortize. The row-local capability
/// supplies the entire original pair span; no row step or row-loop state crosses
/// this boundary. The caller has already admitted the length and output shape.
#[inline(never)]
fn run_single_pair(pairs: &[f64]) -> f64 {
    morphiq_numerics_arch::dispatch(SinglePair { pairs })
}

struct SinglePair<'a> {
    pairs: &'a [f64],
}

impl WithSimd for SinglePair<'_> {
    type Output = f64;

    #[inline(always)]
    fn with<S: Simd>(self, s: S) -> f64 {
        let columns = self.pairs.len() / 2;
        let fast = if S::LANES == 1 {
            complex_chunks::<2, 2>(self.pairs, &self.pairs[1..], columns)
        } else {
            lanes::complex::<S, true>(s, self.pairs, &[], columns)
        };
        if fast.is_finite() {
            fast
        } else {
            pair_row_fallback(fast, self.pairs)
        }
    }
}

#[inline(never)]
fn run_independent_rows(real: &RowBatch<'_>, imaginary: &RowBatch<'_>, out: &mut [f64]) {
    morphiq_numerics_arch::dispatch(ComplexRows {
        real,
        imaginary,
        out,
    });
}

// On NEON the selected lane type is fixed. Keep the checked pair span
// and step in the driver's registers instead of passing a batch descriptor
// through another call before the loop. The row kernels stay outlined.
#[cfg_attr(target_arch = "aarch64", inline(always))]
#[cfg_attr(not(target_arch = "aarch64"), inline(never))]
fn run_pair_rows(pairs: NativePairRows<'_>, out: &mut [f64]) {
    morphiq_numerics_arch::dispatch(PairRows { pairs, out });
}

struct PairRows<'a, 'o> {
    pairs: NativePairRows<'a>,
    out: &'o mut [f64],
}

impl WithSimd for PairRows<'_, '_> {
    type Output = ();

    #[inline(always)]
    fn with<S: Simd>(self, s: S) {
        let columns = self.pairs.columns();
        for (row, value) in self.out.iter_mut().enumerate() {
            let pairs = self.pairs.row(row);
            let fast = if S::LANES == 1 {
                complex_chunks::<2, 2>(pairs, &pairs[1..], columns)
            } else {
                lanes::complex::<S, true>(s, pairs, &[], columns)
            };
            *value = if fast.is_finite() {
                fast
            } else {
                pair_row_fallback(fast, pairs)
            };
        }
    }
}

#[cold]
#[inline(never)]
fn ordered_pair_row(pairs: &[f64]) -> f64 {
    crate::reduce::complex_energy(pairs.as_chunks::<2>().0.iter().copied())
}

// A complex tree value is NaN exactly when one of its terms is, as for
// `pair_fallback`, and a term `re*re + im*im` is NaN only when a component is.
// The ordered owner's total is then NaN and it returns the first original
// component NaN, pair by pair, real before imaginary
// (`FastReduceScan.complex_scan_entry_eq`; for interleaved native pairs,
// `interleaved_scan`). Select it with one scan instead of recomputing the
// ordered sum. An infinite tree value needs the ordered owner.

const NAN_SCAN_BLOCK: usize = 8;

// A block predicate deliberately visits every element without an early exit.
// It only admits skipping a block. The returned payload always comes from
// an ordered walk of the first matching block or the final partial block.
#[inline(always)]
fn block_has_nan(block: &[f64; NAN_SCAN_BLOCK]) -> bool {
    let [a, b, c, d, e, f, g, h] = *block;
    a.is_nan()
        | b.is_nan()
        | c.is_nan()
        | d.is_nan()
        | e.is_nan()
        | f.is_nan()
        | g.is_nan()
        | h.is_nan()
}

#[cold]
#[inline(never)]
fn first_dense_nan(values: &[f64]) -> f64 {
    let (blocks, tail) = values.as_chunks::<NAN_SCAN_BLOCK>();
    let selected = blocks.iter().find(|block| block_has_nan(block));
    let slice = selected.map_or(tail, |block| &block[..]);
    slice
        .iter()
        .copied()
        .find(|value| value.is_nan())
        .unwrap_or(f64::from_bits(crate::reduce::CANONICAL_NAN))
}

// The public distance entry has already checked the lengths. Matching blocks
// and tails therefore follow the same x-before-y order as the scalar scan.
#[cold]
#[inline(never)]
fn first_dense_pair_nan(x: &[f64], y: &[f64]) -> f64 {
    let (xb, xt) = x.as_chunks::<NAN_SCAN_BLOCK>();
    let (yb, yt) = y.as_chunks::<NAN_SCAN_BLOCK>();
    for (x, y) in xb.iter().zip(yb) {
        if block_has_nan(x) | block_has_nan(y) {
            return first_split_nan(x, y);
        }
    }
    first_split_nan(xt, yt)
}

/// Uncertified native-pair row: interleaved storage is already in NaN order.
#[inline]
fn pair_row_fallback(fast: f64, pairs: &[f64]) -> f64 {
    if fast.is_nan() {
        first_dense_nan(pairs)
    } else {
        ordered_pair_row(pairs)
    }
}

/// Uncertified checked-view row.
#[inline]
fn complex_row_fallback(
    fast: f64,
    real: &RowBatch<'_>,
    imaginary: &RowBatch<'_>,
    row: usize,
) -> f64 {
    if fast.is_nan() {
        first_complex_nan(real, imaginary, row)
    } else {
        ordered_complex_row(real, imaginary, row)
    }
}

#[cold]
#[inline(never)]
fn first_complex_nan(real: &RowBatch<'_>, imaginary: &RowBatch<'_>, row: usize) -> f64 {
    let (re, rs) = real.row_storage(row);
    let (im, is) = imaginary.row_storage(row);
    if rs == 1 && is == 1 {
        // These minimal row spans have the checked common column count.
        // The paired block scan preserves logical real-before-imaginary order.
        return first_dense_pair_nan(re, im);
    }
    (0..real.columns())
        .find_map(|column| {
            let re = re[column * rs];
            let im = im[column * is];
            if re.is_nan() {
                Some(re)
            } else if im.is_nan() {
                Some(im)
            } else {
                None
            }
        })
        .unwrap_or(f64::from_bits(crate::reduce::CANONICAL_NAN))
}

#[inline(never)]
fn run_column_rows<const LONG: bool>(
    real: ColumnMajorRows<'_>,
    imaginary: ColumnMajorRows<'_>,
    out: &mut [f64],
) {
    morphiq_numerics_arch::dispatch(ColumnRows::<LONG> {
        real,
        imaginary,
        out,
    });
}

struct ColumnRows<'a, 'b, 'o, const LONG: bool> {
    real: ColumnMajorRows<'a>,
    imaginary: ColumnMajorRows<'b>,
    out: &'o mut [f64],
}

impl<const LONG: bool> WithSimd for ColumnRows<'_, '_, '_, LONG> {
    type Output = ();

    #[inline(always)]
    fn with<S: Simd>(self, s: S) {
        let real = self.real.view();
        let imaginary = self.imaginary.view();
        let rows = self.out.len();
        let mut packets = self.out.chunks_exact_mut(S::LANES);
        for (packet, out) in packets.by_ref().enumerate() {
            let row = packet * S::LANES;
            // This body is already inside dispatch's feature envelope.
            let fast = if LONG {
                lanes::column_rows_long::<S, false>(s, self.real, self.imaginary, row)
            } else {
                lanes::column_rows::<S, false>(s, self.real, self.imaginary, row)
            };
            column_results(s, fast, out, &real, &imaginary, row);
        }
        // Fewer rows than lanes remain: one packet whose loads are masked to
        // the rows that exist, so no remaining row takes a strided path.
        let out = packets.into_remainder();
        if !out.is_empty() {
            let row = rows - out.len();
            let fast = if LONG {
                lanes::column_rows_long::<S, true>(s, self.real, self.imaginary, row)
            } else {
                lanes::column_rows::<S, true>(s, self.real, self.imaginary, row)
            };
            column_results(s, fast, out, &real, &imaginary, row);
        }
    }
}

#[inline(always)]
fn column_results<S: Simd>(
    s: S,
    fast: S::F,
    out: &mut [f64],
    real: &RowBatch<'_>,
    imaginary: &RowBatch<'_>,
    row: usize,
) {
    let mut values = [0.0; 8];
    s.store_partial(fast, &mut values[..S::LANES]);
    for (lane, (value, &fast)) in out.iter_mut().zip(&values).enumerate() {
        *value = if fast.is_finite() {
            fast
        } else {
            complex_row_fallback(fast, real, imaginary, row + lane)
        };
    }
}

struct ComplexRows<'v, 'a, 'b, 'o> {
    real: &'v RowBatch<'a>,
    imaginary: &'v RowBatch<'b>,
    out: &'o mut [f64],
}

impl WithSimd for ComplexRows<'_, '_, '_, '_> {
    type Output = ();

    #[inline(always)]
    fn with<S: Simd>(self, s: S) {
        let Self {
            real,
            imaginary,
            out,
        } = self;
        let length_ok = supported_length(real.columns());
        for (row, value) in out.iter_mut().enumerate() {
            if length_ok {
                let fast = if S::LANES == 1 {
                    complex_core(*real, *imaginary, row)
                } else if let Some(pairs) = real.native_pair_row(*imaginary, row) {
                    lanes::complex::<S, true>(s, pairs, &[], real.columns())
                } else {
                    independent_complex_row(s, real, imaginary, row)
                };
                *value = if fast.is_finite() {
                    fast
                } else {
                    complex_row_fallback(fast, real, imaginary, row)
                };
                continue;
            }
            *value = ordered_complex_row(real, imaginary, row);
        }
    }
}

#[cfg(test)]
mod tests;
