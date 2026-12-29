// The Thomas recurrence is adapted from MorphIQ Risk at
// 100880f67b9da1c66e9a9d03ba9e1a5ad876eb5c, under its MIT license.
// Copyright (c) 2026 MorphIQ Labs. See THIRD_PARTY_NOTICES.md in this crate.
//! Reusable Thomas factors with explicit dominant, sign and unpivoted contracts.
//!
//! The solve has a fixed binary64 operation order and returns a finite
//! approximation. [`ThomasFactors::certify`] separately encloses its residual
//! and absolute solution error, including underflow. A successful solve alone
//! does not promise a small forward error. See `docs/tridiagonal.md`.
//!
//! ```
//! use morphiq_numerics::linalg::tridiagonal::DominantTridiagonal;
//! let matrix = DominantTridiagonal::new(&[1.0], &[2.0, 2.0], &[1.0]).unwrap();
//! let mut pivots = [0.0; 2];
//! let mut normalized_upper = [0.0];
//! let factors = matrix.factor_into(&mut pivots, &mut normalized_upper).unwrap();
//! let mut solution = [0.0; 2];
//! factors.solve_into(&[3.0, 3.0], &mut solution).unwrap();
//! assert_eq!(solution, [1.0, 1.0]);
//! let certificate = factors.certify(&[3.0, 3.0], &solution).unwrap();
//! // Compare certificate.max_solution_error() to the caller's error budget.
//! factors.solve_into(&[0.0, 3.0], &mut solution).unwrap();
//! assert_eq!(solution, [-1.0, 2.0]);
//! ```

use crate::interval::FiniteInterval;

#[cfg(feature = "simd")]
mod lanes;

/// Failure of matrix admission, factorization, solution or certification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A coefficient, workspace, RHS or output has the wrong length.
    Shape,
    /// A matrix or vector entry is not finite.
    NonFinite,
    /// Strict row diagonal dominance could not be established at this row.
    NotDominant(usize),
    /// The sign domain requires a strictly positive diagonal at this row.
    NonPositiveDiagonal(usize),
    /// Both nonzero entries of this adjacent lower/upper link have the same sign.
    SameSignLink(usize),
    /// Elimination produced a zero pivot at this row (not a singularity proof).
    ZeroPivot(usize),
    /// Arithmetic or a required finite enclosure is unrepresentable.
    Range,
    /// An obstacle sweep's result fails complementarity at this row: its
    /// contact set is not one the sweep solves, or rounding raised the row
    /// before it near the obstacle. The output holds the unverified sweep.
    NotComplementary(usize),
}

/// An immutable, conservatively validated strictly dominant tridiagonal matrix.
///
/// The diagonal has length `n`; lower and upper diagonals have length
/// `n.saturating_sub(1)`. All entries are finite. Admission establishes
/// `|diagonal[i]| > |lower[i-1]| + |upper[i]|`, omitting absent neighbours.
/// Near equality, conservative rounding can refuse an exactly dominant row.
#[derive(Clone, Copy, Debug)]
pub struct DominantTridiagonal<'a> {
    lower: &'a [f64],
    diagonal: &'a [f64],
    upper: &'a [f64],
    margin: f64,
}

#[cfg(test)]
std::thread_local! {
    static COMPLEMENTARITY_UNDERFLOW_CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    // Rows policy iteration would have taken again after their last allowed
    // release.
    pub(crate) static POLICY_RETAKES_REFUSED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

// A 4-row M-matrix whose obstacle lies within 64 ulps of the computed
// unconstrained solution, on which policy iteration reaches a row it has
// released `POLICY_RELEASES` times (lower, diagonal, upper, rhs, obstacle bits).
#[cfg(test)]
pub(crate) const RELEASE_LIMIT_WITNESS: [&[u64]; 5] = [
    &[
        13828227708424058270,
        13797651552165536384,
        13828160698857719659,
    ],
    &[
        4602690747083024630,
        4607548443586048318,
        4604077054605547639,
        4604788665359982283,
    ],
    &[
        13826062779649384199,
        13823161237775544606,
        13827389484589250738,
    ],
    &[
        4591385483063834296,
        4599907678303714030,
        4600292651011818592,
        4605852175265527208,
    ],
    &[
        4701936585884370618,
        4701936589931507697,
        4701936606227133868,
        4701936604195751401,
    ],
];

// The fewest policy solves `solve_obstacle_policy_into` allows after a refused
// sweep; it allows `2 * POLICY_RELEASES * n + 1` where that is more
// (`docs/tridiagonal.md`, Policy iteration).
const POLICY_SOLVES: usize = 64;

// How many times policy iteration may release a row before it never takes the
// row again. Each row then changes state at most `2 * POLICY_RELEASES` times.
const POLICY_RELEASES: usize = 3;

// A row's state in the policy workspace: `1 + r` while the policy holds the row
// at its obstacle, `-r` while it is free, after `r` releases (small integers,
// exact in binary64).
fn policy_state(held: bool, releases: usize) -> f64 {
    let releases = releases as f64;
    if held { 1.0 + releases } else { -releases }
}

fn policy_held(state: f64) -> bool {
    state >= 1.0
}

fn policy_releases(state: f64) -> usize {
    (if policy_held(state) {
        state - 1.0
    } else {
        -state
    }) as usize
}

fn complementarity_underflow(matrix_scale: f64, solution_scale: f64) -> f64 {
    #[cfg(test)]
    COMPLEMENTARITY_UNDERFLOW_CALLS.with(|calls| calls.set(calls.get() + 1));
    8.0 * f64::from_bits(1) * matrix_scale * solution_scale
}

// Bitwise accumulation permits vectorization without moving admission after
// output writes. A nonfinite input still leaves all caller storage unchanged.
fn all_finite(values: &[f64]) -> bool {
    values.iter().fold(true, |finite, x| finite & x.is_finite())
}

// `f64::next_down` on every value admission can produce, as branch-free bit
// selection: the predecessor of a positive value decrements its bits, of a
// negative value increments them, and of either zero is the least negative
// subnormal. Only -inf differs: it becomes a NaN, not -inf. Both are refusals
// (`row > 0` fails), and -inf arises only on a row already nonpositive.
#[inline(always)]
fn step_down(x: f64) -> f64 {
    let bits = x.to_bits();
    let magnitude = bits & !(1 << 63);
    let next = if magnitude == 0 {
        (1 << 63) | 1
    } else if bits == magnitude {
        bits - 1
    } else {
        bits + 1
    };
    f64::from_bits(next)
}

// Lower bound on one row's exact margin `|d| - |a| - |b|`. Exact zero
// terms are skipped, so even a one-row subnormal diagonal has its exact
// positive margin, without an unnecessary outward step. Otherwise each
// predecessor encloses the exact difference, including underflow. Finite
// inputs keep the first difference finite; a nonpositive intermediate
// stays nonpositive (or becomes NaN after -inf, see `step_down`) through
// the later step, so testing only `row > 0` on the final bound refuses
// exactly the rows a test after each step would.
#[inline(always)]
fn row_bound(d: f64, a: f64, b: f64) -> f64 {
    let row = d.abs();
    let row = if a == 0.0 {
        row
    } else {
        step_down(row - a.abs())
    };
    if b == 0.0 {
        row
    } else {
        step_down(row - b.abs())
    }
}

// The documented recurrence's row steps (docs/tridiagonal.md, Fixed-order
// recurrence). The separate factor/solve and the combined single-pass route
// call these same helpers, so the operation sequence is defined once.
#[inline(always)]
fn normalized_step(upper: f64, previous_pivot: f64) -> f64 {
    upper / previous_pivot
}

#[inline(always)]
fn pivot_step(diagonal: f64, lower: f64, normalized: f64) -> f64 {
    diagonal - lower * normalized
}

#[inline(always)]
fn forward_step(rhs: f64, lower: f64, previous: f64, pivot: f64) -> f64 {
    (rhs - lower * previous) / pivot
}

fn point(x: f64) -> Result<FiniteInterval, Error> {
    FiniteInterval::point(x).map_err(|_| Error::NonFinite)
}

// Certificate operands have already been checked finite. Singleton products
// need one rounding and its neighbours, not four equal interval corners.
fn point_product(x: f64, y: f64) -> Result<FiniteInterval, Error> {
    let product = x * y;
    FiniteInterval::new(product.next_down(), product.next_up()).map_err(|_| Error::Range)
}

impl<'a> DominantTridiagonal<'a> {
    /// Validate dimensions, finite entries and a positive dominance margin.
    ///
    /// # Errors
    /// [`Error::Shape`], [`Error::NonFinite`] or [`Error::NotDominant`].
    /// Inputs are never modified. The empty matrix is admitted.
    pub fn new(lower: &'a [f64], diagonal: &'a [f64], upper: &'a [f64]) -> Result<Self, Error> {
        let n = diagonal.len();
        if lower.len() != n.saturating_sub(1) || upper.len() != n.saturating_sub(1) {
            return Err(Error::Shape);
        }
        if !all_finite(lower) || !all_finite(diagonal) || !all_finite(upper) {
            return Err(Error::NonFinite);
        }
        // Every row bound is computed without an early exit, so the interior
        // loop has no data-dependent branch; the first failing row is found
        // again only on the cold refusal path. The bounds, margin and refused
        // row are those of a sequential scan (docs/tridiagonal.md).
        // Positive binary64 values order as their bit patterns, so the margin
        // of an all-positive scan is the minimum bit pattern. A refused scan's
        // margin is never used.
        let mut margin = f64::MAX.to_bits();
        let mut dominant = true;
        Self::for_each_row_bound(lower, diagonal, upper, |row| {
            dominant &= row > 0.0;
            margin = margin.min(row.to_bits());
        });
        if !dominant {
            let mut i = 0;
            let mut first = None;
            Self::for_each_row_bound(lower, diagonal, upper, |row| {
                if first.is_none() && (row <= 0.0 || row.is_nan()) {
                    first = Some(i);
                }
                i += 1;
            });
            return Err(Error::NotDominant(first.unwrap_or(0)));
        }
        let margin = f64::from_bits(margin);
        Ok(Self {
            lower,
            diagonal,
            upper,
            margin: if n == 0 { 0.0 } else { margin },
        })
    }

    // Visit the row bounds in row order; shapes were checked by the caller.
    #[inline(always)]
    fn for_each_row_bound(lower: &[f64], diagonal: &[f64], upper: &[f64], mut f: impl FnMut(f64)) {
        let n = diagonal.len();
        if n == 0 {
            return;
        }
        if n == 1 {
            f(row_bound(diagonal[0], 0.0, 0.0));
            return;
        }
        f(row_bound(diagonal[0], 0.0, upper[0]));
        for ((&d, &a), &b) in diagonal[1..n - 1].iter().zip(lower).zip(&upper[1..]) {
            f(row_bound(d, a, b));
        }
        f(row_bound(diagonal[n - 1], lower[n - 2], 0.0));
    }

    /// Matrix order.
    #[must_use]
    pub fn len(&self) -> usize {
        self.diagonal.len()
    }

    /// Whether the matrix has order zero.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.diagonal.is_empty()
    }

    /// A lower bound on the exact minimum row dominance margin; zero if empty.
    #[must_use]
    pub fn dominance_margin(&self) -> f64 {
        self.margin
    }

    /// Factor once into caller-owned pivots (`n`) and normalized upper (`n-1`).
    ///
    /// The returned object immutably borrows the matrix and factor storage.
    /// No matrix or factors can be changed while they are used for solving.
    ///
    /// ```compile_fail
    /// use morphiq_numerics::linalg::tridiagonal::DominantTridiagonal;
    /// let mut diagonal = [2.0];
    /// let matrix = DominantTridiagonal::new(&[], &diagonal, &[]).unwrap();
    /// let mut pivots = [0.0];
    /// let mut upper = [];
    /// let factors = matrix.factor_into(&mut pivots, &mut upper).unwrap();
    /// diagonal[0] = 3.0;
    /// factors.solve_into(&[1.0], &mut [0.0]).unwrap();
    /// ```
    ///
    /// ```compile_fail
    /// use morphiq_numerics::linalg::tridiagonal::DominantTridiagonal;
    /// let matrix = DominantTridiagonal::new(&[], &[2.0], &[]).unwrap();
    /// let mut pivots = [0.0];
    /// let factors = matrix.factor_into(&mut pivots, &mut []).unwrap();
    /// pivots[0] = 3.0;
    /// factors.solve_into(&[1.0], &mut [0.0]).unwrap();
    /// ```
    ///
    /// # Errors
    /// [`Error::Shape`] leaves storage unchanged. On [`Error::ZeroPivot`] or
    /// [`Error::Range`], storage may be partially written; no factors escape.
    pub fn factor_into<'w>(
        self,
        pivots: &'w mut [f64],
        normalized_upper: &'w mut [f64],
    ) -> Result<ThomasFactors<'a, 'w>, Error> {
        let matrix = Coefficients {
            lower: self.lower,
            diagonal: self.diagonal,
            upper: self.upper,
        };
        Ok(ThomasFactors {
            factors: matrix.factor_into(pivots, normalized_upper)?,
            margin: self.margin,
        })
    }

    /// Admit, factor and solve one RHS in one pass over the rows.
    ///
    /// The result is that of [`Self::new`], [`Self::factor_into`] and
    /// [`ThomasFactors::solve_into`] in sequence: the same factors, margin
    /// and solution bits on success, and the same [`Error`] otherwise. The
    /// pass computes each row's dominance bound, pivot, normalized upper and
    /// forward value together, then back-substitutes; the factors remain
    /// available for further solves. Finiteness is not scanned separately:
    /// every entry reaches a checked step of the pass, and any refusal reruns
    /// the separate sequence to determine its error (`docs/tridiagonal.md`).
    /// Work is O(n), allocation-free.
    ///
    /// ```
    /// use morphiq_numerics::linalg::tridiagonal::DominantTridiagonal;
    /// let (mut pivots, mut upper, mut x) = ([0.0; 2], [0.0], [0.0; 2]);
    /// let factors = DominantTridiagonal::factor_solve_into(
    ///     &[1.0], &[2.0, 2.0], &[1.0], &mut pivots, &mut upper, &[3.0, 3.0], &mut x,
    /// )
    /// .unwrap();
    /// assert_eq!(x, [1.0, 1.0]);
    /// factors.solve_into(&[0.0, 3.0], &mut x).unwrap();
    /// assert_eq!(x, [-1.0, 2.0]);
    /// ```
    ///
    /// # Errors
    /// Exactly the error of that sequence, in its order of shape, finiteness,
    /// dominance and range checks. On any error the factor storage and `out`
    /// may be partially written; discard them. No factors escape.
    pub fn factor_solve_into<'w>(
        lower: &'a [f64],
        diagonal: &'a [f64],
        upper: &'a [f64],
        pivots: &'w mut [f64],
        normalized_upper: &'w mut [f64],
        rhs: &[f64],
        out: &mut [f64],
    ) -> Result<ThomasFactors<'a, 'w>, Error> {
        let n = diagonal.len();
        let off = n.saturating_sub(1);
        let matrix = Coefficients {
            lower,
            diagonal,
            upper,
        };
        let admissible = lower.len() == off
            && upper.len() == off
            && pivots.len() == n
            && normalized_upper.len() == off
            && rhs.len() == n
            && out.len() == n;
        if admissible && let Some(margin) = matrix.factor_solve(pivots, normalized_upper, rhs, out)
        {
            return Ok(ThomasFactors {
                factors: Factors {
                    matrix,
                    pivots,
                    normalized_upper,
                },
                margin,
            });
        }
        Self::factor_solve_separately(lower, diagonal, upper, pivots, normalized_upper, rhs, out)
    }

    // The separate sequence, which defines every refusal of the single pass,
    // including its order among shape, finiteness, dominance and range
    // errors. Kept out of line so the single pass carries no register or
    // stack cost for it.
    #[cold]
    #[inline(never)]
    fn factor_solve_separately<'w>(
        lower: &'a [f64],
        diagonal: &'a [f64],
        upper: &'a [f64],
        pivots: &'w mut [f64],
        normalized_upper: &'w mut [f64],
        rhs: &[f64],
        out: &mut [f64],
    ) -> Result<ThomasFactors<'a, 'w>, Error> {
        let factors = Self::new(lower, diagonal, upper)?.factor_into(pivots, normalized_upper)?;
        factors.solve_into(rhs, out)?;
        Ok(factors)
    }
}

#[derive(Clone, Copy, Debug)]
struct Coefficients<'a> {
    lower: &'a [f64],
    diagonal: &'a [f64],
    upper: &'a [f64],
}

impl<'a> Coefficients<'a> {
    fn len(self) -> usize {
        self.diagonal.len()
    }

    // `DominantTridiagonal::factor_solve_into`'s single pass, after its shape
    // checks. Every nonfinite input makes a checked value nonfinite: d[0] is
    // tested directly; a later diagonal, lower or upper entry enters that
    // row's pivot, directly or through its normalized upper (a nonfinite
    // normalized upper makes the pivot nonfinite, since an infinite or NaN
    // product, including zero times infinity, is never cancelled to a finite
    // value); and each RHS entry enters its forward value. A zero pivot makes
    // its forward value nonfinite. A nonfinite forward value stays nonfinite
    // through back substitution, which checks every value (zero times an
    // infinite value is NaN), and row 0's is tested directly. So after row 0
    // only the pivots need checking here. Row i computes, in the separate routes'
    // order, the normalized upper of row i-1, the pivot and the forward value,
    // and independently the row's dominance bound, which a latency-bound
    // recurrence can overlap. Returns the margin, or None on any refusal or
    // nonfinite step; the caller then reruns the separate sequence.
    fn factor_solve(
        self,
        pivots: &mut [f64],
        normalized_upper: &mut [f64],
        rhs: &[f64],
        out: &mut [f64],
    ) -> Option<f64> {
        let Some(&first) = self.diagonal.first() else {
            return Some(0.0);
        };
        let mut dominant = true;
        let mut margin = f64::MAX.to_bits();
        let mut visit = |bound: f64| {
            dominant &= bound > 0.0;
            margin = margin.min(bound.to_bits());
        };
        visit(row_bound(
            first,
            0.0,
            self.upper.first().copied().unwrap_or(0.0),
        ));
        if !first.is_finite() || first == 0.0 {
            return None;
        }
        pivots[0] = first;
        let mut previous = rhs[0] / first;
        if !previous.is_finite() {
            return None;
        }
        out[0] = previous;
        let mut previous_pivot = first;
        // Rows 1..n with equal-length slices, so indexing needs no checks.
        let rows = self.lower.len();
        let (d, l, u, r) = (
            &self.diagonal[1..=rows],
            &self.lower[..rows],
            &self.upper[..rows],
            &rhs[1..=rows],
        );
        let (pivot_out, upper_out, value_out) = (
            &mut pivots[1..=rows],
            &mut normalized_upper[..rows],
            &mut out[1..=rows],
        );
        // The checks are accumulated without a branch: `x * 0.0` is a signed
        // zero for a finite x and NaN otherwise, so `check` stays a zero exactly
        // when every pivot is finite. A refused pass continues to the
        // end of the rows; its storage is discarded either way.
        let mut check = 0.0;
        for i in 0..rows {
            let normalized = normalized_step(u[i], previous_pivot);
            upper_out[i] = normalized;
            let pivot = pivot_step(d[i], l[i], normalized);
            pivot_out[i] = pivot;
            let y = forward_step(r[i], l[i], previous, pivot);
            value_out[i] = y;
            check += pivot * 0.0;
            // The next row's upper coefficient, or a skipped zero for the last.
            let next = if i + 1 < rows { u[i + 1] } else { 0.0 };
            visit(row_bound(d[i], l[i], next));
            previous_pivot = pivot;
            previous = y;
        }
        if !dominant || check != 0.0 {
            return None;
        }
        let factors = Factors {
            matrix: self,
            pivots,
            normalized_upper,
        };
        factors.backward(out.iter_mut()).ok()?;
        Some(f64::from_bits(margin))
    }

    fn factor_into<'w>(
        self,
        pivots: &'w mut [f64],
        normalized_upper: &'w mut [f64],
    ) -> Result<Factors<'a, 'w>, Error> {
        let n = self.len();
        if pivots.len() != n || normalized_upper.len() != n.saturating_sub(1) {
            return Err(Error::Shape);
        }
        if let Some((first, remaining)) = pivots.split_first_mut() {
            let mut previous = self.diagonal[0];
            if !previous.is_finite() {
                return Err(Error::Range);
            }
            if previous == 0.0 {
                return Err(Error::ZeroPivot(0));
            }
            *first = previous;
            // Admission and the workspace check establish the same n-1 length
            // for every iterator. Finish row i's upper before row i+1's pivot,
            // preserving both arithmetic order and partial writes on failure.
            let rows = self.diagonal[1..]
                .iter()
                .zip(self.lower)
                .zip(self.upper)
                .zip(normalized_upper.iter_mut())
                .zip(remaining);
            for (i, ((((&diagonal, &lower), &upper), upper_out), pivot_out)) in rows.enumerate() {
                *upper_out = normalized_step(upper, previous);
                if !upper_out.is_finite() {
                    return Err(Error::Range);
                }
                let pivot = pivot_step(diagonal, lower, *upper_out);
                if !pivot.is_finite() {
                    return Err(Error::Range);
                }
                if pivot == 0.0 {
                    return Err(Error::ZeroPivot(i + 1));
                }
                *pivot_out = pivot;
                previous = pivot;
            }
        }
        Ok(Factors {
            matrix: self,
            pivots,
            normalized_upper,
        })
    }
}

/// Positive diagonal and nonpositive exact products of matching off-diagonals.
///
/// All coefficients are finite; `diagonal[i] > 0` and
/// `lower[i] * upper[i] <= 0` over exact reals. Admission checks signs without
/// multiplying, so overflow/underflow cannot hide a positive product. Either
/// signed zero is allowed in a link. This domain need not be row dominant.
/// Exact Thomas pivots are positive, but finite-range arithmetic can refuse.
/// No forward-error or conditioning bound is implied.
#[derive(Clone, Copy, Debug)]
pub struct SignTridiagonal<'a> {
    matrix: Coefficients<'a>,
}

impl<'a> SignTridiagonal<'a> {
    /// Check n/n-1 dimensions, finiteness, positive diagonal and link signs.
    /// The empty matrix is admitted. Inputs are never modified.
    ///
    /// # Errors
    /// [`Error::Shape`], [`Error::NonFinite`], [`Error::NonPositiveDiagonal`]
    /// (row index) or [`Error::SameSignLink`] (off-diagonal index).
    pub fn new(lower: &'a [f64], diagonal: &'a [f64], upper: &'a [f64]) -> Result<Self, Error> {
        let n = diagonal.len();
        if lower.len() != n.saturating_sub(1) || upper.len() != n.saturating_sub(1) {
            return Err(Error::Shape);
        }
        if !all_finite(lower) || !all_finite(diagonal) || !all_finite(upper) {
            return Err(Error::NonFinite);
        }
        for (i, &d) in diagonal.iter().enumerate() {
            if d <= 0.0 {
                return Err(Error::NonPositiveDiagonal(i));
            }
        }
        for (i, (&l, &u)) in lower.iter().zip(upper).enumerate() {
            if l != 0.0 && u != 0.0 && l.is_sign_negative() == u.is_sign_negative() {
                return Err(Error::SameSignLink(i));
            }
        }
        Ok(Self {
            matrix: Coefficients {
                lower,
                diagonal,
                upper,
            },
        })
    }

    /// Matrix order.
    #[must_use]
    pub fn len(&self) -> usize {
        self.matrix.len()
    }

    /// Whether the matrix has order zero.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Factor into immutable borrowed pivots (n) and normalized upper (n-1).
    /// Uses exactly the same division/multiplication/subtraction recurrence as
    /// [`DominantTridiagonal::factor_into`]. No automatic algorithm fallback.
    ///
    /// # Errors
    /// [`Error::Shape`] leaves storage unchanged. [`Error::Range`] may leave
    /// partial storage; no factors escape. Positive pivots cannot round to
    /// zero in this domain under the prescribed gradual-underflow arithmetic.
    pub fn factor_into<'w>(
        self,
        pivots: &'w mut [f64],
        normalized_upper: &'w mut [f64],
    ) -> Result<SignThomasFactors<'a, 'w>, Error> {
        Ok(SignThomasFactors {
            factors: self.matrix.factor_into(pivots, normalized_upper)?,
        })
    }
}

/// Finite tridiagonal coefficients for checked, unpivoted Thomas elimination.
///
/// Admission checks only n/n-1 shapes and finite entries, not nonsingularity,
/// conditioning or stability. Factorization can refuse a nonsingular matrix
/// (for example one with a zero leading pivot). Rounded factorization success
/// does not establish exact nonsingularity. Use a pivoted solver when required.
/// Negative pivots are allowed. No automatic fallback or forward-error bound.
#[derive(Clone, Copy, Debug)]
pub struct UnpivotedTridiagonal<'a> {
    matrix: Coefficients<'a>,
}

impl<'a> UnpivotedTridiagonal<'a> {
    /// Validate compact dimensions and finite coefficients; allow empty matrices.
    /// Zero diagonals are admitted here and checked during elimination.
    ///
    /// # Errors
    /// [`Error::Shape`] or [`Error::NonFinite`]. Inputs remain unchanged.
    pub fn new(lower: &'a [f64], diagonal: &'a [f64], upper: &'a [f64]) -> Result<Self, Error> {
        let n = diagonal.len();
        if lower.len() != n.saturating_sub(1) || upper.len() != n.saturating_sub(1) {
            return Err(Error::Shape);
        }
        if !all_finite(lower) || !all_finite(diagonal) || !all_finite(upper) {
            return Err(Error::NonFinite);
        }
        Ok(Self {
            matrix: Coefficients {
                lower,
                diagonal,
                upper,
            },
        })
    }

    /// Matrix order.
    #[must_use]
    pub fn len(&self) -> usize {
        self.matrix.len()
    }

    /// Whether the matrix has order zero.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Factor using the shared fixed-order recurrence, in O(n) without allocation.
    /// Pivots have length n and normalized upper length n-1 (zero when empty).
    /// Successful factors contain only finite entries and nonzero pivots.
    /// This is a finite-computation check, not a stability certificate.
    ///
    /// # Errors
    /// [`Error::Shape`] leaves storage unchanged. [`Error::ZeroPivot`] or
    /// [`Error::Range`] may leave partial storage; no factors escape on failure.
    pub fn factor_into<'w>(
        self,
        pivots: &'w mut [f64],
        normalized_upper: &'w mut [f64],
    ) -> Result<UnpivotedThomasFactors<'a, 'w>, Error> {
        Ok(UnpivotedThomasFactors {
            factors: self.matrix.factor_into(pivots, normalized_upper)?,
        })
    }
}

/// Immutable checked factors with residual-only certification.
///
/// A solve returns a finite approximation; useful accuracy is not guaranteed.
/// Matrix and factor borrows prevent stale/mismatched storage without copying.
///
/// ```
/// use morphiq_numerics::linalg::tridiagonal::UnpivotedTridiagonal;
/// let matrix = UnpivotedTridiagonal::new(&[1.0], &[1.0, 0.0], &[1.0]).unwrap();
/// let mut p = [0.0; 2];
/// let mut u = [0.0];
/// let f = matrix.factor_into(&mut p, &mut u).unwrap();
/// let mut x = [0.0; 2];
/// f.solve_into(&[1.0, 2.0], &mut x).unwrap();
/// assert_eq!(x, [2.0, -1.0]);
/// assert_eq!(f.min_abs_pivot(), Some(1.0));
/// assert!(f.certify_residual(&[1.0, 2.0], &x).unwrap().max_residual().is_finite());
/// ```
///
/// ```compile_fail
/// use morphiq_numerics::linalg::tridiagonal::UnpivotedTridiagonal;
/// let mut p = [0.0];
/// let f = UnpivotedTridiagonal::new(&[], &[1.0], &[]).unwrap()
///     .factor_into(&mut p, &mut []).unwrap();
/// f.certify(&[1.0], &[1.0]); // no dominance evidence
/// ```
///
/// ```compile_fail
/// use morphiq_numerics::linalg::tridiagonal::UnpivotedTridiagonal;
/// let mut p = [0.0];
/// let f = UnpivotedTridiagonal::new(&[], &[1.0], &[]).unwrap()
///     .factor_into(&mut p, &mut []).unwrap();
/// p[0] = 2.0;
/// f.solve_into(&[1.0], &mut [0.0]).unwrap();
/// ```
#[derive(Debug)]
pub struct UnpivotedThomasFactors<'a, 'w> {
    factors: Factors<'a, 'w>,
}

impl UnpivotedThomasFactors<'_, '_> {
    /// Smallest absolute computed pivot, or None for an empty matrix.
    /// O(n), allocation-free, with no rounding beyond exact absolute value.
    /// This is not a condition estimate, exact-pivot bound or singularity test.
    #[must_use]
    pub fn min_abs_pivot(&self) -> Option<f64> {
        self.factors.min_abs_pivot()
    }

    /// Shared O(n), allocation-free fixed-order solve; finite output on success.
    /// See [`ThomasFactors::solve_into`] for the arithmetic order.
    ///
    /// # Errors
    /// [`Error::Shape`] and [`Error::NonFinite`] leave output unchanged;
    /// [`Error::Range`] invalidates the entire partially written output.
    pub fn solve_into(&self, rhs: &[f64], out: &mut [f64]) -> Result<(), Error> {
        self.factors.solve_into(rhs, out)
    }

    /// The Brennan–Schwartz sweep for `x >= obstacle` (`docs/tridiagonal.md`,
    /// Obstacle solves): [`Self::solve_into`]'s forward recurrence, then its
    /// back substitution from the last row with each value raised to its
    /// obstacle before the next row consumes it. A value below its obstacle
    /// takes the obstacle; any other value, including a signed-zero tie, is
    /// kept. With an obstacle below every unconstrained value the bits are
    /// [`Self::solve_into`]'s.
    ///
    /// In exact arithmetic the sweep solves `min(A x - rhs, x - obstacle) = 0`
    /// for an M-matrix when the solution's contact set ends at the last row
    /// (reverse the system's rows for one beginning at the first). Rounding can
    /// still refuse such a problem where the solution passes close to the
    /// obstacle. Every result is checked against the original
    /// matrix in one further O(n) pass: success means the output is an exact
    /// solution of the problem with each `rhs` entry perturbed by at most
    /// twice its row's rounding bound (`docs/tridiagonal.md`, Obstacle solves).
    ///
    /// # Errors
    /// [`Error::Shape`] or [`Error::NonFinite`] (in `rhs` or `obstacle`)
    /// leaves output unchanged; [`Error::Range`] invalidates the partially
    /// written output. [`Error::NotComplementary`] leaves the unverified
    /// sweep, finite and at or above the obstacle, for the caller's fallback.
    pub fn solve_obstacle_into(
        &self,
        rhs: &[f64],
        obstacle: &[f64],
        out: &mut [f64],
    ) -> Result<(), Error> {
        self.factors.solve_obstacle_into(rhs, obstacle, out)
    }

    /// [`Self::solve_obstacle_into`], then policy iteration on the contact
    /// set if the sweep's result is refused (`docs/tridiagonal.md`, Policy
    /// iteration). It serves contact sets the sweep doesn't solve, such as an
    /// interior block of rows.
    ///
    /// Each policy solve is one Thomas solve of the system with the contact
    /// rows replaced by `x = obstacle`, its normalized upper coefficients in
    /// the workspace `normalized_upper` (`n - 1` entries); `pivots` (`n`
    /// entries) holds the policy, one state per row. A contact row whose residual
    /// is below its bound is then released and a row below its obstacle is
    /// taken, unless it has been released three times: such a row is never
    /// taken again. An iterate is returned only if it is at or above the obstacle on
    /// every row and passes the sweep's check on the original matrix, so
    /// success carries [`Self::solve_obstacle_into`]'s guarantee. Returns the
    /// number of policy solves: `0` if the sweep was admitted, with its bits.
    ///
    /// On strictly dominant M-matrices the exact-solution margins or row-local
    /// witness conditions in `docs/tridiagonal.md` (Policy iteration) guarantee
    /// a solution or `Range`; elsewhere success is not promised. At most
    /// `max(64, 6n + 1)` policy solves run.
    ///
    /// # Errors
    /// [`Error::Shape`] or [`Error::NonFinite`] leaves output unchanged.
    /// [`Error::Range`] (an unrepresentable step or a zero pivot in a policy
    /// solve) and [`Error::NotComplementary`] (no admitted iterate; the row is
    /// the last iterate's first failing one) leave no result in the output or
    /// the workspace.
    pub fn solve_obstacle_policy_into(
        &self,
        rhs: &[f64],
        obstacle: &[f64],
        pivots: &mut [f64],
        normalized_upper: &mut [f64],
        out: &mut [f64],
    ) -> Result<usize, Error> {
        self.factors
            .solve_obstacle_policy_into(rhs, obstacle, pivots, normalized_upper, out)
    }

    /// Shared scalar/SIMD row-interleaved solve, bit-identical per RHS.
    /// Layout and complexity follow [`ThomasFactors::solve_many_into`].
    ///
    /// # Errors
    /// [`Error::Shape`] (including size overflow) and [`Error::NonFinite`] leave
    /// output unchanged. [`Error::Range`] invalidates the entire output; partial
    /// contents depend on backend traversal. Empty batches succeed.
    pub fn solve_many_into(
        &self,
        rhs_count: usize,
        rhs: &[f64],
        out: &mut [f64],
    ) -> Result<(), Error> {
        self.factors.solve_many_into(rhs_count, rhs, out)
    }

    /// Enclose max |A*x-rhs| for any finite candidate in O(n), without allocation.
    /// An absolute RHS backward-error enclosure, not a solution-error bound.
    ///
    /// # Errors
    /// [`Error::Shape`], [`Error::NonFinite`] or [`Error::Range`] if no finite
    /// outward enclosure is representable, even after a successful solve.
    pub fn certify_residual(
        &self,
        rhs: &[f64],
        candidate: &[f64],
    ) -> Result<ResidualCertificate, Error> {
        self.factors.certify_residual(rhs, candidate)
    }
}

/// Factors tied to one immutable matrix and private, immutable factor storage.
#[derive(Debug)]
struct Factors<'a, 'w> {
    matrix: Coefficients<'a>,
    pivots: &'w [f64],
    normalized_upper: &'w [f64],
}

impl Factors<'_, '_> {
    fn min_abs_pivot(&self) -> Option<f64> {
        // Private factors contain finite nonzero pivots, so absolute values
        // are positive and need neither NaN handling nor signed-zero selection.
        self.pivots
            .iter()
            .map(|p| p.abs())
            .reduce(|a, b| if a < b { a } else { b })
    }

    pub fn solve_into(&self, rhs: &[f64], out: &mut [f64]) -> Result<(), Error> {
        let n = self.matrix.len();
        if rhs.len() != n || out.len() != n {
            return Err(Error::Shape);
        }
        if !all_finite(rhs) {
            return Err(Error::NonFinite);
        }
        self.forward(rhs.iter(), out.iter_mut())?;
        self.backward(out.iter_mut())
    }

    // The public entry points validate dimensions and finite RHS values first.
    // Iterator lengths follow from those checks and immutable factor ownership.
    // Both contiguous solves and scalar batch columns use this recurrence.
    fn forward<'r, 'o>(
        &self,
        rhs: impl Iterator<Item = &'r f64>,
        out: impl Iterator<Item = &'o mut f64>,
    ) -> Result<(), Error> {
        let mut rows = rhs.zip(self.pivots).zip(out);
        let Some(((&rhs, &pivot), first)) = rows.next() else {
            return Ok(());
        };
        *first = rhs / pivot;
        if !first.is_finite() {
            return Err(Error::Range);
        }
        let mut previous = *first;
        for (((&rhs, &pivot), value), &lower) in rows.zip(self.matrix.lower) {
            *value = forward_step(rhs, lower, previous, pivot);
            if !value.is_finite() {
                return Err(Error::Range);
            }
            previous = *value;
        }
        Ok(())
    }

    pub fn solve_obstacle_into(
        &self,
        rhs: &[f64],
        obstacle: &[f64],
        out: &mut [f64],
    ) -> Result<(), Error> {
        let n = self.matrix.len();
        if rhs.len() != n || obstacle.len() != n || out.len() != n {
            return Err(Error::Shape);
        }
        if !all_finite(rhs) || !all_finite(obstacle) {
            return Err(Error::NonFinite);
        }
        self.forward(rhs.iter(), out.iter_mut())?;
        self.backward_obstacle(out.iter_mut(), obstacle)?;
        self.check_complementarity(rhs, obstacle, out)
    }

    // A row at its obstacle needs `(A x - rhs)[i] >= -bound`; any other row
    // needs `|(A x - rhs)[i]| <= bound`. The computed solve satisfies
    // `|A x - rhs| <= 5.01u |L||U||x|` on every row whose own and previous
    // back-substitution step was unclamped; the residual's evaluation adds
    // `4.02u (|L||U||x| + |rhs|)`. So `5 eps = 10u` times
    // `|L||U||x| + |rhs|`, with `8 eta` times the scales for underflow, refuses
    // only a row after a clamped one, and an accepted result's exact residual
    // is within twice the bound (`formal/ln/TridiagonalObstacle.v`).
    fn check_complementarity(&self, rhs: &[f64], obstacle: &[f64], x: &[f64]) -> Result<(), Error> {
        // Leave room for two full groups at the widest backend, two leading
        // rows and the final endpoint. Keep short solves in the scalar loop.
        #[cfg(feature = "simd")]
        if self.matrix.len() >= 19 {
            return self.check_long_sweep(rhs, obstacle, x);
        }
        for i in 0..self.matrix.len() {
            let contact = x[i] == obstacle[i];
            let (below, above) = self.outside_bound(rhs, x, i, contact)?;
            if below || above {
                return Err(Error::NotComplementary(i));
            }
        }
        Ok(())
    }

    // Separate the dispatch frame from short solves. A row following a
    // clamp can refuse, so check the first such pair before starting SIMD.
    #[cfg(feature = "simd")]
    #[inline(never)]
    fn check_long_sweep(&self, rhs: &[f64], obstacle: &[f64], x: &[f64]) -> Result<(), Error> {
        self.check_row(rhs, obstacle, x, 0)?;
        self.check_row(rhs, obstacle, x, 1)?;
        let end = lanes::check_interior(self, rhs, obstacle, x)?;
        for i in end..self.matrix.len() {
            self.check_row(rhs, obstacle, x, i)?;
        }
        Ok(())
    }

    #[cfg(feature = "simd")]
    fn check_row(&self, rhs: &[f64], obstacle: &[f64], x: &[f64], i: usize) -> Result<(), Error> {
        let (below, above) = self.outside_bound(rhs, x, i, x[i] == obstacle[i])?;
        if below || above {
            return Err(Error::NotComplementary(i));
        }
        Ok(())
    }

    // Row `i` of the check: is its residual below `-bound`, and, off the
    // obstacle, above `bound`? A row at its obstacle is never above.
    // Keep the matrix and slice bounds in the caller's row loop.
    #[inline(always)]
    fn outside_bound(
        &self,
        rhs: &[f64],
        x: &[f64],
        i: usize,
        contact: bool,
    ) -> Result<(bool, bool), Error> {
        let a = self.matrix;
        let n = a.len();
        let (lower, previous, previous_upper) = match i {
            0 => (0.0, 0.0, 0.0),
            _ => (a.lower[i - 1], x[i - 1], self.normalized_upper[i - 1]),
        };
        let (upper, next, normalized) = if i + 1 < n {
            (a.upper[i], x[i + 1], self.normalized_upper[i])
        } else {
            (0.0, 0.0, 0.0)
        };
        let pivot = self.pivots[i];
        let residual = lower * previous + a.diagonal[i] * x[i] + upper * next - rhs[i];
        let factored = lower.abs() * (previous.abs() + previous_upper.abs() * x[i].abs())
            + pivot.abs() * (x[i].abs() + normalized.abs() * next.abs());
        let roundoff = 5.0 * f64::EPSILON * (factored + rhs[i].abs());
        let matrix_scale = 1.0 + lower.abs() + pivot.abs();
        let solution_scale = 1.0 + previous.abs() + x[i].abs() + next.abs();
        if !residual.is_finite()
            || !roundoff.is_finite()
            || !matrix_scale.is_finite()
            || !solution_scale.is_finite()
        {
            return Err(Error::Range);
        }
        // The nonnegative allowance can only admit more residuals. With
        // finite scales, it is at most 2^977; adding it to this finite
        // roundoff term cannot overflow (docs/tridiagonal.md). Only rows
        // that need the allowance pay for its subnormal arithmetic.
        if residual < -roundoff || (!contact && residual > roundoff) {
            let bound = roundoff + complementarity_underflow(matrix_scale, solution_scale);
            return Ok((residual < -bound, !contact && residual > bound));
        }
        Ok((false, false))
    }

    // `solve_obstacle_into`, then policy iteration on the contact set where
    // the sweep's result is refused (`docs/tridiagonal.md`, Policy iteration).
    // An iterate is returned only if it is at or above the obstacle on every
    // row and passes the sweep's own check on the original matrix.
    pub fn solve_obstacle_policy_into(
        &self,
        rhs: &[f64],
        obstacle: &[f64],
        pivots: &mut [f64],
        normalized_upper: &mut [f64],
        out: &mut [f64],
    ) -> Result<usize, Error> {
        let n = self.matrix.len();
        if rhs.len() != n
            || obstacle.len() != n
            || out.len() != n
            || pivots.len() != n
            || normalized_upper.len() != n.saturating_sub(1)
        {
            return Err(Error::Shape);
        }
        let mut refused = match self.solve_obstacle_into(rhs, obstacle, out) {
            Err(Error::NotComplementary(row)) => row,
            other => return other.map(|()| 0),
        };
        // The policy lives in the pivot workspace, one state per row. The
        // first is the sweep's contact set, with no row released.
        for ((state, &x), &floor) in pivots.iter_mut().zip(out.iter()).zip(obstacle) {
            *state = policy_state(x == floor, 0);
        }
        // Each row changes state at most `2 * POLICY_RELEASES` times, so this
        // many policy solves reach a policy that no longer changes.
        let limit = n
            .saturating_mul(2 * POLICY_RELEASES)
            .saturating_add(1)
            .max(POLICY_SOLVES);
        for solves in 1..=limit {
            self.policy_solve(rhs, obstacle, pivots, normalized_upper, out)?;
            let below = out.iter().zip(obstacle).position(|(x, floor)| x < floor);
            match (self.check_complementarity(rhs, obstacle, out), below) {
                (Ok(()), None) => return Ok(solves),
                (Ok(()), Some(row)) | (Err(Error::NotComplementary(row)), _) => refused = row,
                (Err(error), _) => return Err(error),
            }
            // Release a contact row whose residual is below its bound; take a
            // row that fell below its obstacle, unless it has been released
            // `POLICY_RELEASES` times.
            let mut changed = false;
            for i in 0..n {
                let contact = out[i] == obstacle[i];
                let take = if contact {
                    !self.outside_bound(rhs, out, i, true)?.0
                } else {
                    out[i] < obstacle[i]
                };
                let held = policy_held(pivots[i]);
                let releases = policy_releases(pivots[i]);
                let spent = releases >= POLICY_RELEASES;
                let next = take && (held || !spent);
                #[cfg(test)]
                if take && !held && spent {
                    POLICY_RETAKES_REFUSED.with(|count| count.set(count.get() + 1));
                }
                changed |= next != held;
                pivots[i] = policy_state(next, releases + usize::from(held && !next));
            }
            if !changed {
                break;
            }
        }
        Err(Error::NotComplementary(refused))
    }

    // One Thomas solve of the system whose flagged rows are `x = obstacle`:
    // the factor and substitution steps of the unmodified kernel, on a row
    // `(0, 1, 0 | obstacle)` where the flag is set. Any failure is `Range`.
    fn policy_solve(
        &self,
        rhs: &[f64],
        obstacle: &[f64],
        pivots: &mut [f64],
        normalized_upper: &mut [f64],
        out: &mut [f64],
    ) -> Result<(), Error> {
        let a = self.matrix;
        let n = a.len();
        let mut previous = 0.0;
        for i in 0..n {
            let contact = policy_held(pivots[i]);
            let (diagonal, value) = if contact {
                (1.0, obstacle[i])
            } else {
                (a.diagonal[i], rhs[i])
            };
            let (pivot, forward) = if i == 0 {
                (diagonal, value / diagonal)
            } else {
                let lower = if contact { 0.0 } else { a.lower[i - 1] };
                let pivot = pivot_step(diagonal, lower, normalized_upper[i - 1]);
                (pivot, forward_step(value, lower, previous, pivot))
            };
            if !pivot.is_finite() || pivot == 0.0 || !forward.is_finite() {
                return Err(Error::Range);
            }
            if i + 1 < n {
                let upper = if contact { 0.0 } else { a.upper[i] };
                normalized_upper[i] = normalized_step(upper, pivot);
                if !normalized_upper[i].is_finite() {
                    return Err(Error::Range);
                }
            }
            out[i] = forward;
            previous = forward;
        }
        let mut next = 0.0;
        for i in (0..n).rev() {
            if i + 1 < n {
                out[i] -= normalized_upper[i] * next;
                if !out[i].is_finite() {
                    return Err(Error::Range);
                }
            }
            next = out[i];
        }
        Ok(())
    }

    // The back substitution of `backward`, each value raised to its obstacle
    // before the next row consumes it. A value below its obstacle takes the
    // obstacle; every other value, including a signed zero tie, is kept.
    fn backward_obstacle<'o>(
        &self,
        out: impl DoubleEndedIterator<Item = &'o mut f64>,
        obstacle: &[f64],
    ) -> Result<(), Error> {
        let mut values = out.rev().zip(obstacle.iter().rev());
        let Some((last, &floor)) = values.next() else {
            return Ok(());
        };
        if *last < floor {
            *last = floor;
        }
        let mut next = *last;
        for ((value, &floor), &upper) in values.zip(self.normalized_upper.iter().rev()) {
            *value -= upper * next;
            if !value.is_finite() {
                return Err(Error::Range);
            }
            if *value < floor {
                *value = floor;
            }
            next = *value;
        }
        Ok(())
    }

    fn backward<'o>(&self, out: impl DoubleEndedIterator<Item = &'o mut f64>) -> Result<(), Error> {
        let mut values = out.rev();
        let Some(last) = values.next() else {
            return Ok(());
        };
        let mut next = *last;
        for (value, &upper) in values.zip(self.normalized_upper.iter().rev()) {
            *value -= upper * next;
            if !value.is_finite() {
                return Err(Error::Range);
            }
            next = *value;
        }
        Ok(())
    }

    pub fn solve_many_into(
        &self,
        rhs_count: usize,
        rhs: &[f64],
        out: &mut [f64],
    ) -> Result<(), Error> {
        let size = self
            .matrix
            .len()
            .checked_mul(rhs_count)
            .ok_or(Error::Shape)?;
        if rhs.len() != size || out.len() != size {
            return Err(Error::Shape);
        }
        if !all_finite(rhs) {
            return Err(Error::NonFinite);
        }
        if size == 0 {
            return Ok(());
        }
        #[cfg(feature = "simd")]
        {
            lanes::solve(self, rhs_count, rhs, out)
        }
        #[cfg(not(feature = "simd"))]
        {
            self.solve_columns(rhs_count, rhs, out, 0)
        }
    }

    // Same recurrence as solve_into, with interleaved RHS/output addressing.
    fn solve_columns(
        &self,
        count: usize,
        rhs: &[f64],
        out: &mut [f64],
        start: usize,
    ) -> Result<(), Error> {
        if self.matrix.len() == 0 {
            return Ok(());
        }
        for column in start..count {
            self.forward(
                rhs[column..].iter().step_by(count),
                out[column..].iter_mut().step_by(count),
            )?;
            self.backward(out[column..].iter_mut().step_by(count))?;
        }
        Ok(())
    }

    fn certify_residual(
        &self,
        rhs: &[f64],
        candidate: &[f64],
    ) -> Result<ResidualCertificate, Error> {
        let a = self.matrix;
        if rhs.len() != a.len() || candidate.len() != a.len() {
            return Err(Error::Shape);
        }
        if !all_finite(rhs) || !all_finite(candidate) {
            return Err(Error::NonFinite);
        }
        if a.len() == 0 {
            return Ok(ResidualCertificate { residual: 0.0 });
        }
        let mut residual: f64 = 0.0;
        for i in 0..a.len() {
            let mut row = point_product(a.diagonal[i], candidate[i])?;
            if i > 0 {
                let term = point_product(a.lower[i - 1], candidate[i - 1])?;
                row = row.checked_add(term).map_err(|_| Error::Range)?;
            }
            if i + 1 < a.len() {
                let term = point_product(a.upper[i], candidate[i + 1])?;
                row = row.checked_add(term).map_err(|_| Error::Range)?;
            }
            row = row.checked_sub(point(rhs[i])?).map_err(|_| Error::Range)?;
            residual = residual.max(row.abs().upper());
        }
        Ok(ResidualCertificate { residual })
    }
}

/// Factors carrying a strict dominance margin and a solution-error certificate.
#[derive(Debug)]
pub struct ThomasFactors<'a, 'w> {
    factors: Factors<'a, 'w>,
    margin: f64,
}

impl ThomasFactors<'_, '_> {
    /// Smallest absolute computed pivot, or None for an empty matrix.
    /// O(n), allocation-free, with no rounding beyond exact absolute value.
    /// Comparing it to a caller's positive floor is equivalent to comparing
    /// every computed pivot. In exact arithmetic every pivot of an admitted
    /// matrix has magnitude at least [`DominantTridiagonal::dominance_margin`]
    /// (`docs/tridiagonal.md`); no such bound is proved for this computed
    /// statistic. It is not a condition estimate or singularity test.
    ///
    /// ```
    /// use morphiq_numerics::linalg::tridiagonal::DominantTridiagonal;
    /// let matrix = DominantTridiagonal::new(&[1.0], &[2.0, 2.0], &[1.0]).unwrap();
    /// let mut pivots = [0.0; 2];
    /// let mut upper = [0.0];
    /// let factors = matrix.factor_into(&mut pivots, &mut upper).unwrap();
    /// assert_eq!(factors.min_abs_pivot(), Some(1.5));
    /// ```
    #[must_use]
    pub fn min_abs_pivot(&self) -> Option<f64> {
        self.factors.min_abs_pivot()
    }

    /// Solve a new RHS in O(n) work without allocation or refactorization.
    ///
    /// Each multiplication, subtraction and division is separately rounded.
    /// Every output is finite on success. Use [`Self::certify`] to obtain a
    /// quantitative bound, not an assumed accuracy tolerance.
    ///
    /// # Errors
    /// [`Error::Shape`] or [`Error::NonFinite`] leaves output unchanged.
    /// [`Error::Range`] may leave a partial output, which must not be used.
    pub fn solve_into(&self, rhs: &[f64], out: &mut [f64]) -> Result<(), Error> {
        self.factors.solve_into(rhs, out)
    }

    /// The Brennan–Schwartz sweep for `x >= obstacle` (`docs/tridiagonal.md`,
    /// Obstacle solves): [`Self::solve_into`]'s forward recurrence, then its
    /// back substitution from the last row with each value raised to its
    /// obstacle before the next row consumes it. A value below its obstacle
    /// takes the obstacle; any other value, including a signed-zero tie, is
    /// kept. With an obstacle below every unconstrained value the bits are
    /// [`Self::solve_into`]'s.
    ///
    /// In exact arithmetic the sweep solves `min(A x - rhs, x - obstacle) = 0`
    /// for an M-matrix when the solution's contact set ends at the last row
    /// (reverse the system's rows for one beginning at the first). Rounding can
    /// still refuse such a problem where the solution passes close to the
    /// obstacle. Every result is checked against the original
    /// matrix in one further O(n) pass: success means the output is an exact
    /// solution of the problem with each `rhs` entry perturbed by at most
    /// twice its row's rounding bound (`docs/tridiagonal.md`, Obstacle solves).
    ///
    /// # Errors
    /// [`Error::Shape`] or [`Error::NonFinite`] (in `rhs` or `obstacle`)
    /// leaves output unchanged; [`Error::Range`] invalidates the partially
    /// written output. [`Error::NotComplementary`] leaves the unverified
    /// sweep, finite and at or above the obstacle, for the caller's fallback.
    pub fn solve_obstacle_into(
        &self,
        rhs: &[f64],
        obstacle: &[f64],
        out: &mut [f64],
    ) -> Result<(), Error> {
        self.factors.solve_obstacle_into(rhs, obstacle, out)
    }

    /// [`Self::solve_obstacle_into`], then policy iteration on the contact
    /// set if the sweep's result is refused (`docs/tridiagonal.md`, Policy
    /// iteration). It serves contact sets the sweep doesn't solve, such as an
    /// interior block of rows.
    ///
    /// Each policy solve is one Thomas solve of the system with the contact
    /// rows replaced by `x = obstacle`, its normalized upper coefficients in
    /// the workspace `normalized_upper` (`n - 1` entries); `pivots` (`n`
    /// entries) holds the policy, one state per row. A contact row whose residual
    /// is below its bound is then released and a row below its obstacle is
    /// taken, unless it has been released three times: such a row is never
    /// taken again. An iterate is returned only if it is at or above the obstacle on
    /// every row and passes the sweep's check on the original matrix, so
    /// success carries [`Self::solve_obstacle_into`]'s guarantee. Returns the
    /// number of policy solves: `0` if the sweep was admitted, with its bits.
    ///
    /// On strictly dominant M-matrices the exact-solution margins or row-local
    /// witness conditions in `docs/tridiagonal.md` (Policy iteration) guarantee
    /// a solution or `Range`; elsewhere success is not promised. At most
    /// `max(64, 6n + 1)` policy solves run.
    ///
    /// # Errors
    /// [`Error::Shape`] or [`Error::NonFinite`] leaves output unchanged.
    /// [`Error::Range`] (an unrepresentable step or a zero pivot in a policy
    /// solve) and [`Error::NotComplementary`] (no admitted iterate; the row is
    /// the last iterate's first failing one) leave no result in the output or
    /// the workspace.
    pub fn solve_obstacle_policy_into(
        &self,
        rhs: &[f64],
        obstacle: &[f64],
        pivots: &mut [f64],
        normalized_upper: &mut [f64],
        out: &mut [f64],
    ) -> Result<usize, Error> {
        self.factors
            .solve_obstacle_policy_into(rhs, obstacle, pivots, normalized_upper, out)
    }

    /// Solve `rhs_count` right-hand sides sharing these factors.
    ///
    /// Both slices have exactly `matrix.len() * rhs_count` entries, interleaved
    /// by row: entry `(row, column)` is at `row * rhs_count + column`.
    /// Every column returns the bits of [`Self::solve_into`] on that RHS.
    /// With `simd`, independent columns run on SSE2/AVX2/AVX-512 or NEON;
    /// `std` enables runtime detection. Other builds use the scalar recurrence.
    /// No packing, allocation, refactorization or reciprocal substitution occurs.
    /// Work is O(n * rhs_count), with O(1) auxiliary storage. Zero rows or zero
    /// RHSs succeed with empty slices.
    ///
    /// ```
    /// use morphiq_numerics::linalg::tridiagonal::DominantTridiagonal;
    /// let matrix = DominantTridiagonal::new(&[1.0], &[2.0, 2.0], &[1.0]).unwrap();
    /// let mut pivots = [0.0; 2];
    /// let mut upper = [0.0];
    /// let factors = matrix.factor_into(&mut pivots, &mut upper).unwrap();
    /// let mut out = [0.0; 4];
    /// factors.solve_many_into(2, &[3.0, 0.0, 3.0, 3.0], &mut out).unwrap();
    /// assert_eq!(out, [1.0, -1.0, 1.0, 2.0]);
    /// ```
    ///
    /// # Errors
    /// [`Error::Shape`] (including dimension-product overflow) and
    /// [`Error::NonFinite`] leave the entire output unchanged. On
    /// [`Error::Range`] discard the entire output; the partially written
    /// contents and processing order are backend-dependent.
    pub fn solve_many_into(
        &self,
        rhs_count: usize,
        rhs: &[f64],
        out: &mut [f64],
    ) -> Result<(), Error> {
        self.factors.solve_many_into(rhs_count, rhs, out)
    }

    /// Enclose the residual and solution error of any finite candidate vector.
    ///
    /// If `rho` encloses `max |A*x-rhs|` and `m` is the positive dominance
    /// margin, `max |x-x_exact| <= rho/m`. This also bounds an absolute RHS
    /// perturbation making the candidate exact. It is not a condition estimate
    /// or a small relative-error promise. The O(n) check allocates nothing.
    ///
    /// # Errors
    /// [`Error::Shape`], [`Error::NonFinite`] or [`Error::Range`] if a finite
    /// outward enclosure is unavailable, even when the solution itself is finite.
    pub fn certify(&self, rhs: &[f64], candidate: &[f64]) -> Result<Certificate, Error> {
        let residual = self.factors.certify_residual(rhs, candidate)?.residual;
        if self.factors.matrix.len() == 0 {
            return Ok(Certificate {
                residual,
                error: 0.0,
            });
        }
        // Direct positive division avoids an overflowing reciprocal for tiny
        // margins. The successor encloses rounding, including underflow.
        let error = (residual / self.margin).next_up();
        if !error.is_finite() {
            return Err(Error::Range);
        }
        Ok(Certificate { residual, error })
    }
}

/// Factors for the sign domain, with residual-only certification.
///
/// The private matrix/factor borrows prevent stale or mismatched factors.
/// The dominance-only solution-error certificate is deliberately unavailable.
///
/// ```
/// use morphiq_numerics::linalg::tridiagonal::SignTridiagonal;
/// let matrix = SignTridiagonal::new(&[-3.0; 2], &[2.0; 3], &[3.0; 2]).unwrap();
/// let mut pivots = [0.0; 3];
/// let mut upper = [0.0; 2];
/// let factors = matrix.factor_into(&mut pivots, &mut upper).unwrap();
/// let mut out = [0.0; 3];
/// factors.solve_into(&[-4.0, 2.0, 12.0], &mut out).unwrap();
/// let residual = factors.certify_residual(&[-4.0, 2.0, 12.0], &out).unwrap();
/// assert!(residual.max_residual().is_finite());
/// ```
///
/// ```compile_fail
/// use morphiq_numerics::linalg::tridiagonal::SignTridiagonal;
/// let mut p = [0.0];
/// let f = SignTridiagonal::new(&[], &[1.0], &[]).unwrap()
///     .factor_into(&mut p, &mut []).unwrap();
/// f.certify(&[1.0], &[1.0]); // no dominance evidence
/// ```
///
/// ```compile_fail
/// use morphiq_numerics::linalg::tridiagonal::SignTridiagonal;
/// let mut diagonal = [1.0];
/// let mut p = [0.0];
/// let f = SignTridiagonal::new(&[], &diagonal, &[]).unwrap()
///     .factor_into(&mut p, &mut []).unwrap();
/// diagonal[0] = 2.0;
/// f.solve_into(&[1.0], &mut [0.0]).unwrap();
/// ```
#[derive(Debug)]
pub struct SignThomasFactors<'a, 'w> {
    factors: Factors<'a, 'w>,
}

impl SignThomasFactors<'_, '_> {
    /// Finite fixed-order approximation using the shared Thomas recurrence.
    /// Same operation order and O(n) allocation-free work as
    /// [`ThomasFactors::solve_into`]; no forward-error guarantee.
    ///
    /// # Errors
    /// [`Error::Shape`] and [`Error::NonFinite`] leave output unchanged;
    /// [`Error::Range`] invalidates the entire partially written output.
    pub fn solve_into(&self, rhs: &[f64], out: &mut [f64]) -> Result<(), Error> {
        self.factors.solve_into(rhs, out)
    }

    /// The Brennan–Schwartz sweep for `x >= obstacle` (`docs/tridiagonal.md`,
    /// Obstacle solves): [`Self::solve_into`]'s forward recurrence, then its
    /// back substitution from the last row with each value raised to its
    /// obstacle before the next row consumes it. A value below its obstacle
    /// takes the obstacle; any other value, including a signed-zero tie, is
    /// kept. With an obstacle below every unconstrained value the bits are
    /// [`Self::solve_into`]'s.
    ///
    /// In exact arithmetic the sweep solves `min(A x - rhs, x - obstacle) = 0`
    /// for an M-matrix when the solution's contact set ends at the last row
    /// (reverse the system's rows for one beginning at the first). Rounding can
    /// still refuse such a problem where the solution passes close to the
    /// obstacle. Every result is checked against the original
    /// matrix in one further O(n) pass: success means the output is an exact
    /// solution of the problem with each `rhs` entry perturbed by at most
    /// twice its row's rounding bound (`docs/tridiagonal.md`, Obstacle solves).
    ///
    /// # Errors
    /// [`Error::Shape`] or [`Error::NonFinite`] (in `rhs` or `obstacle`)
    /// leaves output unchanged; [`Error::Range`] invalidates the partially
    /// written output. [`Error::NotComplementary`] leaves the unverified
    /// sweep, finite and at or above the obstacle, for the caller's fallback.
    pub fn solve_obstacle_into(
        &self,
        rhs: &[f64],
        obstacle: &[f64],
        out: &mut [f64],
    ) -> Result<(), Error> {
        self.factors.solve_obstacle_into(rhs, obstacle, out)
    }

    /// [`Self::solve_obstacle_into`], then policy iteration on the contact
    /// set if the sweep's result is refused (`docs/tridiagonal.md`, Policy
    /// iteration). It serves contact sets the sweep doesn't solve, such as an
    /// interior block of rows.
    ///
    /// Each policy solve is one Thomas solve of the system with the contact
    /// rows replaced by `x = obstacle`, its normalized upper coefficients in
    /// the workspace `normalized_upper` (`n - 1` entries); `pivots` (`n`
    /// entries) holds the policy, one state per row. A contact row whose residual
    /// is below its bound is then released and a row below its obstacle is
    /// taken, unless it has been released three times: such a row is never
    /// taken again. An iterate is returned only if it is at or above the obstacle on
    /// every row and passes the sweep's check on the original matrix, so
    /// success carries [`Self::solve_obstacle_into`]'s guarantee. Returns the
    /// number of policy solves: `0` if the sweep was admitted, with its bits.
    ///
    /// On strictly dominant M-matrices the exact-solution margins or row-local
    /// witness conditions in `docs/tridiagonal.md` (Policy iteration) guarantee
    /// a solution or `Range`; elsewhere success is not promised. At most
    /// `max(64, 6n + 1)` policy solves run.
    ///
    /// # Errors
    /// [`Error::Shape`] or [`Error::NonFinite`] leaves output unchanged.
    /// [`Error::Range`] (an unrepresentable step or a zero pivot in a policy
    /// solve) and [`Error::NotComplementary`] (no admitted iterate; the row is
    /// the last iterate's first failing one) leave no result in the output or
    /// the workspace.
    pub fn solve_obstacle_policy_into(
        &self,
        rhs: &[f64],
        obstacle: &[f64],
        pivots: &mut [f64],
        normalized_upper: &mut [f64],
        out: &mut [f64],
    ) -> Result<usize, Error> {
        self.factors
            .solve_obstacle_policy_into(rhs, obstacle, pivots, normalized_upper, out)
    }

    /// Solve row-interleaved RHS columns using the shared scalar/SIMD kernel.
    /// Layout, complexity and bit equality follow [`ThomasFactors::solve_many_into`].
    ///
    /// # Errors
    /// [`Error::Shape`] (including size overflow) and [`Error::NonFinite`] leave
    /// output unchanged. [`Error::Range`] invalidates the entire output, whose
    /// partial contents depend on backend traversal. Empty batches succeed.
    pub fn solve_many_into(
        &self,
        rhs_count: usize,
        rhs: &[f64],
        out: &mut [f64],
    ) -> Result<(), Error> {
        self.factors.solve_many_into(rhs_count, rhs, out)
    }

    /// Enclose `max |A*x-rhs|` for any finite candidate in O(n), without allocation.
    /// This bounds an absolute RHS perturbation making the candidate exact;
    /// it does not bound solution error. The original matrix is used.
    ///
    /// # Errors
    /// [`Error::Shape`], [`Error::NonFinite`] or [`Error::Range`] if a finite
    /// outward residual enclosure is unavailable, even after a successful solve.
    pub fn certify_residual(
        &self,
        rhs: &[f64],
        candidate: &[f64],
    ) -> Result<ResidualCertificate, Error> {
        self.factors.certify_residual(rhs, candidate)
    }
}

/// Absolute RHS backward-error enclosure, without a solution-error bound.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ResidualCertificate {
    residual: f64,
}

impl ResidualCertificate {
    /// Upper bound on the exact `max |A*x-rhs|` for the supplied candidate.
    #[must_use]
    pub fn max_residual(&self) -> f64 {
        self.residual
    }
}

/// Conservative absolute bounds for one matrix/RHS/candidate combination.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Certificate {
    residual: f64,
    error: f64,
}

impl Certificate {
    /// Upper bound on `max |A*x-rhs|`, also an absolute RHS backward-error bound.
    #[must_use]
    pub fn max_residual(&self) -> f64 {
        self.residual
    }
    /// Upper bound on `max |x-x_exact|` for the exact binary64 input system.
    #[must_use]
    pub fn max_solution_error(&self) -> f64 {
        self.error
    }
}

/// One lane-kernel chunk on backend `k`, for the internal cross-check: the
/// `K::LANES` columns of the row-major `rhs` (`pivots.len()` rows) solved by the
/// lanes' recurrence from the given factors, or `None` where it refuses.
#[cfg(all(test, feature = "simd"))]
pub(crate) fn crosscheck_lane_chunk<K: morphiq_numerics_arch::Simd>(
    k: K,
    lower: &[f64],
    pivots: &[f64],
    normalized_upper: &[f64],
    rhs: &[f64],
) -> Option<std::vec::Vec<f64>> {
    let count = K::LANES;
    let factors = Factors {
        matrix: Coefficients {
            lower,
            diagonal: pivots,
            upper: normalized_upper,
        },
        pivots,
        normalized_upper,
    };
    let mut out = std::vec![0.0; rhs.len()];
    let mut batch = lanes::Batch {
        factors: &factors,
        count,
        rhs,
        out: &mut out,
        start: 0,
    };
    match k.vectorize(&mut batch) {
        Ok(end) => {
            assert_eq!(end, count);
            Some(out)
        }
        Err(_) => None,
    }
}

#[cfg(test)]
mod tests;
