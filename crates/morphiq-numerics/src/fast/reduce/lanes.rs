//! Placement of the fixed 32-residue graph in the architecture's lanes.
//!
//! The representation is selected once by the checked row owner. `PAIRS`
//! denotes a real-owned 2*n slice, not adjacent independent component borrows.
//! The graph has separately rounded products and additions. The scaled path
//! uses the exact FMA identities derived in `docs/fast-reductions.md`.

use morphiq_numerics_arch::{Simd, WithSimd};

/// Checked original columns, not arbitrary producers. Advancing these two
/// spans together avoids retaining 32 independently checked offset ranges.
struct ColumnTerms<'a, 'b> {
    real: core::slice::ChunksExact<'a, f64>,
    imaginary: core::slice::ChunksExact<'b, f64>,
    row: usize,
    end: usize,
}

impl ColumnTerms<'_, '_> {
    #[inline(always)]
    fn next<S: Simd>(&mut self, s: S) -> S::F {
        if let Some(re) = self.real.next() {
            let im = self.imaginary.next().expect("equal checked column counts");
            self.term(s, re, im)
        } else {
            s.splat(0.0)
        }
    }

    #[inline(always)]
    fn term<S: Simd>(&self, s: S, re: &[f64], im: &[f64]) -> S::F {
        let re = s.load_partial(&re[self.row..self.end]);
        let im = s.load_partial(&im[self.row..self.end]);
        s.add(s.mul(re, re), s.mul(im, im))
    }

    #[inline(always)]
    fn skip_columns(&mut self, count: usize) {
        self.real.nth(count - 1).expect("checked column span");
        self.imaginary
            .nth(count - 1)
            .expect("equal checked column counts");
    }

    #[inline(always)]
    fn first_residue<S: Simd>(&mut self, s: S) -> S::F {
        let first = self.next(s);
        if self.real.len() == super::PARTIALS {
            // Exactly one term revisits residue zero before the tree merges.
            let re = self.real.next_back().expect("final checked column");
            let im = self
                .imaginary
                .next_back()
                .expect("equal checked column counts");
            s.add(first, self.term(s, re, im))
        } else {
            first
        }
    }
}

#[inline(always)]
fn column_subtree8<S: Simd>(s: S, first: S::F, terms: &mut ColumnTerms<'_, '_>) -> S::F {
    let ab = s.add(first, terms.next(s));
    let cd = s.add(terms.next(s), terms.next(s));
    let left = s.add(ab, cd);
    let ef = s.add(terms.next(s), terms.next(s));
    let gh = s.add(terms.next(s), terms.next(s));
    s.add(left, s.add(ef, gh))
}

// The remainder of chunks_exact_mut has strictly fewer rows than a full
// packet. For two lanes this fixes the final load width at one element.
#[inline(always)]
fn column_packet_end<S: Simd, const LAST: bool>(row: usize, rows: usize) -> usize {
    if LAST {
        let remaining = rows.checked_sub(row).expect("valid final packet");
        assert!(remaining > 0 && remaining < S::LANES);
        if S::LANES == 2 { row + 1 } else { rows }
    } else {
        row.checked_add(S::LANES).expect("full row packet")
    }
}

/// One packet of independent rows from `row`: `S::LANES` rows, or with
/// `LAST` the rows that remain. All additions are pointwise: unlike the
/// within-row kernels, this path never horizontally combines lanes. Lanes past
/// the last row load `+0` and are not results.
#[inline(always)]
pub(super) fn column_rows<S: Simd, const LAST: bool>(
    s: S,
    real: crate::reduce::ColumnMajorRows<'_>,
    imaginary: crate::reduce::ColumnMajorRows<'_>,
    row: usize,
) -> S::F {
    let end = column_packet_end::<S, LAST>(row, real.rows());
    // Carry the packet bound into the arithmetic's feature-enabled body.
    // These are packet checks, not revalidation of each logical element.
    assert!(end <= real.rows() && end <= imaginary.rows());
    let mut terms = ColumnTerms {
        real: real.columns(),
        imaginary: imaginary.columns(),
        row,
        end,
    };
    let a = column_subtree8(s, terms.first_residue(s), &mut terms);
    let b = column_subtree8(s, terms.next(s), &mut terms);
    let c = column_subtree8(s, terms.next(s), &mut terms);
    let d = column_subtree8(s, terms.next(s), &mut terms);
    s.add(s.add(a, b), s.add(c, d))
}

/// One packet of independent rows with more than 33 columns, as for
/// [`column_rows`]. Residue `r` accumulates columns `r, r + 32, ...` in order;
/// each quarter of the residues is one pass over its own columns, so its eight
/// partial vectors stay in registers. The merge is pointwise.
#[inline(always)]
pub(super) fn column_rows_long<S: Simd, const LAST: bool>(
    s: S,
    real: crate::reduce::ColumnMajorRows<'_>,
    imaginary: crate::reduce::ColumnMajorRows<'_>,
    row: usize,
) -> S::F {
    let packet = ColumnPacket {
        real,
        imaginary,
        row,
    };
    let columns = real.column_count();
    assert!(columns == imaginary.column_count() && columns > super::PARTIALS);
    let a = packet.quarter::<S, LAST>(s, 0, columns);
    let b = packet.quarter::<S, LAST>(s, 8, columns);
    let c = packet.quarter::<S, LAST>(s, 16, columns);
    let d = packet.quarter::<S, LAST>(s, 24, columns);
    s.add(s.add(a, b), s.add(c, d))
}

#[derive(Clone, Copy)]
struct ColumnPacket<'a, 'b> {
    real: crate::reduce::ColumnMajorRows<'a>,
    imaginary: crate::reduce::ColumnMajorRows<'b>,
    row: usize,
}

impl ColumnPacket<'_, '_> {
    /// The eight-leaf subtree root of residues `lo..lo + 8`. Plain loops, not
    /// array-builder closures: a closure can be outlined into baseline code.
    // Share one eight-residue loop across the four NEON quarters. Runtime
    // x86 selection needs the body inside the caller's target-feature boundary.
    #[cfg_attr(target_arch = "aarch64", inline(never))]
    #[cfg_attr(not(target_arch = "aarch64"), inline(always))]
    fn quarter<S: Simd, const LAST: bool>(self, s: S, lo: usize, columns: usize) -> S::F {
        let end = column_packet_end::<S, LAST>(self.row, self.real.rows());
        assert!(end <= self.real.rows() && end <= self.imaginary.rows());
        const P: usize = super::PARTIALS;
        let mut terms = ColumnTerms {
            real: self.real.columns(),
            imaginary: self.imaginary.columns(),
            row: self.row,
            end,
        };
        // Each visit consumes eight consecutive columns. Skip the other
        // three quarters before each subsequent visit (column_quarter_visit).
        if lo != 0 {
            terms.skip_columns(lo);
        }
        let mut p = [s.splat(0.0); 8];
        for partial in &mut p {
            *partial = terms.next(s);
        }
        for _ in 1..columns / P {
            terms.skip_columns(P - 8);
            for partial in &mut p {
                *partial = s.add(*partial, terms.next(s));
            }
        }
        // Absent tail residues retain their partials' bits.
        let tail = (columns % P).saturating_sub(lo).min(8);
        if tail != 0 {
            terms.skip_columns(P - 8);
            for partial in &mut p[..tail] {
                *partial = s.add(*partial, terms.next(s));
            }
        }
        let left = s.add(s.add(p[0], p[1]), s.add(p[2], p[3]));
        s.add(left, s.add(s.add(p[4], p[5]), s.add(p[6], p[7])))
    }
}

// Subnormal products and sums take a microcode assist on Intel x86 cores.
// A block holding a tiny nonzero component is evaluated with every value scaled
// by 2^52: products and sums then stay normal, and each scaled value is exactly
// 2^52 times the unscaled one; see FastReduceScaled.v and the derivation.
const TINY_ASSISTS: bool = cfg!(target_arch = "x86_64");
const SCALED_GRID: f64 = f64::from_bits(0x0350_0000_0000_0000); // 2^-970
const UNSCALE: f64 = f64::from_bits(0x3cb0_0000_0000_0000); // 2^-52
const RESCALE: f64 = f64::from_bits(0x4330_0000_0000_0000); // 2^52
const MIN_NORMAL: f64 = f64::MIN_POSITIVE;
const TINY: f64 = f64::from_bits(0x2000_0000_0000_0000); // 2^-511

/// Plain products, or products in the scaled domain.
const PLAIN: u8 = 0;
const PLAIN_SWAPPED: u8 = 1;
const SCALED: u8 = 2;

// One below the encoding: +0 becomes a NaN, so the ordered comparison is false.
#[inline(always)]
fn below<S: Simd>(s: S, nonnegative: S::F) -> S::F {
    s.to_float(s.sub_u(s.to_bits(nonnegative), s.splat_bits(1)))
}

/// `x*x` rounded, or in the scaled domain `2^52 * RN(x*x)`: there a square
/// below 2^-1022 rounds on its subnormal grid through the fused addend.
/// `tiny` records which lanes of this vector are below the square boundary.
#[inline(always)]
fn square<S: Simd, const MODE: u8>(s: S, x: S::F, tiny: &mut S::M) -> S::F {
    if MODE != SCALED {
        return s.mul(x, x);
    }
    // Below the boundary: f = 2^-1022 + RN(x*x) exactly, on its normal
    // binade's grid, and 2^52 * f - 2^-970 = 2^52 * RN(x*x) exactly.
    // Elsewhere both addends are zero: 2^52 * RN(x*x).
    let below_boundary = s.lt(s.abs(x), s.splat(TINY));
    *tiny = below_boundary;
    let f = s.mul_add(x, x, s.keep(below_boundary, s.splat(MIN_NORMAL)));
    let f = f.expect("tiny path requires FMA");
    let bias = s.keep(below_boundary, s.splat(-SCALED_GRID));
    s.mul_add(f, s.splat(RESCALE), bias)
        .expect("tiny path requires FMA")
}

/// Long native-pair rows at width four keep residues `[4k, 4k+2, 4k+1,
/// 4k+3]` in vector `k`: the per-half pairwise add of two squared vectors
/// leaves them there. The first merge maps them into the half placement.
#[inline(always)]
const fn swapped_pairs<S: Simd, const PAIRS: bool, const MODE: u8>() -> bool {
    PAIRS && MODE != PLAIN && S::LANES == 4
}

/// First merge level at width four. Pair inputs hold `[0,2,1,3]` within
/// each four-leaf group; split inputs hold the natural order. Join groups
/// sixteen leaves apart, producing
/// adjacent two-leaf roots in the half placement used by `halves_root4`.
#[inline(always)]
fn first_halves_merge<S: Simd, const PAIRS: bool>(s: S, a: S::F, b: S::F) -> S::F {
    if !PAIRS {
        return s.pairwise_add(a, b);
    }
    let (a, b) = (s.store(a), s.store(b));
    let (mut low, mut high) = (a, b);
    low.as_mut()[2] = b.as_ref()[0];
    low.as_mut()[3] = b.as_ref()[1];
    high.as_mut()[0] = a.as_ref()[2];
    high.as_mut()[1] = a.as_ref()[3];
    s.add(s.load(low), s.load(high))
}

#[inline(always)]
fn no_lanes<S: Simd>(s: S) -> S::M {
    s.lt(s.splat(1.0), s.splat(0.0))
}

#[inline(always)]
fn full_terms<S: Simd, const PAIRS: bool>(s: S, re: &[f64], im: &[f64], column: usize) -> S::F {
    let mut unused = no_lanes(s);
    full_terms_in::<S, PAIRS, PLAIN>(s, re, im, column, &mut unused)
}

#[inline(always)]
fn full_terms_in<S: Simd, const PAIRS: bool, const MODE: u8>(
    s: S,
    re: &[f64],
    im: &[f64],
    column: usize,
    tiny: &mut S::M,
) -> S::F {
    if PAIRS {
        let start = 2 * column;
        let a = s.load_partial(&re[start..start + S::LANES]);
        let b = s.load_partial(&re[start + S::LANES..start + 2 * S::LANES]);
        let (a, b) = (square::<S, MODE>(s, a, tiny), square::<S, MODE>(s, b, tiny));
        if swapped_pairs::<S, PAIRS, MODE>() {
            s.pairwise_add_halves(a, b)
        } else {
            s.pairwise_add(a, b)
        }
    } else {
        let a = s.load_partial(&re[column..column + S::LANES]);
        let b = s.load_partial(&im[column..column + S::LANES]);
        let (a, b) = (square::<S, MODE>(s, a, tiny), square::<S, MODE>(s, b, tiny));
        s.add(a, b)
    }
}

#[inline(always)]
fn partial_terms<S: Simd, const PAIRS: bool>(
    s: S,
    re: &[f64],
    im: &[f64],
    column: usize,
    columns: usize,
) -> S::F {
    partial_terms_in::<S, PAIRS, PLAIN>(s, re, im, column, columns)
}

#[inline(always)]
fn partial_terms_in<S: Simd, const PAIRS: bool, const MODE: u8>(
    s: S,
    re: &[f64],
    im: &[f64],
    column: usize,
    columns: usize,
) -> S::F {
    let mut unused = no_lanes(s);
    if column >= columns {
        return s.splat(0.0);
    }
    let count = (columns - column).min(S::LANES);
    if count == S::LANES {
        return full_terms_in::<S, PAIRS, MODE>(s, re, im, column, &mut unused);
    }
    if PAIRS {
        let values = &re[2 * column..2 * (column + count)];
        let split = values.len().min(S::LANES);
        let a = square::<S, MODE>(s, s.load_partial(&values[..split]), &mut unused);
        let b = square::<S, MODE>(s, s.load_partial(&values[split..]), &mut unused);
        if swapped_pairs::<S, PAIRS, MODE>() {
            s.pairwise_add_halves(a, b)
        } else {
            s.pairwise_add(a, b)
        }
    } else {
        let a = square::<S, MODE>(s, s.load_partial(&re[column..column + count]), &mut unused);
        let b = square::<S, MODE>(s, s.load_partial(&im[column..column + count]), &mut unused);
        s.add(a, b)
    }
}

#[inline(always)]
fn merge4<S: Simd>(s: S, a: S::F, b: S::F, c: S::F, d: S::F) -> S::F {
    s.pairwise_add(s.pairwise_add(a, b), s.pairwise_add(c, d))
}

#[inline(always)]
fn merge8<S: Simd>(s: S, [a, b, c, d, e, f, g, h]: [S::F; 8]) -> S::F {
    s.pairwise_add(merge4(s, a, b, c, d), merge4(s, e, f, g, h))
}

/// Keep term formation inside the caller's selected target-feature envelope.
/// A captured arithmetic closure can be outlined into baseline-feature code.
#[inline(always)]
fn subtree_term<S: Simd, const PAIRS: bool, const FULL: bool>(
    s: S,
    re: &[f64],
    im: &[f64],
    column: usize,
    columns: usize,
) -> S::F {
    if FULL {
        full_terms::<S, PAIRS>(s, re, im, column)
    } else {
        partial_terms::<S, PAIRS>(s, re, im, column, columns)
    }
}

/// One vector of adjacent subtree roots covering exactly eight logical leaves.
/// A two-lane backend retains two four-leaf roots, not eight scalar partials.
#[inline(always)]
fn subtree8<S: Simd, const PAIRS: bool, const FULL: bool>(
    s: S,
    re: &[f64],
    im: &[f64],
    column: usize,
    columns: usize,
    a: S::F,
) -> S::F {
    if S::LANES == 8 {
        return a;
    }
    let ab = s.pairwise_add(
        a,
        subtree_term::<S, PAIRS, FULL>(s, re, im, column + S::LANES, columns),
    );
    if S::LANES == 4 {
        return ab;
    }
    let cd = s.pairwise_add(
        subtree_term::<S, PAIRS, FULL>(s, re, im, column + 2 * S::LANES, columns),
        subtree_term::<S, PAIRS, FULL>(s, re, im, column + 3 * S::LANES, columns),
    );
    let abcd = s.pairwise_add(ab, cd);
    if S::LANES == 2 {
        return abcd;
    }
    s.pairwise_add(
        abcd,
        merge4(
            s,
            subtree_term::<S, PAIRS, FULL>(s, re, im, column + 4, columns),
            subtree_term::<S, PAIRS, FULL>(s, re, im, column + 5, columns),
            subtree_term::<S, PAIRS, FULL>(s, re, im, column + 6, columns),
            subtree_term::<S, PAIRS, FULL>(s, re, im, column + 7, columns),
        ),
    )
}

// The only updated residue is lane zero of the first vector. Preserve every
// other lane's original bits.
#[inline(always)]
fn add_first_lane<S: Simd>(s: S, first: S::F, tail: f64) -> S::F {
    s.select(s.mask_from_bits(1), s.add(first, s.splat(tail)), first)
}

#[inline(always)]
fn short<S: Simd, const PAIRS: bool, const FULL: bool, const TAIL: bool>(
    s: S,
    re: &[f64],
    im: &[f64],
    columns: usize,
) -> f64 {
    let first = subtree_term::<S, PAIRS, FULL>(s, re, im, 0, columns);
    let first = if TAIL {
        let (re, im) = if PAIRS {
            (re[64], re[65])
        } else {
            (re[32], im[32])
        };
        add_first_lane(s, first, re * re + im * im)
    } else {
        first
    };
    let a = subtree8::<S, PAIRS, FULL>(s, re, im, 0, columns, first);
    let b = subtree8::<S, PAIRS, FULL>(
        s,
        re,
        im,
        8,
        columns,
        subtree_term::<S, PAIRS, FULL>(s, re, im, 8, columns),
    );
    let c = subtree8::<S, PAIRS, FULL>(
        s,
        re,
        im,
        16,
        columns,
        subtree_term::<S, PAIRS, FULL>(s, re, im, 16, columns),
    );
    let d = subtree8::<S, PAIRS, FULL>(
        s,
        re,
        im,
        24,
        columns,
        subtree_term::<S, PAIRS, FULL>(s, re, im, 24, columns),
    );
    s.horizontal_adjacent(merge4(s, a, b, c, d))
}

/// Short distance and reference-energy reduction over two equal-length slices.
pub(super) struct ShortDistance<'a> {
    pub(super) x: &'a [f64],
    pub(super) y: &'a [f64],
}

impl WithSimd for ShortDistance<'_> {
    type Output = super::EnergyPair;

    #[inline(always)]
    fn with<S: Simd>(self, s: S) -> Self::Output {
        if TINY_ASSISTS
            && S::FMA
            && S::LANES == 4
            && self.x.len() >= 32
            && leading_tiny_rows::<S, false>(s, self.x, self.y)
            && let Some(pair) = scaled_distance(s, self.x, self.y)
        {
            return pair;
        }
        if S::LANES == 4 && self.x.len() >= 32 {
            return halves_distance(s, self.x, self.y);
        }
        let (x, xt) = self.x.as_chunks::<8>();
        let (y, yt) = self.y.as_chunks::<8>();
        let (a, b, c, d) = if let ([a, b, c, d], [e, f, g, h]) = (x, y) {
            let mut first = distance_terms(s, a, e, 0);
            if let ([xt], [yt]) = (xt, yt) {
                let d = xt - yt;
                first.0 = add_first_lane(s, first.0, d * d);
                first.1 = add_first_lane(s, first.1, yt * yt);
            }
            (
                distance_subtree8_from(s, a, e, first),
                distance_subtree8(s, b, f),
                distance_subtree8(s, c, g),
                distance_subtree8(s, d, h),
            )
        } else {
            // Only the chunk containing the logical end needs a padded load.
            // Subsequent chunks are all +0, including all their internal sums.
            let mut roots = [(0.0, 0.0); 4];
            for (root, (x, y)) in roots.iter_mut().zip(x.iter().zip(y)) {
                let v = distance_subtree8(s, x, y);
                *root = (s.horizontal_adjacent(v.0), s.horizontal_adjacent(v.1));
            }
            if !xt.is_empty() {
                // Fixed-index loads avoid two variable-length copies for 1..7 terms.
                let pad =
                    |tail: &[f64]| core::array::from_fn(|i| tail.get(i).copied().unwrap_or(0.0));
                let v = distance_subtree8(s, &pad(xt), &pad(yt));
                roots[x.len()] = (s.horizontal_adjacent(v.0), s.horizontal_adjacent(v.1));
            }
            let [a, b, c, d] = roots;
            return super::EnergyPair {
                squared_distance: (a.0 + b.0) + (c.0 + d.0),
                reference_energy: (a.1 + b.1) + (c.1 + d.1),
            };
        };
        super::EnergyPair {
            squared_distance: s.horizontal_adjacent(merge4(s, a.0, b.0, c.0, d.0)),
            reference_energy: s.horizontal_adjacent(merge4(s, a.1, b.1, c.1, d.1)),
        }
    }
}

// Keep the scaled evaluator and its storage outside the ordinary paths.
#[cold]
#[inline(never)]
fn scaled_distance<S: Simd>(s: S, x: &[f64], y: &[f64]) -> Option<super::EnergyPair> {
    s.vectorize(ScaledLongDistance { x, y })
}

/// Whether the leading vector of `values` holds a nonzero component whose
/// square is below 2^-1022.
#[inline(always)]
fn leading_tiny_mask<S: Simd>(s: S, values: &[f64]) -> S::M {
    let v = s.load_partial(&values[..values.len().min(S::LANES)]);
    s.lt(below(s, s.abs(v)), s.splat(TINY))
}

// Combine the two hints in lanes before one scalar branch.
#[inline(always)]
fn leading_tiny_rows<S: Simd, const PAIRS: bool>(s: S, re: &[f64], im: &[f64]) -> bool {
    let re = leading_tiny_mask(s, re);
    let any = if PAIRS {
        re
    } else {
        s.or_m(re, leading_tiny_mask(s, im))
    };
    s.mask_bits(any) != 0
}

/// Select the arithmetic domain and accumulate with the same backend token.
pub(super) struct LongDistance<'a> {
    pub(super) x: &'a [f64],
    pub(super) y: &'a [f64],
}

impl WithSimd for LongDistance<'_> {
    type Output = super::EnergyPair;

    #[inline(always)]
    fn with<S: Simd>(self, s: S) -> Self::Output {
        if TINY_ASSISTS
            && S::FMA
            && leading_tiny_rows::<S, false>(s, self.x, self.y)
            && let Some(pair) = scaled_distance(s, self.x, self.y)
        {
            return pair;
        }
        super::distance_core_long_plain(self.x, self.y)
    }
}

/// Long distance rows in the scaled domain: the residues and merge of
/// `distance_core_long_plain`, with every square and sum `2^52` times the
/// unscaled one. `None` when the scaled domain overflowed or a value is NaN:
/// the unscaled graph then decides.
pub(super) struct ScaledLongDistance<'a> {
    pub(super) x: &'a [f64],
    pub(super) y: &'a [f64],
}

impl WithSimd for ScaledLongDistance<'_> {
    type Output = Option<super::EnergyPair>;

    #[inline(always)]
    fn with<S: Simd>(self, s: S) -> Self::Output {
        if !S::FMA || S::LANES < 2 {
            return None;
        }
        let (xb, xt) = self.x.as_chunks::<32>();
        let (yb, yt) = self.y.as_chunks::<32>();
        let (dl, el) = scaled_distance_half::<S, 0>(s, xb, yb, xt, yt);
        let (dh, eh) = scaled_distance_half::<S, 16>(s, xb, yb, xt, yt);
        let pair = super::EnergyPair {
            squared_distance: join_halves(s, dl, dh) * UNSCALE,
            reference_energy: join_halves(s, el, eh) * UNSCALE,
        };
        (pair.squared_distance.is_finite() && pair.reference_energy.is_finite()).then_some(pair)
    }
}

/// The merge of two residue halves, each `16 / LANES` vectors.
#[inline(always)]
fn join_halves<S: Simd>(s: S, low: [S::F; 8], high: [S::F; 8]) -> f64 {
    let n = 16 / S::LANES;
    let mut all = [s.splat(0.0); 16];
    all[..n].copy_from_slice(&low[..n]);
    all[n..2 * n].copy_from_slice(&high[..n]);
    root32(s, &all)
}

/// Scaled squares of one distance and one reference vector.
#[inline(always)]
fn scaled_distance_terms<S: Simd>(s: S, x: &[f64], y: &[f64]) -> (S::F, S::F) {
    let (x, y) = (s.load_partial(x), s.load_partial(y));
    let mut unused = no_lanes(s);
    let d = square::<S, SCALED>(s, s.sub(x, y), &mut unused);
    (d, square::<S, SCALED>(s, y, &mut unused))
}

/// Residues `LO..LO + 16` of every block, scaled: vector `k` holds residues
/// `LO + k*LANES ..`. Only the leading `16 / LANES` entries are used.
#[inline(always)]
fn scaled_distance_half<S: Simd, const LO: usize>(
    s: S,
    xb: &[[f64; 32]],
    yb: &[[f64; 32]],
    xt: &[f64],
    yt: &[f64],
) -> ([S::F; 8], [S::F; 8]) {
    let n = 16 / S::LANES;
    let terms = scaled_distance_terms::<S>;
    let mut dist = [s.splat(0.0); 8];
    let mut ener = [s.splat(0.0); 8];
    let (first_x, first_y) = (&xb[0], &yb[0]);
    for k in 0..n {
        let at = LO + k * S::LANES;
        (dist[k], ener[k]) = terms(s, &first_x[at..at + S::LANES], &first_y[at..at + S::LANES]);
    }
    for (x, y) in xb[1..].iter().zip(&yb[1..]) {
        for k in 0..n {
            let at = LO + k * S::LANES;
            let (d, e) = terms(s, &x[at..at + S::LANES], &y[at..at + S::LANES]);
            dist[k] = s.add(dist[k], d);
            ener[k] = s.add(ener[k], e);
        }
    }
    for k in 0..n {
        let at = LO + k * S::LANES;
        if xt.len() > at {
            let end = xt.len().min(at + S::LANES);
            let (d, e) = terms(s, &xt[at..end], &yt[at..end]);
            // Absent lanes retain their old bits, not RN(old + zero).
            let present = s.mask_from_bits((1 << (end - at)) - 1);
            dist[k] = s.select(present, s.add(dist[k], d), dist[k]);
            ener[k] = s.select(present, s.add(ener[k], e), ener[k]);
        }
    }
    (dist, ener)
}

/// Four levels of the adjacent tree. NEON is a compile-time choice, so
/// finishing a half requires no runtime dispatch or vector ABI boundary.
#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
#[inline(always)]
pub(super) fn distance_root(residues: [f64; super::HALF]) -> f64 {
    let s = morphiq_numerics_arch::Neon::new();
    let pairs = core::array::from_fn(|i| s.load([residues[2 * i], residues[2 * i + 1]]));
    s.horizontal_adjacent(merge8(s, pairs))
}

/// The adjacent merge of 32 residues held in natural order in
/// `32 / LANES` vectors, as in the long complex rows.
#[inline(always)]
fn root32<S: Simd>(s: S, v: &[S::F; 16]) -> f64 {
    let root = match S::LANES {
        2 => merge4(
            s,
            merge4(s, v[0], v[1], v[2], v[3]),
            merge4(s, v[4], v[5], v[6], v[7]),
            merge4(s, v[8], v[9], v[10], v[11]),
            merge4(s, v[12], v[13], v[14], v[15]),
        ),
        4 => merge4(
            s,
            s.pairwise_add(v[0], v[1]),
            s.pairwise_add(v[2], v[3]),
            s.pairwise_add(v[4], v[5]),
            s.pairwise_add(v[6], v[7]),
        ),
        8 => merge4(s, v[0], v[1], v[2], v[3]),
        _ => unreachable!("scalar rows use their original borrowed kernel"),
    };
    s.horizontal_adjacent(root)
}

#[inline(always)]
fn distance_terms<S: Simd>(s: S, x: &[f64; 8], y: &[f64; 8], start: usize) -> (S::F, S::F) {
    let x = s.load_partial(&x[start..start + S::LANES]);
    let y = s.load_partial(&y[start..start + S::LANES]);
    let d = s.sub(x, y);
    (s.mul(d, d), s.mul(y, y))
}

#[inline(always)]
fn distance_adjacent<S: Simd>(s: S, a: (S::F, S::F), b: (S::F, S::F)) -> (S::F, S::F) {
    (s.pairwise_add(a.0, b.0), s.pairwise_add(a.1, b.1))
}

#[inline(always)]
fn distance_subtree8<S: Simd>(s: S, x: &[f64; 8], y: &[f64; 8]) -> (S::F, S::F) {
    distance_subtree8_from(s, x, y, distance_terms(s, x, y, 0))
}

#[inline(always)]
fn distance_subtree8_from<S: Simd>(
    s: S,
    x: &[f64; 8],
    y: &[f64; 8],
    a: (S::F, S::F),
) -> (S::F, S::F) {
    if S::LANES == 8 {
        a
    } else {
        let b = distance_terms(s, x, y, S::LANES);
        let ab = distance_adjacent(s, a, b);
        if S::LANES == 4 {
            ab
        } else {
            let c = distance_terms(s, x, y, 2 * S::LANES);
            let d = distance_terms(s, x, y, 3 * S::LANES);
            let abcd = distance_adjacent(s, ab, distance_adjacent(s, c, d));
            if S::LANES == 2 {
                abcd
            } else {
                let e = distance_terms(s, x, y, 4);
                let f = distance_terms(s, x, y, 5);
                let g = distance_terms(s, x, y, 6);
                let h = distance_terms(s, x, y, 7);
                let ef = distance_adjacent(s, e, f);
                let gh = distance_adjacent(s, g, h);
                distance_adjacent(s, abcd, distance_adjacent(s, ef, gh))
            }
        }
    }
}

/// Full blocks seed/update named vector registers. There is no partial array
/// in the loop, nor any merge before the last residue update. The macro only
/// expresses the same register schedule at the three supported vector widths.
#[inline(always)]
fn long<S: Simd, const PAIRS: bool>(s: S, re: &[f64], im: &[f64], columns: usize) -> f64 {
    if TINY_ASSISTS && S::FMA && leading_tiny_rows::<S, PAIRS>(s, re, im) {
        return scaled_long::<S, PAIRS>(s, re, im, columns);
    }
    long_in::<S, PAIRS, false>(s, re, im, columns)
}

/// A long row that starts with a tiny component, kept out of the ordinary
/// path's code; vectorize re-enters the backend's features.
#[cold]
#[inline(never)]
fn scaled_long<S: Simd, const PAIRS: bool>(s: S, re: &[f64], im: &[f64], columns: usize) -> f64 {
    s.vectorize(ScaledLongRow::<PAIRS> {
        real: re,
        imaginary: im,
        columns,
    })
}

struct ScaledLongRow<'a, const PAIRS: bool> {
    real: &'a [f64],
    imaginary: &'a [f64],
    columns: usize,
}

impl<const PAIRS: bool> WithSimd for ScaledLongRow<'_, PAIRS> {
    type Output = f64;

    #[inline(always)]
    fn with<S: Simd>(self, s: S) -> f64 {
        let (re, im, columns) = (self.real, self.imaginary, self.columns);
        let value = long_in::<S, PAIRS, true>(s, re, im, columns);
        if value.is_finite() {
            value
        } else {
            // An overflow of the scaled domain: the unscaled graph decides.
            long_in::<S, PAIRS, false>(s, re, im, columns)
        }
    }
}

#[inline(always)]
fn long_in<S: Simd, const PAIRS: bool, const START_SCALED: bool>(
    s: S,
    re: &[f64],
    im: &[f64],
    columns: usize,
) -> f64 {
    let width = if PAIRS { 64 } else { 32 };
    let mut re_blocks = re.chunks_exact(width);
    let (im_blocks, tail_im) = im.as_chunks::<32>();
    let mut im_blocks = im_blocks.iter();
    let first_re = re_blocks.next().expect("long row has a full block");
    let first_im = if PAIRS {
        &[][..]
    } else {
        im_blocks.next().expect("equal component lengths")
    };
    let tail_re = re_blocks.remainder();
    let tail_columns = columns % 32;

    macro_rules! registers {
        ($root:expr; $($p:ident: $index:literal),+) => {{
            // The last squared vector of each block supplies the continuation
            // hint. Switching units is exact for every partial, independently
            // of whether other vectors contain tiny values.
            let mut scaled = START_SCALED;
            let mut tiny = no_lanes(s);
            $(let mut $p = if scaled {
                full_terms_in::<S, PAIRS, SCALED>(s, first_re, first_im, $index * S::LANES, &mut tiny)
            } else {
                full_terms_in::<S, PAIRS, PLAIN_SWAPPED>(s, first_re, first_im, $index * S::LANES, &mut tiny)
            };)+
            if scaled {
                for re in &mut re_blocks {
                    let im = if PAIRS { &[][..] } else {
                        im_blocks.next().expect("equal component lengths")
                    };
                    let mut tiny = no_lanes(s);
                    $($p = s.add($p, full_terms_in::<S, PAIRS, SCALED>(
                        s, re, im, $index * S::LANES, &mut tiny,
                    ));)+
                    if s.mask_bits(tiny) == 0 {
                        // Exact: every scaled value is a multiple of 2^-1022.
                        scaled = false;
                        $($p = s.mul($p, s.splat(UNSCALE));)+
                        // Both units use the same residue placement.
                        break;
                    }
                }
            }
            if !scaled {
                for re in &mut re_blocks {
                    let im = if PAIRS { &[][..] } else {
                        im_blocks.next().expect("equal component lengths")
                    };
                    $($p = s.add($p, full_terms_in::<S, PAIRS, PLAIN_SWAPPED>(
                        s, re, im, $index * S::LANES, &mut tiny,
                    ));)+
                }
            }
            $(
                if tail_columns > $index * S::LANES {
                    let count = (tail_columns - $index * S::LANES).min(S::LANES);
                    let term = if scaled {
                        partial_terms_in::<S, PAIRS, SCALED>(
                            s, tail_re, tail_im, $index * S::LANES, tail_columns,
                        )
                    } else {
                        partial_terms_in::<S, PAIRS, PLAIN_SWAPPED>(
                            s, tail_re, tail_im, $index * S::LANES, tail_columns,
                        )
                    };
                    // Absent lanes retain their old bits, not RN(old + zero).
                    let present = if swapped_pairs::<S, PAIRS, PLAIN_SWAPPED>() {
                        [0b0001, 0b0101, 0b0111, 0b1111][count - 1]
                    } else {
                        (1 << count) - 1
                    };
                    $p = s.select(s.mask_from_bits(present), s.add($p, term), $p);
                }
            )+
            let root = $root;
            if scaled { root * UNSCALE } else { root }
        }};
    }
    match S::LANES {
        2 => registers!(
            s.horizontal_adjacent(merge4(s, merge4(s, a, b, c, d), merge4(s, e, f, g, h),
                merge4(s, i, j, k, l), merge4(s, m, n, o, p)));
            a:0, b:1, c:2, d:3, e:4, f:5, g:6, h:7,
            i:8, j:9, k:10, l:11, m:12, n:13, o:14, p:15
        ),
        4 => registers!(
            halves_root4(s, [first_halves_merge::<S, PAIRS>(s, a, e),
                first_halves_merge::<S, PAIRS>(s, b, f), first_halves_merge::<S, PAIRS>(s, c, g),
                first_halves_merge::<S, PAIRS>(s, d, h)]);
            a:0, b:1, c:2, d:3, e:4, f:5, g:6, h:7
        ),
        8 => registers!(s.horizontal_adjacent(merge4(s, a, b, c, d)); a:0, b:1, c:2, d:3),
        _ => unreachable!("scalar rows use their original borrowed kernel"),
    }
}

/// One distance/energy packet in the width-four half placement.
#[inline(always)]
fn halves_distance_terms<S: Simd>(s: S, x: &[f64], y: &[f64], k: usize) -> (S::F, S::F) {
    let x = s.load_halves(&x[2 * k..2 * k + 2], &x[2 * k + 16..2 * k + 18]);
    let y = s.load_halves(&y[2 * k..2 * k + 2], &y[2 * k + 16..2 * k + 18]);
    let d = s.sub(x, y);
    (s.mul(d, d), s.mul(y, y))
}

/// Two projections in the width-four half placement.
/// Merge adjacent packets immediately: eight live subtrees fit alongside
/// term-formation temporaries in AVX2's sixteen vector registers.
#[inline(always)]
fn halves_distance<S: Simd>(s: S, x: &[f64], y: &[f64]) -> super::EnergyPair {
    let mut distance = [s.splat(0.0); 4];
    let mut energy = [s.splat(0.0); 4];
    for k in 0..4 {
        let (mut d0, mut e0) = halves_distance_terms(s, x, y, 2 * k);
        if k == 0
            && let (Some(&x), Some(&y)) = (x.get(32), y.get(32))
        {
            let d = x - y;
            d0 = add_first_lane(s, d0, d * d);
            e0 = add_first_lane(s, e0, y * y);
        }
        let (d1, e1) = halves_distance_terms(s, x, y, 2 * k + 1);
        distance[k] = s.pairwise_add_halves(d0, d1);
        energy[k] = s.pairwise_add_halves(e0, e1);
    }
    super::EnergyPair {
        squared_distance: halves_root4(s, distance),
        reference_energy: halves_root4(s, energy),
    }
}

#[inline(always)]
fn halves_root4<S: Simd>(s: S, v: [S::F; 4]) -> f64 {
    s.horizontal_adjacent(s.pairwise_add_halves(
        s.pairwise_add_halves(v[0], v[1]),
        s.pairwise_add_halves(v[2], v[3]),
    ))
}

// A scaled root can overflow even if the ordinary root is finite.
// Keep replay separate so its loads do not stay live across the fold.
#[inline(never)]
#[cold]
fn replay_block<S: Simd, const PAIRS: bool>(s: S, x: &[f64], y: &[f64]) -> f64 {
    long_in::<S, PAIRS, false>(s, x, y, 32)
}

/// At width two, one native pair fills one register. Only the final
/// eight-column subtree needs a presence test for each pair.
#[inline(always)]
fn pair_subtree8<S: Simd>(s: S, pairs: &[[f64; 2]]) -> S::F {
    let squared: [_; 8] = core::array::from_fn(|i| {
        if let Some(pair) = pairs.get(i) {
            let v = s.load_partial(pair);
            s.mul(v, v)
        } else {
            s.splat(0.0)
        }
    });
    merge8(s, squared)
}

#[inline(always)]
fn short_pairs2<S: Simd>(s: S, values: &[f64]) -> f64 {
    let (pairs, _) = values.as_chunks::<2>();
    let (blocks, tail) = pairs.as_chunks::<8>();
    let zero = s.splat(0.0);
    let last = pair_subtree8(s, tail);
    let root = match blocks {
        [a] => merge4(s, pair_subtree8(s, a), last, zero, zero),
        [a, b] => merge4(s, pair_subtree8(s, a), pair_subtree8(s, b), last, zero),
        [a, b, c] => merge4(
            s,
            pair_subtree8(s, a),
            pair_subtree8(s, b),
            pair_subtree8(s, c),
            last,
        ),
        _ => unreachable!("one to three complete eight-pair groups"),
    };
    s.horizontal_adjacent(root)
}

struct ShortRow<'a, const PAIRS: bool, const FIXED: usize> {
    real: &'a [f64],
    imaginary: &'a [f64],
    columns: usize,
}

impl<const PAIRS: bool, const FIXED: usize> WithSimd for ShortRow<'_, PAIRS, FIXED> {
    type Output = f64;

    #[inline(always)]
    fn with<S: Simd>(self, s: S) -> f64 {
        if FIXED == 0 {
            // With no complete subtree there are no full loads to hoist.
            if PAIRS && S::LANES == 2 && self.columns >= 8 {
                return short_pairs2(s, &self.real[..2 * self.columns]);
            }
            return short::<S, PAIRS, false, false>(s, self.real, self.imaginary, self.columns);
        }
        // Establish the fixed span within the feature-enabled operation.
        let real = &self.real[..if PAIRS { 2 * FIXED } else { FIXED }];
        let imaginary = if PAIRS {
            &[][..]
        } else {
            &self.imaginary[..FIXED]
        };
        if TINY_ASSISTS
            && S::FMA
            && S::LANES == 4
            && FIXED >= 32
            && leading_tiny_rows::<S, PAIRS>(s, real, imaginary)
        {
            if FIXED == 32
                && cfg!(all(
                    target_arch = "x86_64",
                    target_feature = "avx2",
                    target_feature = "fma"
                ))
            {
                let root = long_in::<S, PAIRS, true>(s, real, imaginary, FIXED);
                if root.is_finite() {
                    return root;
                }
                return replay_block::<S, PAIRS>(s, real, imaginary);
            }
            return scaled_long::<S, PAIRS>(s, real, imaginary, FIXED);
        }
        match FIXED {
            8 => {
                let first = full_terms::<S, PAIRS>(s, real, imaginary, 0);
                let a = subtree8::<S, PAIRS, true>(s, real, imaginary, 0, 8, first);
                let zero = s.splat(0.0);
                s.horizontal_adjacent(merge4(s, a, zero, zero, zero))
            }
            32 | 33 if S::LANES == 4 => long_in::<S, PAIRS, false>(s, real, imaginary, FIXED),
            33 => short::<S, PAIRS, true, true>(s, real, imaginary, FIXED),
            _ => short::<S, PAIRS, true, false>(s, real, imaginary, FIXED),
        }
    }
}

struct LongRow<'a, const PAIRS: bool> {
    real: &'a [f64],
    imaginary: &'a [f64],
    columns: usize,
}

impl<const PAIRS: bool> WithSimd for LongRow<'_, PAIRS> {
    type Output = f64;

    #[inline(always)]
    fn with<S: Simd>(self, s: S) -> f64 {
        long::<S, PAIRS>(s, self.real, self.imaginary, self.columns)
    }
}

// These callable boundaries separate layout/shape handling and long-row tail
// setup from the selected arithmetic. They pass only slices/scalars and a
// capability token, never vector registers across a baseline-feature ABI.
// Each invokes vectorize *inside* the boundary, so the inline arithmetic stays
// within the backend's target-feature envelope on dynamically selected x86.
//
// With runtime detection (x86-64 with `std`) an outlined boundary is compiled
// for the baseline ISA, so every row would leave the caller's envelope and
// re-enter it through a spilled-argument thunk: about 1 ns per short row on
// Cascade Lake. There the boundaries inline into the caller's `with`, which
// already runs inside the selected backend. Builds whose backend is fixed at
// compile time keep the outlined boundaries and their codegen.
#[cfg_attr(all(target_arch = "x86_64", feature = "std"), inline(always))]
#[cfg_attr(not(all(target_arch = "x86_64", feature = "std")), inline(never))]
fn short_entry<S: Simd, const PAIRS: bool, const FIXED: usize>(
    s: S,
    real: &[f64],
    imaginary: &[f64],
    columns: usize,
) -> f64 {
    s.vectorize(ShortRow::<PAIRS, FIXED> {
        real,
        imaginary,
        columns,
    })
}

#[cfg_attr(all(target_arch = "x86_64", feature = "std"), inline(always))]
#[cfg_attr(not(all(target_arch = "x86_64", feature = "std")), inline(never))]
fn long_entry<S: Simd, const PAIRS: bool>(
    s: S,
    real: &[f64],
    imaginary: &[f64],
    columns: usize,
) -> f64 {
    s.vectorize(LongRow::<PAIRS> {
        real,
        imaginary,
        columns,
    })
}

/// Component stride classes, fixed per row before the loop: stride one,
/// stride two, or any other stride (including zero).
pub(super) const UNIT: u8 = 1;
pub(super) const TWO: u8 = 2;
pub(super) const ANY: u8 = 0;

/// `count <= LANES` components of a view with this column stride, from
/// logical `column`, padded with `+0`.
#[inline(always)]
fn stride_vector<S: Simd, const KIND: u8>(
    s: S,
    v: &[f64],
    stride: usize,
    column: usize,
    count: usize,
) -> S::F {
    let v = &v[column * stride..];
    if count == S::LANES {
        match KIND {
            UNIT => return s.load_partial(&v[..S::LANES]),
            // Two contiguous vectors, when the view's span holds the second.
            TWO if v.len() >= 2 * S::LANES => {
                let a = s.load_partial(&v[..S::LANES]);
                return s.even_lanes(a, s.load_partial(&v[S::LANES..2 * S::LANES]));
            }
            _ => return s.load_strided(v, stride),
        }
    }
    let mut a = S::Array::default();
    for (i, lane) in a.as_mut().iter_mut().enumerate().take(count) {
        *lane = v[i * stride];
    }
    s.load(a)
}

// A plain function, not a captured closure: a closure can be outlined into
// baseline-feature code, as at `subtree_term`.
#[inline(always)]
fn strided_term<S: Simd, const RK: u8, const IK: u8>(
    s: S,
    (re, rs): (&[f64], usize),
    (im, is): (&[f64], usize),
    column: usize,
    count: usize,
) -> S::F {
    let a = stride_vector::<S, RK>(s, re, rs, column, count);
    let b = stride_vector::<S, IK>(s, im, is, column, count);
    s.add(s.mul(a, a), s.mul(b, b))
}

/// Rows of independently strided components (not both of stride one): the
/// 32 residues in natural placement, `32 / LANES` vectors, then the adjacent
/// merge. Absent residues of a row shorter than 32 columns are `+0`, as in
/// `complex_core`.
// Optimized builds inline the lane operations into the feature envelope.
// Without optimization, inlining all eight stride variants into the caller
// also combines their temporary stack slots and exceeds ordinary thread stacks.
#[cfg_attr(not(debug_assertions), inline(always))]
#[cfg_attr(debug_assertions, inline(never))]
pub(super) fn strided<S: Simd, const RK: u8, const IK: u8>(
    s: S,
    (re, rs): (&[f64], usize),
    (im, is): (&[f64], usize),
    columns: usize,
) -> f64 {
    let n = 32 / S::LANES;
    let (blocks, tail) = (columns / 32, columns % 32);
    let mut p = [s.splat(0.0); 16];
    // Each vector index is spelled out so the residues stay in registers.
    macro_rules! each {
        ($k:ident => $body:block) => {
            each!(@ $k $body; 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15)
        };
        (@ $k:ident $body:block; $($i:literal)+) => {
            $(if $i < n {
                let $k: usize = $i;
                $body
            })+
        };
    }
    if blocks == 0 {
        each!(k => {
            let column = k * S::LANES;
            if column < tail {
                let count = (tail - column).min(S::LANES);
                p[k] = strided_term::<S, RK, IK>(s, (re, rs), (im, is), column, count);
            }
        });
    } else {
        each!(k => {
            p[k] = strided_term::<S, RK, IK>(s, (re, rs), (im, is), k * S::LANES, S::LANES);
        });
        for block in 1..blocks {
            each!(k => {
                let column = 32 * block + k * S::LANES;
                p[k] = s.add(p[k], strided_term::<S, RK, IK>(s, (re, rs), (im, is), column, S::LANES));
            });
        }
        each!(k => {
            let column = k * S::LANES;
            if column < tail {
                let count = (tail - column).min(S::LANES);
                let term = strided_term::<S, RK, IK>(s, (re, rs), (im, is), 32 * blocks + column, count);
                // Absent lanes retain their old bits, not RN(old + zero).
                p[k] = s.select(s.mask_from_bits((1 << count) - 1), s.add(p[k], term), p[k]);
            }
        });
    }
    root32(s, &p)
}

#[inline(always)]
pub(super) fn complex<S: Simd, const PAIRS: bool>(
    s: S,
    re: &[f64],
    im: &[f64],
    columns: usize,
) -> f64 {
    if columns == 32 {
        // Full occupancy of one graph block, not a tuned size threshold.
        short_entry::<S, PAIRS, 32>(s, re, im, columns)
    } else if columns == 8 {
        short_entry::<S, PAIRS, 8>(s, re, im, columns)
    } else if columns < 32 {
        short_entry::<S, PAIRS, 0>(s, re, im, columns)
    } else if columns == 33 {
        short_entry::<S, PAIRS, 33>(s, re, im, columns)
    } else {
        long_entry::<S, PAIRS>(s, re, im, columns)
    }
}
