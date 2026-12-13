//! Placement of the fixed 32-residue graph in the architecture's lanes.
//!
//! The representation is selected once by the checked row owner. `PAIRS`
//! denotes a real-owned 2*n slice, not adjacent independent component borrows.
//! Every operation below is a separate rounded multiply or add.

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
    let end = if LAST {
        real.rows()
    } else {
        row.checked_add(S::LANES).expect("full row packet")
    };
    // Carry the packet bound into the arithmetic's feature-enabled body.
    // These are packet checks, not revalidation of each logical element.
    assert!(row < end && end - row <= S::LANES);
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
    let end = if LAST {
        real.rows()
    } else {
        row.checked_add(S::LANES).expect("full row packet")
    };
    assert!(row < end && end - row <= S::LANES);
    assert!(end <= real.rows() && end <= imaginary.rows());
    let packet = ColumnPacket {
        real,
        imaginary,
        row,
        end,
    };
    let columns = real.column_count();
    assert!(columns == imaginary.column_count() && columns > super::PARTIALS);
    let a = packet.quarter(s, 0, columns);
    let b = packet.quarter(s, 8, columns);
    let c = packet.quarter(s, 16, columns);
    let d = packet.quarter(s, 24, columns);
    s.add(s.add(a, b), s.add(c, d))
}

#[derive(Clone, Copy)]
struct ColumnPacket<'a, 'b> {
    real: crate::reduce::ColumnMajorRows<'a>,
    imaginary: crate::reduce::ColumnMajorRows<'b>,
    row: usize,
    end: usize,
}

impl ColumnPacket<'_, '_> {
    #[inline(always)]
    fn term<S: Simd>(self, s: S, column: usize) -> S::F {
        let re = s.load_partial(&self.real.column(column)[self.row..self.end]);
        let im = s.load_partial(&self.imaginary.column(column)[self.row..self.end]);
        s.add(s.mul(re, re), s.mul(im, im))
    }

    /// The eight-leaf subtree root of residues `lo..lo + 8`. Plain loops, not
    /// array-builder closures: a closure can be outlined into baseline code.
    #[inline(always)]
    fn quarter<S: Simd>(self, s: S, lo: usize, columns: usize) -> S::F {
        const P: usize = super::PARTIALS;
        let mut p = [s.splat(0.0); 8];
        for (i, partial) in p.iter_mut().enumerate() {
            *partial = self.term(s, lo + i);
        }
        for block in 1..columns / P {
            for (i, partial) in p.iter_mut().enumerate() {
                *partial = s.add(*partial, self.term(s, block * P + lo + i));
            }
        }
        // Absent tail residues retain their partials' bits, not RN(old + zero).
        let (start, tail) = (columns / P * P + lo, columns % P);
        for (i, partial) in p.iter_mut().enumerate() {
            if lo + i < tail {
                *partial = s.add(*partial, self.term(s, start + i));
            }
        }
        let left = s.add(s.add(p[0], p[1]), s.add(p[2], p[3]));
        s.add(left, s.add(s.add(p[4], p[5]), s.add(p[6], p[7])))
    }
}

#[inline(always)]
fn full_terms<S: Simd, const PAIRS: bool>(s: S, re: &[f64], im: &[f64], column: usize) -> S::F {
    if PAIRS {
        let start = 2 * column;
        let a = s.load_partial(&re[start..start + S::LANES]);
        let b = s.load_partial(&re[start + S::LANES..start + 2 * S::LANES]);
        s.pairwise_add(s.mul(a, a), s.mul(b, b))
    } else {
        let a = s.load_partial(&re[column..column + S::LANES]);
        let b = s.load_partial(&im[column..column + S::LANES]);
        s.add(s.mul(a, a), s.mul(b, b))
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
    if column >= columns {
        return s.splat(0.0);
    }
    let count = (columns - column).min(S::LANES);
    if count == S::LANES {
        return full_terms::<S, PAIRS>(s, re, im, column);
    }
    if PAIRS {
        let values = &re[2 * column..2 * (column + count)];
        let split = values.len().min(S::LANES);
        let a = s.load_partial(&values[..split]);
        let b = s.load_partial(&values[split..]);
        s.pairwise_add(s.mul(a, a), s.mul(b, b))
    } else {
        let a = s.load_partial(&re[column..column + count]);
        let b = s.load_partial(&im[column..column + count]);
        s.add(s.mul(a, a), s.mul(b, b))
    }
}

#[inline(always)]
fn merge4<S: Simd>(s: S, a: S::F, b: S::F, c: S::F, d: S::F) -> S::F {
    s.pairwise_add(s.pairwise_add(a, b), s.pairwise_add(c, d))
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
                *root = distance_subtree8(s, x, y);
            }
            if !xt.is_empty() {
                let mut x_tail = [0.0; 8];
                let mut y_tail = [0.0; 8];
                x_tail[..xt.len()].copy_from_slice(xt);
                y_tail[..yt.len()].copy_from_slice(yt);
                roots[x.len()] = distance_subtree8(s, &x_tail, &y_tail);
            }
            let [a, b, c, d] = roots;
            (a, b, c, d)
        };
        super::EnergyPair {
            squared_distance: (a.0 + b.0) + (c.0 + d.0),
            reference_energy: (a.1 + b.1) + (c.1 + d.1),
        }
    }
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
fn distance_subtree8<S: Simd>(s: S, x: &[f64; 8], y: &[f64; 8]) -> (f64, f64) {
    distance_subtree8_from(s, x, y, distance_terms(s, x, y, 0))
}

#[inline(always)]
fn distance_subtree8_from<S: Simd>(
    s: S,
    x: &[f64; 8],
    y: &[f64; 8],
    a: (S::F, S::F),
) -> (f64, f64) {
    let root = if S::LANES == 8 {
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
    };
    (s.horizontal_adjacent(root.0), s.horizontal_adjacent(root.1))
}

/// Full blocks seed/update named vector registers. There is no partial array
/// in the loop, nor any merge before the last residue update. The macro only
/// expresses the same register schedule at the three supported vector widths.
#[inline(always)]
fn long<S: Simd, const PAIRS: bool>(s: S, re: &[f64], im: &[f64], columns: usize) -> f64 {
    let mut re_blocks = re.chunks_exact(if PAIRS { 64 } else { 32 });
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
            $(let mut $p = full_terms::<S, PAIRS>(s, first_re, first_im, $index * S::LANES);)+
            for re in re_blocks {
                let im = if PAIRS { &[][..] } else {
                    im_blocks.next().expect("equal component lengths")
                };
                $($p = s.add($p, full_terms::<S, PAIRS>(s, re, im, $index * S::LANES));)+
            }
            $(
                if tail_columns > $index * S::LANES {
                    let count = (tail_columns - $index * S::LANES).min(S::LANES);
                    let term = partial_terms::<S, PAIRS>(
                        s, tail_re, tail_im, $index * S::LANES, tail_columns,
                    );
                    // Absent lanes retain their old bits, not RN(old + zero).
                    $p = s.select(s.mask_from_bits((1 << count) - 1), s.add($p, term), $p);
                }
            )+
            s.horizontal_adjacent($root)
        }};
    }
    match S::LANES {
        2 => registers!(
            merge4(s, merge4(s, a, b, c, d), merge4(s, e, f, g, h),
                merge4(s, i, j, k, l), merge4(s, m, n, o, p));
            a:0, b:1, c:2, d:3, e:4, f:5, g:6, h:7,
            i:8, j:9, k:10, l:11, m:12, n:13, o:14, p:15
        ),
        4 => registers!(
            merge4(s, s.pairwise_add(a, b), s.pairwise_add(c, d),
                s.pairwise_add(e, f), s.pairwise_add(g, h));
            a:0, b:1, c:2, d:3, e:4, f:5, g:6, h:7
        ),
        8 => registers!(merge4(s, a, b, c, d); a:0, b:1, c:2, d:3),
        _ => unreachable!("scalar rows use their original borrowed kernel"),
    }
}

/// Width four: vector `k` holds residues `[2k, 2k+1, 2k+16, 2k+17]`, so every
/// tree level is a per-half pairwise add with the left operand first, and no
/// cross-half permutation. The same leaves and edges as the natural placement.
#[inline(always)]
fn halves_pair_square<S: Simd>(s: S, pairs: &[f64], m: usize) -> S::F {
    let v = s.load_halves(&pairs[2 * m..2 * m + 2], &pairs[2 * m + 32..2 * m + 34]);
    s.mul(v, v)
}

#[inline(always)]
fn halves_terms<S: Simd, const PAIRS: bool>(s: S, re: &[f64], im: &[f64], k: usize) -> S::F {
    if PAIRS {
        s.pairwise_add_halves(
            halves_pair_square(s, re, 2 * k),
            halves_pair_square(s, re, 2 * k + 1),
        )
    } else {
        let a = s.load_halves(&re[2 * k..2 * k + 2], &re[2 * k + 16..2 * k + 18]);
        let b = s.load_halves(&im[2 * k..2 * k + 2], &im[2 * k + 16..2 * k + 18]);
        s.add(s.mul(a, a), s.mul(b, b))
    }
}

/// Levels one to three on vectors in the halves placement give
/// `[root(0..8), root(8..16), root(16..24), root(24..32)]`; the horizontal
/// tree then joins them adjacently.
#[inline(always)]
fn halves_root<S: Simd>(s: S, t: [S::F; 8]) -> f64 {
    let u0 = s.pairwise_add_halves(t[0], t[1]);
    let u1 = s.pairwise_add_halves(t[2], t[3]);
    let u2 = s.pairwise_add_halves(t[4], t[5]);
    let u3 = s.pairwise_add_halves(t[6], t[7]);
    let w0 = s.pairwise_add_halves(u0, u1);
    let w1 = s.pairwise_add_halves(u2, u3);
    s.horizontal_adjacent(s.pairwise_add_halves(w0, w1))
}

/// One full 32-column block in the halves placement, from the block's start.
#[inline(always)]
fn halves_block<S: Simd, const PAIRS: bool>(s: S, re: &[f64], im: &[f64]) -> [S::F; 8] {
    [
        halves_terms::<S, PAIRS>(s, re, im, 0),
        halves_terms::<S, PAIRS>(s, re, im, 1),
        halves_terms::<S, PAIRS>(s, re, im, 2),
        halves_terms::<S, PAIRS>(s, re, im, 3),
        halves_terms::<S, PAIRS>(s, re, im, 4),
        halves_terms::<S, PAIRS>(s, re, im, 5),
        halves_terms::<S, PAIRS>(s, re, im, 6),
        halves_terms::<S, PAIRS>(s, re, im, 7),
    ]
}

/// Rows of exactly 32 or 33 columns at width four.
#[inline(always)]
fn halves_short<S: Simd, const PAIRS: bool, const TAIL: bool>(s: S, re: &[f64], im: &[f64]) -> f64 {
    let mut t = halves_block::<S, PAIRS>(s, re, im);
    if TAIL {
        let (re, im) = if PAIRS {
            (re[64], re[65])
        } else {
            (re[32], im[32])
        };
        // Residue zero is lane zero of vector zero in this placement too.
        t[0] = add_first_lane(s, t[0], re * re + im * im);
    }
    halves_root(s, t)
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
            return short::<S, PAIRS, false, false>(s, self.real, self.imaginary, self.columns);
        }
        // Establish the fixed span within the feature-enabled operation.
        let real = &self.real[..if PAIRS { 2 * FIXED } else { FIXED }];
        let imaginary = if PAIRS {
            &[][..]
        } else {
            &self.imaginary[..FIXED]
        };
        match FIXED {
            8 => {
                let first = full_terms::<S, PAIRS>(s, real, imaginary, 0);
                let a = subtree8::<S, PAIRS, true>(s, real, imaginary, 0, 8, first);
                let zero = s.splat(0.0);
                s.horizontal_adjacent(merge4(s, a, zero, zero, zero))
            }
            32 if S::LANES == 4 => halves_short::<S, PAIRS, false>(s, real, imaginary),
            33 if S::LANES == 4 => halves_short::<S, PAIRS, true>(s, real, imaginary),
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
