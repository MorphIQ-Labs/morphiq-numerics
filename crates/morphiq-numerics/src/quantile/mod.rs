//! Local inversion of the normal tail. See docs/norm_inv.md.

#[cfg(feature = "simd")]
pub(crate) mod lanes;
mod tables;

use crate::eft::{two_prod_d, two_sum_kernel};
use morphiq_numerics_arch::{Scalar, Simd};
use tables::CELLS;

#[repr(align(64))]
struct Cell {
    mid: f64,
    scale: f64,
    hi: [f64; 12],
    lo: [f64; 2],
}

// Resolve the two binades at compile time. Store only pointers so that
// overlapping bins and the median share the original coefficient words.
static CENTER: [&Cell; 33] = {
    let mut bins = [&CELLS[22]; 33];
    let mut bin = 0_usize;
    while bin < 30 {
        bins[bin] = &CELLS[(bin + bin.saturating_sub(16)) >> 1];
        bin += 1;
    }
    bins
};

#[derive(Clone, Copy)]
struct Reduced {
    cell: &'static Cell,
    t: f64,
    low: f64,
}

#[inline]
fn special(p: f64) -> f64 {
    if p.is_nan() {
        p
    } else if p == 0.0 {
        f64::NEG_INFINITY
    } else if p == 1.0 {
        f64::INFINITY
    } else {
        f64::NAN
    }
}

#[inline(always)]
fn reflect(p: f64, magnitude: f64) -> f64 {
    // Interior probabilities are positive. The high bit of this difference
    // is set exactly on the lower side of the median.
    let sign = p.to_bits().wrapping_sub(0.5_f64.to_bits()) & (1 << 63);
    f64::from_bits(magnitude.to_bits() ^ sign)
}

#[inline(always)]
fn reduce<const FAST: bool>(p: f64) -> Option<Reduced> {
    // A single word range covers both halves without admitting a NaN.
    let bits = p.to_bits();
    if bits.wrapping_sub(0.125_f64.to_bits()) <= 0.875_f64.to_bits() - 0.125_f64.to_bits() {
        let complement = 1.0 - p;
        let q = if p < complement { p } else { complement };
        // Exact difference (Sterbenz) and power-of-two scale. The last
        // two intervals share a polynomial anchored at the exact median.
        // Each sixteenth of a binade spans 1/128 below 1/4, then 1/64.
        // This is quantile_center_index in the raw-word model.
        let bin = (q.to_bits() >> 48) as usize - 0x3fc0;
        let cell = CENTER[bin];
        let t = (cell.mid - q) * cell.scale;
        return Some(Reduced { cell, t, low: 0.0 });
    }
    if bits.wrapping_sub(1) >= 1.0_f64.to_bits() - 1 {
        return None;
    }
    let q = if p < 0.5 { p } else { 1.0 - p };
    let (y, lo) = if FAST {
        (-crate::fast::elementary::ln(q), 0.0)
    } else {
        let log = crate::ln::Reduced::of(q).fast_value();
        (-log.hi(), -log.lo())
    };
    // 2 < -ln(q) < 745, including the least subnormal. The exponent
    // and top four fraction bits select one of 136 log cells.
    let i = ((y.to_bits() - 2.0_f64.to_bits()) >> 48) as usize;
    let cell = &CELLS[23 + i];
    Some(Reduced {
        cell,
        t: (y - cell.mid) * cell.scale,
        low: lo * cell.scale,
    })
}

#[inline(always)]
fn gather<K: Simd>(k: K, reduced: &[Reduced], field: impl Fn(&Reduced) -> f64) -> K::F {
    let mut a = K::Array::default();
    for (v, r) in a.as_mut().iter_mut().zip(reduced) {
        *v = field(r);
    }
    k.load(a)
}

/// Each lane's cell's coefficient `i`. A function, not a closure: only a
/// function's inlining into the vector wrapper can be forced.
#[inline(always)]
fn coefficient<K: Simd>(k: K, reduced: &[Reduced], i: usize) -> K::F {
    gather(k, reduced, |r| r.cell.hi[i])
}

// The terms of degree >= 2 are small on the entire normalized cell.
// Evaluate them independently of the linear part, in both tiers.
#[inline(always)]
fn remainder<K: Simd>(k: K, t: K::F, reduced: &[Reduced]) -> K::F {
    let t2 = k.mul(t, t);
    let t4 = k.mul(t2, t2);
    // Keep these in the target-feature wrapper. Closures can
    // outline the four-term blocks on runtime-selected AVX backends.
    let p2 = k.add(
        coefficient(k, reduced, 2),
        k.mul(t, coefficient(k, reduced, 3)),
    );
    let p4 = k.add(
        coefficient(k, reduced, 4),
        k.mul(t, coefficient(k, reduced, 5)),
    );
    let p6 = k.add(
        coefficient(k, reduced, 6),
        k.mul(t, coefficient(k, reduced, 7)),
    );
    let p8 = k.add(
        coefficient(k, reduced, 8),
        k.mul(t, coefficient(k, reduced, 9)),
    );
    let p10 = k.add(
        coefficient(k, reduced, 10),
        k.mul(t, coefficient(k, reduced, 11)),
    );
    let lower = k.add(p4, k.mul(t2, p6));
    let upper = k.add(p8, k.mul(t2, p10));
    k.add(k.mul(t2, p2), k.mul(t4, k.add(lower, k.mul(t4, upper))))
}

#[inline]
pub(crate) fn evaluate<const FAST: bool>(p: f64) -> f64 {
    let Some(reduced) = reduce::<FAST>(p) else {
        return special(p);
    };
    let Reduced { cell, t, low } = reduced;
    let rest = remainder(Scalar::new(), t, &[reduced]);
    let v = if FAST {
        (cell.hi[0] + t * cell.hi[1]) + rest
    } else {
        // Nonzero |t| is at least 2^-49 and c1 is in [2^-6, 1].
        // Thus TwoProd is exact even at the median's neighbours.
        let (p, pe) = two_prod_d(t, cell.hi[1]);
        let (s, se) = two_sum_kernel(cell.hi[0], p);
        let correction = (cell.lo[0] + (t * cell.lo[1] + low * cell.hi[1])) + (pe + se);
        s + (correction + rest)
    };
    reflect(p, v)
}

#[inline]
pub(crate) fn slice<const FAST: bool>(p: &[f64], out: &mut [f64]) {
    assert_eq!(
        p.len(),
        out.len(),
        "norm_inv_slice: slices of different lengths"
    );
    #[cfg(feature = "simd")]
    if p.len() >= 2 {
        return packets::<FAST>(p, out);
    }
    for (&x, y) in p.iter().zip(out) {
        *y = evaluate::<FAST>(x);
    }
}

// A single value cannot fill any SIMD packet. Keep the register saves
// and spill slots of the lane cascade off the singleton call path.
#[cfg(feature = "simd")]
#[inline(never)]
fn packets<const FAST: bool>(p: &[f64], out: &mut [f64]) {
    crate::lanes::map::<lanes::Quantile<FAST>>(p, out);
}
