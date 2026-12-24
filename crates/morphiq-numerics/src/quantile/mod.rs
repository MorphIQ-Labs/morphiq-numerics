//! Local inversion of the normal tail. See docs/norm_inv.md.

#[cfg(feature = "simd")]
mod lanes;
mod tables;

use crate::double_word::kernel::DoubleWord;
use morphiq_numerics_arch::{Scalar, Simd};
use tables::CELLS;

struct Cell {
    mid: f64,
    scale: f64,
    hi: [f64; 20],
    lo: [f64; 4],
}

#[derive(Clone, Copy)]
struct Reduced {
    cell: &'static Cell,
    t: DoubleWord,
}

#[inline]
fn special(p: f64) -> Option<f64> {
    if p > 0.0 && p < 1.0 && p != 0.5 {
        return None;
    }
    Some(if p.is_nan() {
        p
    } else if p == 0.0 {
        f64::NEG_INFINITY
    } else if p == 1.0 {
        f64::INFINITY
    } else if p == 0.5 {
        0.0
    } else {
        f64::NAN
    })
}

#[inline]
fn reduce<const FAST: bool>(p: f64) -> Reduced {
    let q = if p < 0.5 { p } else { 1.0 - p };
    if q >= 0.125 {
        // Exact difference (Sterbenz) and power-of-two scale. The last
        // two intervals share a polynomial anchored at the exact median.
        let i = ((q * 64.0) as usize - 8).min(22);
        let cell = &CELLS[i];
        let t = (cell.mid - q) * cell.scale;
        return Reduced {
            cell,
            t: DoubleWord::from_f64(t),
        };
    }
    let y = if FAST {
        DoubleWord::from_f64(-crate::fast::elementary::ln(q))
    } else {
        crate::ln::Reduced::of(q).fast_value().neg()
    };
    // 2 < -ln(q) < 745, including the least subnormal. The exponent
    // and top four fraction bits select one of 136 log cells.
    let i = ((y.hi().to_bits() - 2.0_f64.to_bits()) >> 48) as usize;
    let cell = &CELLS[23 + i];
    let t = DoubleWord::sum((y.hi() - cell.mid) * cell.scale, y.lo() * cell.scale);
    Reduced { cell, t }
}

// Both tiers have a 16-coefficient binary64 block. Keep the two most
// significant stages in Horner order; reduce the other terms in parallel.
// This also specifies every rounding for the lane implementation.
#[inline(always)]
fn block<K: Simd>(k: K, t: K::F, c: impl Fn(usize) -> K::F) -> K::F {
    let t2 = k.mul(t, t);
    let t4 = k.mul(t2, t2);
    let pair = |i| k.add(c(i), k.mul(t, c(i + 1)));
    let four = |i| k.add(pair(i), k.mul(t2, pair(i + 2)));
    let upper = k.add(four(8), k.mul(t4, four(12)));
    let middle = k.add(four(4), k.mul(t4, upper));
    let rest = k.add(pair(2), k.mul(t2, middle));
    k.add(c(0), k.mul(t, k.add(c(1), k.mul(t, rest))))
}

#[inline]
pub(crate) fn evaluate<const FAST: bool>(p: f64) -> f64 {
    if let Some(value) = special(p) {
        return value;
    }
    let Reduced { cell, t } = reduce::<FAST>(p);
    let stop = if FAST { 0 } else { 4 };
    let mut v = block(Scalar::new(), t.hi(), |i| cell.hi[i + stop]);
    if !FAST {
        let mut acc = DoubleWord::from_f64(v);
        for i in (0..4).rev() {
            let coefficient = DoubleWord::fast_sum(cell.hi[i], cell.lo[i]);
            acc = acc.mul(t).add(coefficient);
        }
        v = acc.hi();
    }
    if p < 0.5 { -v } else { v }
}

pub(crate) fn slice<const FAST: bool>(p: &[f64], out: &mut [f64]) {
    assert_eq!(
        p.len(),
        out.len(),
        "norm_inv_slice: slices of different lengths"
    );
    #[cfg(feature = "simd")]
    crate::lanes::map::<lanes::Quantile<FAST>>(p, out);
    #[cfg(not(feature = "simd"))]
    for (&x, y) in p.iter().zip(out) {
        *y = evaluate::<FAST>(x);
    }
}
