//! Each lane can use a different cell. Keep the polynomial in lanes even
//! when a packet spans both tails, the center and exceptional probabilities.

use super::{Reduced, evaluate, reduce, special};
use crate::lanes::{Kernel, add_dw, mul_dw};
use morphiq_numerics_arch::Simd;

pub(super) struct Quantile<const FAST: bool>;

impl<const FAST: bool> Kernel for Quantile<FAST> {
    fn scalar(p: f64) -> f64 {
        evaluate::<FAST>(p)
    }

    #[inline(always)]
    fn lanes<K: Simd>(k: K, input: K::Array) -> K::Array {
        // Eight is the widest backend. A median placeholder keeps inactive
        // lanes in range without performing arithmetic on NaN payloads.
        let mut reduced = [reduce::<FAST>(0.5); 8];
        for (r, &p) in reduced.iter_mut().zip(input.as_ref()) {
            if special(p).is_none() {
                *r = reduce::<FAST>(p);
            }
        }
        let load = |field: fn(&Reduced) -> f64| {
            let mut a = K::Array::default();
            for (v, r) in a.as_mut().iter_mut().zip(&reduced) {
                *v = field(r);
            }
            k.load(a)
        };
        let coefficient = |i: usize, low: bool| {
            let mut a = K::Array::default();
            for (v, r) in a.as_mut().iter_mut().zip(&reduced) {
                *v = if low { r.cell.lo[i] } else { r.cell.hi[i] };
            }
            k.load(a)
        };
        let t = load(|r| r.t.hi());
        let stop = if FAST { 0 } else { 4 };
        let mut v = super::block(k, t, |i| coefficient(i + stop, false));
        if !FAST {
            let arg = (t, load(|r| r.t.lo()));
            let mut acc = (v, k.splat(0.0));
            for i in (0..4).rev() {
                let c = (coefficient(i, false), coefficient(i, true));
                acc = add_dw(k, mul_dw(k, acc, arg), c);
            }
            v = acc.0;
        }
        let mut out = k.store(v);
        for (y, &p) in out.as_mut().iter_mut().zip(input.as_ref()) {
            if let Some(value) = special(p) {
                *y = value;
            } else if p < 0.5 {
                *y = -*y;
            }
        }
        out
    }
}
