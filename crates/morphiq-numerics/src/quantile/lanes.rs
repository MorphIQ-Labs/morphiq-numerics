//! Each lane can use a different cell. Keep the polynomial in lanes even
//! when a packet spans both tails, the center and exceptional probabilities.

use super::{Reduced, evaluate, reduce, reflect, special};
use crate::lanes::{Kernel, two_prod, two_sum};
use morphiq_numerics_arch::Simd;

pub(crate) struct Quantile<const FAST: bool>;

#[inline(always)]
fn gather<K: Simd>(k: K, reduced: &[Reduced; 8], field: impl Fn(&Reduced) -> f64) -> K::F {
    let mut a = K::Array::default();
    for (v, r) in a.as_mut().iter_mut().zip(reduced) {
        *v = field(r);
    }
    k.load(a)
}

impl<const FAST: bool> Kernel for Quantile<FAST> {
    fn scalar(p: f64) -> f64 {
        evaluate::<FAST>(p)
    }

    #[inline(always)]
    fn lanes<K: Simd>(k: K, input: K::Array) -> K::Array {
        // Eight is the widest backend. A median placeholder keeps inactive
        // lanes in range without performing arithmetic on NaN payloads.
        let mut reduced = [Reduced {
            cell: &super::CELLS[22],
            t: 0.0,
            low: 0.0,
        }; 8];
        let mut exceptional = false;
        for (r, &p) in reduced.iter_mut().zip(input.as_ref()) {
            if let Some(value) = reduce::<FAST>(p) {
                *r = value;
            } else {
                exceptional = true;
            }
        }
        let hi = |i: usize| gather(k, &reduced, |r| r.cell.hi[i]);
        let t = gather(k, &reduced, |r| r.t);
        let rest = super::remainder(k, t, hi);
        let v = if FAST {
            k.add(k.add(hi(0), k.mul(t, hi(1))), rest)
        } else {
            let (p, pe) = two_prod(k, t, hi(1));
            let (s, se) = two_sum(k, hi(0), p);
            let low = gather(k, &reduced, |r| r.low);
            let c0 = gather(k, &reduced, |r| r.cell.lo[0]);
            let c1 = gather(k, &reduced, |r| r.cell.lo[1]);
            let lo = k.add(c0, k.add(k.mul(t, c1), k.mul(low, hi(1))));
            let correction = k.add(lo, k.add(pe, se));
            k.add(s, k.add(correction, rest))
        };
        let mut out = k.store(v);
        for (y, &p) in out.as_mut().iter_mut().zip(input.as_ref()) {
            *y = reflect(p, *y);
        }
        if exceptional {
            for (y, &p) in out.as_mut().iter_mut().zip(input.as_ref()) {
                if !(p > 0.0 && p < 1.0) {
                    *y = special(p);
                }
            }
        }
        out
    }
}
