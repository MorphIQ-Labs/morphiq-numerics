//! Vectorize term formation, never the ordered accumulation.
//!
//! Fixed-size packets are only a loading/evaluation device: accumulators visit
//! every logical term in order, including tails, independently of ISA width.

use morphiq_numerics_arch::{Simd, WithSimd, dispatch};

use super::CANONICAL_NAN;

pub(super) fn complex_energy(pairs: impl Iterator<Item = [f64; 2]>) -> f64 {
    dispatch(Complex { pairs })
}

struct Complex<I> {
    pairs: I,
}

impl<I: Iterator<Item = [f64; 2]>> WithSimd for Complex<I> {
    type Output = f64;

    #[inline(always)]
    fn with<K: Simd>(mut self, k: K) -> f64 {
        let mut total = None;
        let mut first_nan = None;
        loop {
            let mut re = K::Array::default();
            let mut im = K::Array::default();
            for count in 0..K::LANES {
                let Some(pair) = self.pairs.next() else {
                    if count != 0 {
                        accumulate(k, re, im, count, &mut total, &mut first_nan);
                    }
                    // A partial packet is terminal, even for a non-fused iterator.
                    return finish(total, first_nan);
                };
                re.as_mut()[count] = pair[0];
                im.as_mut()[count] = pair[1];
            }
            // Keep full-packet sizes constant; only the terminal path is partial.
            accumulate(k, re, im, K::LANES, &mut total, &mut first_nan);
        }
    }
}

#[inline(always)]
fn accumulate<K: Simd>(
    k: K,
    re: K::Array,
    im: K::Array,
    count: usize,
    total: &mut Option<f64>,
    first_nan: &mut Option<u64>,
) {
    let (rv, iv) = (k.load(re), k.load(im));
    let terms = k.add(k.mul(rv, rv), k.mul(iv, iv));
    // All non-NaN terms are nonnegative, including +infinity. Padding
    // is zero and cannot create an exceptional lane.
    if first_nan.is_none() && k.mask_bits(k.not_m(k.le(terms, k.splat(f64::INFINITY)))) != 0 {
        for (&re, &im) in re.as_ref()[..count].iter().zip(&im.as_ref()[..count]) {
            if re.is_nan() {
                *first_nan = Some(re.to_bits());
                break;
            }
            if im.is_nan() {
                *first_nan = Some(im.to_bits());
                break;
            }
        }
    }
    let terms = k.store(terms);
    for &term in &terms.as_ref()[..count] {
        *total = Some(match *total {
            None => term,
            Some(total) => total + term,
        });
    }
}

#[inline]
fn finish(total: Option<f64>, first_nan: Option<u64>) -> f64 {
    let total = total.unwrap_or(0.0);
    if total.is_nan() {
        f64::from_bits(first_nan.unwrap_or(CANONICAL_NAN))
    } else {
        total
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::random::SplitMix64;
    use crate::reduce::energy::complex_energy_scalar;
    use std::vec::Vec;

    fn check<K: Simd>(k: K) {
        let mut random = SplitMix64::new(0x0378_1a4e_0000_0001);
        let specials = [
            0.0,
            -0.0,
            f64::from_bits(1),
            f64::from_bits(0x7ff0_0000_0000_0042),
            f64::from_bits(0xfff8_0000_0000_1234),
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::MAX,
        ];
        for n in 0..=129 {
            for special_at in 0..=n {
                let mut x: Vec<_> = (0..n).map(|_| f64::from_bits(random.next_u64())).collect();
                let y: Vec<_> = (0..n).map(|_| f64::from_bits(random.next_u64())).collect();
                if special_at < n {
                    x[special_at] = specials[special_at % specials.len()];
                }
                let pairs = || x.iter().zip(&y).map(|(&x, &y)| [x, y]);
                assert_eq!(
                    k.vectorize(Complex { pairs: pairs() }).to_bits(),
                    complex_energy_scalar(pairs()).to_bits(),
                    "complex: {}, n={n}, special={special_at}",
                    K::NAME,
                );
            }
        }
    }

    #[test]
    fn every_available_backend_preserves_order_and_nan_bits() {
        check(morphiq_numerics_arch::Scalar::new());
        #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
        check(morphiq_numerics_arch::Neon::new());
        #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
        {
            check(morphiq_numerics_arch::Sse2::new());
            if let Some(k) = morphiq_numerics_arch::Avx2::try_new() {
                check(k);
            }
            if let Some(k) = morphiq_numerics_arch::Avx512::try_new() {
                check(k);
            }
        }
    }
}
