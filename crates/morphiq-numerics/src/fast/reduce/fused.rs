//! Component accumulation for the opt-in vector entry.

use super::{PARTIALS, merge, pair_row_fallback};
use crate::q128::Q128;
use morphiq_numerics_arch::{Simd, WithSimd};

/// Complex squared energy with fused accumulation on full blocks.
///
/// For multiples of 32 from 64 through 1024 pairs, first inspect the
/// first four pairs. Any component with magnitude in `(0, 2^-511]` selects
/// [`super::complex_energy`] to allow exact scaled evaluation of tiny terms.
/// Otherwise update 32 real and 32
/// imaginary residues by fused square-add. Join corresponding components,
/// then merge adjacent sums in five levels. This can change the low bits
/// relative to [`super::complex_energy`]. A nonfinite root uses the ordered
/// result with original NaN precedence. Other lengths use [`super::complex_energy`].
///
/// For n = 32q in that range, the absolute error of a finite fused root
/// is at most `gamma_(q+6)*C + n*2^-1074*(1+gamma_(q+5))`, where C is
/// the exact energy and `gamma_k = k*u/(1-k*u)` for `u = 2^-53`. An
/// ordered fallback retains its own bound even if its output is finite.
#[must_use]
#[inline(always)]
pub fn complex_energy_fused(pairs: &[[f64; 2]]) -> f64 {
    // The original path can avoid subnormal assists through exact scaling.
    // The graph choice must inspect the same eight words on every backend.
    let tiny = |x: f64| x.abs().to_bits().wrapping_sub(1) < 0x2000_0000_0000_0000;
    if !(64..=1024).contains(&pairs.len())
        || !pairs.len().is_multiple_of(PARTIALS)
        || pairs[..4]
            .as_flattened()
            .iter()
            .fold(false, |found, &x| found | tiny(x))
    {
        return super::complex_energy(pairs);
    }
    morphiq_numerics_arch::dispatch(Fused(pairs))
}

struct Fused<'a>(&'a [[f64; 2]]);

impl WithSimd for Fused<'_> {
    type Output = f64;

    #[inline(always)]
    fn with<S: Simd>(self, s: S) -> f64 {
        let values = self.0.as_flattened();
        let root = if !S::FMA {
            software(self.0)
        } else {
            let blocks = values.as_chunks::<64>().0;
            match S::LANES {
                2 => {
                    (subtree::<S, 2, 0>(s, blocks) + subtree::<S, 2, 16>(s, blocks))
                        + (subtree::<S, 2, 32>(s, blocks) + subtree::<S, 2, 48>(s, blocks))
                }
                4 => subtree::<S, 4, 0>(s, blocks) + subtree::<S, 4, 32>(s, blocks),
                8 => subtree::<S, 8, 0>(s, blocks),
                _ => software(self.0),
            }
        };
        if root.is_finite() {
            root
        } else {
            pair_row_fallback(root, values)
        }
    }
}

// Each AVX2 half needs eight accumulators. Finish its subtree before the
// other half to leave registers for loads and intermediate values.
#[inline(always)]
fn subtree<S: Simd, const W: usize, const START: usize>(s: S, blocks: &[[f64; 64]]) -> f64 {
    let mut sums = [s.splat(0.0); 8];
    for block in blocks {
        for (k, sum) in sums.iter_mut().enumerate() {
            let offset = START + W * k;
            let x = s.load_partial(&block[offset..offset + W]);
            *sum = s.mul_add(x, x, *sum).expect("hardware FMA");
        }
    }
    let v = sums;
    let a = s.pairwise_add(v[0], v[1]);
    let b = s.pairwise_add(v[2], v[3]);
    let c = s.pairwise_add(v[4], v[5]);
    let d = s.pairwise_add(v[6], v[7]);
    s.horizontal_adjacent(s.pairwise_add(s.pairwise_add(a, b), s.pairwise_add(c, d)))
}

fn software(pairs: &[[f64; 2]]) -> f64 {
    let mut real = [0.0; PARTIALS];
    let mut imag = [0.0; PARTIALS];
    for (i, &[x, y]) in pairs.iter().enumerate() {
        let j = i % PARTIALS;
        real[j] = square_add(x, real[j]);
        imag[j] = square_add(y, imag[j]);
    }
    for (r, i) in real.iter_mut().zip(imag) {
        *r += i;
    }
    merge(real)
}

// RN(x*x + a), only for nonnegative a. A finite square has at most 106
// significant bits. The leading operand is exact on the common 127-bit
// grid, with a free low bit for sticky and room for one carry on addition.
// Round the smaller operand to odd so no binary64 halfway case is lost.
fn square_add(x: f64, a: f64) -> f64 {
    if !x.is_finite() || !a.is_finite() || x == 0.0 || a == 0.0 {
        return x * x + a;
    }
    let f = Q128::from_f64(x);
    let (_, mut m, mut e) = f.mul(f).parts();
    let (_, mut n, mut d) = Q128::from_f64(a).parts();
    if e < d {
        core::mem::swap(&mut m, &mut n);
        core::mem::swap(&mut e, &mut d);
    }
    let shift = (e - d).unsigned_abs() + 1;
    let aligned = if shift >= 128 {
        1
    } else {
        (n >> shift) | u128::from(n << (128 - shift) != 0)
    };
    Q128::new(false, (m >> 1) + aligned, e + 1).to_f64()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn opt_in_rounds_the_square_and_residue_together() {
        let mut pairs = [[0.0; 2]; 64];
        pairs[0][0] = 1.0;
        pairs[32][0] = 1.1;
        // Exact rationals for RN(1 + (4953959590107546 / 2^52)^2)
        // and RN(1 + RN((4953959590107546 / 2^52)^2)).
        assert_eq!(
            complex_energy_fused(&pairs).to_bits(),
            0x4001_ae14_7ae1_47af
        );
        assert_eq!(
            super::super::complex_energy(&pairs).to_bits(),
            0x4001_ae14_7ae1_47ae
        );
    }

    #[test]
    fn selection_uses_four_pairs_including_the_threshold_and_excluding_zero() {
        // The small component cannot change either rounded sum. The witness
        // distinguishes the two graphs even at the endpoints of the hint.
        let threshold = 0x2000_0000_0000_0000;
        for j in 0..=4 {
            for c in 0..2 {
                for bits in [0, 1, threshold, threshold + 1] {
                    let mut pairs = [[0.0; 2]; 64];
                    pairs[0][1 - c] = 1.0;
                    pairs[32][1 - c] = 1.1;
                    pairs[j][c] = -f64::from_bits(bits);
                    let expected = if j < 4 && (bits == 1 || bits == threshold) {
                        0x4001_ae14_7ae1_47ae
                    } else {
                        0x4001_ae14_7ae1_47af
                    };
                    assert_eq!(complex_energy_fused(&pairs).to_bits(), expected);
                }
            }
        }
    }

    #[test]
    fn least_positive_addend_tips_an_exact_square_midpoint() {
        // (3/2 + 2^-26)^2 = 9/4 + 3*2^-26 + 2^-52.
        let x = f64::from_bits(0x3ff8_0000_0400_0000);
        assert_eq!(square_add(x, 0.0).to_bits(), 0x4002_0000_0600_0000);
        assert_eq!(
            square_add(x, f64::from_bits(1)).to_bits(),
            0x4002_0000_0600_0001
        );
    }

    #[test]
    fn original_nan_payload_wins_even_after_overflow() {
        let mut pairs = [[0.0; 2]; 64];
        pairs[0][0] = f64::MAX;
        assert_eq!(complex_energy_fused(&pairs), f64::INFINITY);
        let first = 0xfff0_0000_0000_0042;
        pairs[32] = [f64::from_bits(first), f64::NAN];
        assert_eq!(complex_energy_fused(&pairs).to_bits(), first);
        pairs[31][1] = f64::from_bits(0x7ff8_0000_0000_1234);
        assert_eq!(
            complex_energy_fused(&pairs).to_bits(),
            pairs[31][1].to_bits()
        );
    }

    #[test]
    fn square_add_chooses_the_nearest_even_neighbor() {
        use crate::test_exact::Exact;
        use core::cmp::Ordering;
        // Compare twice the exact result to adjacent sums, including the
        // subnormal grid and the virtual successor of the largest finite value.
        let mut state = 448_u64;
        let mut next = || {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            state
        };
        for _ in 0..4096 {
            let x = f64::from_bits(next() % f64::INFINITY.to_bits());
            let a = f64::from_bits(next() % f64::INFINITY.to_bits());
            let exact = Exact::of_f64(x);
            let twice = exact
                .mul(&exact)
                .add(&Exact::of_f64(a))
                .mul(&Exact::pow2(1));
            let word = square_add(x, a).to_bits();
            assert!(word <= f64::INFINITY.to_bits());
            let value = |bits| {
                if bits == f64::INFINITY.to_bits() {
                    Exact::pow2(1024)
                } else {
                    Exact::of_f64(f64::from_bits(bits))
                }
            };
            for (neighbor, side) in [
                (word.checked_sub(1), Ordering::Greater),
                (
                    (word < f64::INFINITY.to_bits()).then_some(word + 1),
                    Ordering::Less,
                ),
            ] {
                if let Some(bits) = neighbor {
                    let cmp = twice.cmp(&value(word).add(&value(bits)));
                    assert!(cmp == side || (cmp == Ordering::Equal && word.is_multiple_of(2)));
                }
            }
        }
    }

    #[test]
    fn complete_blocks_match_the_software_graph() {
        let mut state = 448_u64;
        let mut next = || {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            f64::from_bits(0x3f00_0000_0000_0000 | (state >> 8))
        };
        let pairs: [_; 1056] = core::array::from_fn(|_| [next(), next()]);
        for n in (64..=1024).step_by(32) {
            assert_eq!(
                complex_energy_fused(&pairs[..n]).to_bits(),
                software(&pairs[..n]).to_bits()
            );
        }
        for n in [0, 1, 32, 63, 65, 95, 257, 1023, 1025, 1056] {
            assert_eq!(
                complex_energy_fused(&pairs[..n]).to_bits(),
                super::super::complex_energy(&pairs[..n]).to_bits()
            );
        }
    }
}
