// The Thomas recurrence is adapted from MorphIQ Risk at
// 100880f67b9da1c66e9a9d03ba9e1a5ad876eb5c, under its MIT license.
// Copyright (c) 2026 MorphIQ Labs. See THIRD_PARTY_NOTICES.md in this crate.
//! Independent RHS columns and interior obstacle rows in scalar arithmetic order.
use super::{Error, Factors};
use morphiq_numerics_arch::{Simd, WithSimd};

pub(super) fn solve(
    factors: &Factors<'_, '_>,
    count: usize,
    rhs: &[f64],
    out: &mut [f64],
) -> Result<(), Error> {
    let mut batch = Batch {
        factors,
        count,
        rhs,
        out,
        start: 0,
    };
    // Cascade widths so short batches and vector-sized remainders still use
    // SIMD. No dummy lanes: a padded value could overflow at a tiny pivot.
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    {
        use morphiq_numerics_arch::{Avx2, Avx512, Sse2};
        if count >= Avx512::LANES
            && let Some(k) = Avx512::try_new()
        {
            batch.start = k.vectorize(&mut batch)?;
        }
        if count - batch.start >= Avx2::LANES
            && let Some(k) = Avx2::try_new()
        {
            batch.start = k.vectorize(&mut batch)?;
        }
        if count - batch.start >= Sse2::LANES {
            batch.start = Sse2::new().vectorize(&mut batch)?;
        }
    }
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    {
        batch.start = morphiq_numerics_arch::Neon::new().vectorize(&mut batch)?;
    }
    // Also type-check and exercise the generic kernel on non-vector targets.
    #[cfg(not(any(
        all(target_arch = "x86_64", target_feature = "sse2"),
        all(target_arch = "aarch64", target_feature = "neon")
    )))]
    {
        batch.start = morphiq_numerics_arch::Scalar::new().vectorize(&mut batch)?;
    }
    factors.solve_columns(count, rhs, batch.out, batch.start)
}

pub(super) struct Batch<'s, 'a, 'w> {
    pub(super) factors: &'s Factors<'a, 'w>,
    pub(super) count: usize,
    pub(super) rhs: &'s [f64],
    pub(super) out: &'s mut [f64],
    pub(super) start: usize,
}

#[inline(always)]
fn load<K: Simd>(k: K, values: &[f64], at: usize) -> K::F {
    let mut array = K::Array::default();
    array.as_mut().copy_from_slice(&values[at..at + K::LANES]);
    k.load(array)
}

#[inline(always)]
fn store<K: Simd>(k: K, value: K::F, out: &mut [f64], at: usize) -> Result<(), Error> {
    if k.mask_bits(k.le(k.abs(value), k.splat(f64::MAX))) != (1 << K::LANES) - 1 {
        return Err(Error::Range);
    }
    out[at..at + K::LANES].copy_from_slice(k.store(value).as_ref());
    Ok(())
}

impl WithSimd for &mut Batch<'_, '_, '_> {
    type Output = Result<usize, Error>;
    #[inline(always)]
    fn with<K: Simd>(self, k: K) -> Self::Output {
        let n = self.factors.matrix.len();
        let end = self.start + (self.count - self.start) / K::LANES * K::LANES;
        for column in (self.start..end).step_by(K::LANES) {
            let mut previous = k.splat(0.0);
            for row in 0..n {
                let at = row * self.count + column;
                let rhs = load(k, self.rhs, at);
                let numerator = if row == 0 {
                    rhs
                } else {
                    k.sub(
                        rhs,
                        k.mul(k.splat(self.factors.matrix.lower[row - 1]), previous),
                    )
                };
                previous = k.div(numerator, k.splat(self.factors.pivots[row]));
                store(k, previous, self.out, at)?;
            }
            // `previous` is the last forward value, then the next solved row.
            for row in (0..n.saturating_sub(1)).rev() {
                let at = row * self.count + column;
                previous = k.sub(
                    load(k, self.out, at),
                    k.mul(k.splat(self.factors.normalized_upper[row]), previous),
                );
                store(k, previous, self.out, at)?;
            }
        }
        Ok(end)
    }
}

pub(super) fn check_interior(
    factors: &Factors<'_, '_>,
    rhs: &[f64],
    obstacle: &[f64],
    x: &[f64],
) -> Result<usize, Error> {
    morphiq_numerics_arch::dispatch(Interior {
        factors,
        rhs,
        obstacle,
        x,
    })
}

struct Interior<'s, 'a, 'w> {
    factors: &'s Factors<'a, 'w>,
    rhs: &'s [f64],
    obstacle: &'s [f64],
    x: &'s [f64],
}

impl WithSimd for Interior<'_, '_, '_> {
    type Output = Result<usize, Error>;
    #[inline(always)]
    fn with<K: Simd>(self, k: K) -> Self::Output {
        let Self {
            factors,
            rhs,
            obstacle,
            x,
        } = self;
        let a = factors.matrix;
        let end = 2 + (a.len() - 3) / K::LANES * K::LANES;
        let one = k.splat(1.0);
        let max = k.splat(f64::MAX);
        for i in (2..end).step_by(K::LANES) {
            let lower = load(k, a.lower, i - 1);
            let upper = load(k, a.upper, i);
            let diagonal = load(k, a.diagonal, i);
            let pivot = load(k, factors.pivots, i);
            let previous_upper = load(k, factors.normalized_upper, i - 1);
            let normalized = load(k, factors.normalized_upper, i);
            let previous = load(k, x, i - 1);
            let value = load(k, x, i);
            let next = load(k, x, i + 1);
            let b = load(k, rhs, i);
            let floor = load(k, obstacle, i);
            let residual = k.sub(
                k.add(
                    k.add(k.mul(lower, previous), k.mul(diagonal, value)),
                    k.mul(upper, next),
                ),
                b,
            );
            let factored = k.add(
                k.mul(
                    k.abs(lower),
                    k.add(k.abs(previous), k.mul(k.abs(previous_upper), k.abs(value))),
                ),
                k.mul(
                    k.abs(pivot),
                    k.add(k.abs(value), k.mul(k.abs(normalized), k.abs(next))),
                ),
            );
            let roundoff = k.mul(k.splat(5.0 * f64::EPSILON), k.add(factored, k.abs(b)));
            let matrix_scale = k.add(k.add(one, k.abs(lower)), k.abs(pivot));
            let solution_scale = k.add(
                k.add(k.add(one, k.abs(previous)), k.abs(value)),
                k.abs(next),
            );
            let finite = k.and_m(
                k.and_m(k.le(k.abs(residual), max), k.le(roundoff, max)),
                k.and_m(k.le(matrix_scale, max), k.le(solution_scale, max)),
            );
            // Policy iterates can be below the floor. Equality includes opposite signed zeros.
            let contact = k.and_m(k.le(value, floor), k.le(floor, value));
            let within = k.and_m(
                k.le(k.neg(roundoff), residual),
                k.or_m(contact, k.le(residual, roundoff)),
            );
            // Only scalar checks can refuse a row or apply the underflow allowance.
            let mut pending = k.mask_bits(k.not_m(k.and_m(finite, within)));
            while pending != 0 {
                let row = i + pending.trailing_zeros() as usize;
                factors.check_row(rhs, obstacle, x, row)?;
                pending &= pending - 1;
            }
        }
        Ok(end)
    }
}

#[test]
fn interior_blocks_preserve_the_first_bad_row_on_each_backend() {
    struct Check;
    impl WithSimd for Check {
        type Output = ();
        fn with<K: Simd>(self, k: K) {
            // For x_i = i+1, row i is -(i) + 4(i+1) - (i+2) = 2(i+1).
            // Only the full interior blocks are examined by this kernel.
            const N: usize = 21;
            let mut pivots = [0.0; N];
            let mut upper = [0.0; N - 1];
            let matrix =
                super::UnpivotedTridiagonal::new(&[-1.0; N - 1], &[4.0; N], &[-1.0; N - 1])
                    .unwrap();
            let f = matrix.factor_into(&mut pivots, &mut upper).unwrap();
            let x: [f64; N] = core::array::from_fn(|i| (i + 1) as f64);
            let end = 2 + (N - 3) / K::LANES * K::LANES;
            for i in 2..end {
                let mut rhs = x.map(|v| 2.0 * v);
                let mut floor = [0.0; N];
                let check = |b: &[f64], obstacle: &[f64]| {
                    k.vectorize(Interior {
                        factors: &f.factors,
                        rhs: b,
                        obstacle,
                        x: &x,
                    })
                };
                rhs[i] -= 1.0;
                floor[i] = x[i];
                assert_eq!(check(&rhs, &floor), Ok(end), "{}", K::NAME);
                floor[i] = 0.0;
                rhs[i + 1] += 1.0;
                assert_eq!(
                    check(&rhs, &floor),
                    Err(Error::NotComplementary(i)),
                    "{}",
                    K::NAME
                );
            }
        }
    }
    for backend in crate::lanes::tests::backends() {
        backend.vectorize(Check);
    }
}
