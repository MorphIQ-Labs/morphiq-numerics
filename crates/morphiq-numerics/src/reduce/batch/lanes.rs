//! One independent row per SIMD lane, with the scalar recurrence in each.

use morphiq_numerics_arch::{Simd, WithSimd};

use super::{Operation, RowBatch, finish, scalar_row};

pub(super) fn evaluate<O: Operation>(rows: RowBatch<'_>, operation: O, out: &mut [f64]) {
    let count = rows.rows;
    let mut batch = Batch {
        rows,
        operation,
        out,
        start: 0,
    };
    // Reuse the tridiagonal solver's width cascade: no inactive lanes, and
    // vector-sized remainders still use the available narrower backend.
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    {
        use morphiq_numerics_arch::{Avx2, Avx512, Sse2};
        if count >= Avx512::LANES
            && let Some(k) = Avx512::try_new()
        {
            batch.start = k.vectorize(&mut batch);
        }
        if count - batch.start >= Avx2::LANES
            && let Some(k) = Avx2::try_new()
        {
            batch.start = k.vectorize(&mut batch);
        }
        if count - batch.start >= Sse2::LANES {
            batch.start = Sse2::new().vectorize(&mut batch);
        }
    }
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    {
        batch.start = morphiq_numerics_arch::Neon::new().vectorize(&mut batch);
    }
    #[cfg(not(any(
        all(target_arch = "x86_64", target_feature = "sse2"),
        all(target_arch = "aarch64", target_feature = "neon")
    )))]
    {
        batch.start = morphiq_numerics_arch::Scalar::new().vectorize(&mut batch);
    }
    for row in batch.start..count {
        batch.out[row] = scalar_row(rows, &batch.operation, row);
    }
}

#[inline(always)]
pub(super) fn load<K: Simd>(k: K, rows: RowBatch<'_>, row: usize, column: usize) -> K::F {
    let mut values = K::Array::default();
    if rows.row_stride == 1 {
        let at = row + column * rows.column_stride;
        values
            .as_mut()
            .copy_from_slice(&rows.data[at..at + K::LANES]);
    } else {
        for (lane, value) in values.as_mut().iter_mut().enumerate() {
            *value = morphiq_numerics_arch::read_lane(rows.entry(row + lane, column));
        }
    }
    k.load(values)
}

struct Batch<'a, 'o, O> {
    rows: RowBatch<'a>,
    operation: O,
    out: &'o mut [f64],
    start: usize,
}

impl<O: Operation> Batch<'_, '_, O> {
    #[inline(always)]
    fn store<K: Simd>(&mut self, k: K, row: usize, total: K::F) {
        for (lane, &value) in k.store(total).as_ref().iter().enumerate() {
            self.out[row + lane] = finish(self.rows, &self.operation, row + lane, value);
        }
    }
}

impl<O: Operation> WithSimd for &mut Batch<'_, '_, O> {
    type Output = usize;

    #[inline(always)]
    fn with<K: Simd>(self, k: K) -> usize {
        let end = self.start + (self.rows.rows - self.start) / K::LANES * K::LANES;
        let paired_end = if O::INTERLEAVE_PACKETS {
            self.start + (end - self.start) / (2 * K::LANES) * (2 * K::LANES)
        } else {
            self.start
        };
        // Independent packets overlap the recurrence's dependency chains.
        // No accumulators are merged: every lane still visits columns in order.
        for row in (self.start..paired_end).step_by(2 * K::LANES) {
            let next = row + K::LANES;
            let mut first = self
                .operation
                .vector_term(k, load(k, self.rows, row, 0), row, 0);
            let mut second = self
                .operation
                .vector_term(k, load(k, self.rows, next, 0), next, 0);
            for column in 1..self.rows.columns {
                let a = self
                    .operation
                    .vector_term(k, load(k, self.rows, row, column), row, column);
                let b =
                    self.operation
                        .vector_term(k, load(k, self.rows, next, column), next, column);
                first = self.operation.vector_combine(k, first, a);
                second = self.operation.vector_combine(k, second, b);
            }
            self.store(k, row, first);
            self.store(k, next, second);
        }
        for row in (paired_end..end).step_by(K::LANES) {
            let first = load(k, self.rows, row, 0);
            let mut total = self.operation.vector_term(k, first, row, 0);
            for column in 1..self.rows.columns {
                let values = load(k, self.rows, row, column);
                let terms = self.operation.vector_term(k, values, row, column);
                total = self.operation.vector_combine(k, total, terms);
            }
            self.store(k, row, total);
        }
        end
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::random::SplitMix64;
    use crate::reduce::batch::{Complex, Dot, Maximum, Squares, Sum};
    use std::{vec, vec::Vec};

    fn compare<K: Simd, O: Operation>(k: K, rows: RowBatch<'_>, operation: O) {
        let expected: Vec<_> = (0..rows.rows)
            .map(|row| scalar_row(rows, &operation, row).to_bits())
            .collect();
        let mut out = vec![0.0; rows.rows];
        let mut batch = Batch {
            rows,
            operation,
            out: &mut out,
            start: 0,
        };
        let sentinel = 0x7ff8_0000_0000_5678;
        // Narrower backends resume after a wider backend's completed prefix.
        // Exercise that offset even on hosts with only one native SIMD width.
        for start in [0, K::LANES, 2 * K::LANES] {
            if start > rows.rows {
                continue;
            }
            batch.start = start;
            batch.out.fill(f64::from_bits(sentinel));
            let end = k.vectorize(&mut batch);
            // The kernel owns every full packet, not just a scalar-equivalent
            // subset. Its reported unprocessed suffix must remain untouched.
            assert!(start <= end && end <= rows.rows);
            assert!(rows.rows - end < K::LANES);
            assert_eq!((end - start) % K::LANES, 0);
            for (r, &value) in batch.out.iter().enumerate() {
                let bits = if r < start || r >= end {
                    sentinel
                } else {
                    expected[r]
                };
                assert_eq!(
                    value.to_bits(),
                    bits,
                    "{}: row={r}, start={start}, end={end}",
                    K::NAME
                );
            }
            for row in end..rows.rows {
                batch.out[row] = scalar_row(rows, &batch.operation, row);
            }
            assert_eq!(
                batch.out.iter().map(|x| x.to_bits()).collect::<Vec<_>>(),
                expected
                    .iter()
                    .enumerate()
                    .map(|(r, &value)| { if r < start { sentinel } else { value } })
                    .collect::<Vec<_>>(),
                "{}: rows={}, columns={}, start={start}",
                K::NAME,
                rows.rows,
                rows.columns,
            );
        }
    }

    fn exercise<K: Simd>(k: K) {
        // At 2^54 the increment of one is lost. Each ordered row must end
        // at its distinct row number, not recover the lost one or mix rows.
        let large = f64::from_bits((1023 + 54) << 52);
        for rows in [
            2 * K::LANES - 1,
            2 * K::LANES,
            2 * K::LANES + 1,
            4 * K::LANES + 1,
        ] {
            let data: Vec<_> = (0..rows)
                .flat_map(|r| [large, 1.0, -large, f64::from(u32::try_from(r).unwrap())])
                .collect();
            let view = RowBatch::row_major(&data, rows, 4).unwrap();
            for r in 0..rows {
                assert_eq!(
                    scalar_row(view, &Sum, r),
                    f64::from(u32::try_from(r).unwrap())
                );
            }
            compare(k, view, Sum);
        }
        let mut random = SplitMix64::new(0x0378_ba7c_1a4e_0001);
        let special = [
            0.0,
            -0.0,
            f64::from_bits(1),
            f64::MAX,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::from_bits(0x7ff0_0000_0000_0042),
            f64::from_bits(0xfff8_0000_0000_1234),
        ];
        for rows in (0..=17).chain([31, 32, 33]) {
            for columns in [1, 2, 7, 8, 17] {
                for (rs, cs) in [(columns, 1), (1, rows), (columns * 3 + 2, 3), (0, 1)] {
                    let extent = if rows == 0 {
                        0
                    } else {
                        (rows - 1) * rs + (columns - 1) * cs + 1
                    };
                    let data: Vec<_> = (0..extent)
                        .map(|i| {
                            if i % 3 == 0 {
                                special[i % special.len()]
                            } else {
                                f64::from_bits(random.next_u64())
                            }
                        })
                        .collect();
                    let shared: Vec<_> = (0..columns)
                        .map(|i| special[(i + 3) % special.len()])
                        .collect();
                    let view = RowBatch::strided(&data, rows, columns, rs, cs).unwrap();
                    compare(k, view, Sum);
                    compare(k, view, Squares);
                    compare(k, view, Maximum);
                    compare(k, view, Dot(&shared));
                    let imaginary = RowBatch::strided(&shared, rows, columns, 0, 1).unwrap();
                    compare(k, view, Complex(imaginary));
                }
            }
        }
    }

    #[test]
    fn every_available_backend_keeps_independent_rows_identical() {
        exercise(morphiq_numerics_arch::Scalar::new());
        #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
        exercise(morphiq_numerics_arch::Neon::new());
        #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
        {
            exercise(morphiq_numerics_arch::Sse2::new());
            if let Some(k) = morphiq_numerics_arch::Avx2::try_new() {
                exercise(k);
            }
            if let Some(k) = morphiq_numerics_arch::Avx512::try_new() {
                exercise(k);
            }
        }
    }
}
