//! Row-wise scalar identity, independent closed forms, and checked view ownership.

use morphiq_numerics::reduce::{
    self, ReductionError, RowBatch, complex_energy_rows_into, dot_rows_into, max_abs_rows_into,
    sum_rows_into, sum_squares_rows_into,
};
use morphiq_numerics_reference::Words;

#[derive(Clone, Copy)]
enum Layout {
    Row,
    Column,
    Padded,
    PaddedContiguous,
}

struct Storage {
    data: Vec<f64>,
    rows: usize,
    columns: usize,
    row_stride: usize,
    column_stride: usize,
}

impl Storage {
    fn new(logical: &[Vec<f64>], columns: usize, layout: Layout) -> Self {
        let rows = logical.len();
        let (row_stride, column_stride) = match layout {
            Layout::Row => (columns, 1),
            Layout::Column => (1, rows),
            Layout::Padded => (columns * 3 + 5, 3),
            Layout::PaddedContiguous => (columns + 5, 1),
        };
        let extent = if rows == 0 || columns == 0 {
            0
        } else {
            (rows - 1) * row_stride + (columns - 1) * column_stride + 1
        };
        // A wrong stride/extent reaching padding must not look like a valid zero.
        let mut data = vec![f64::from_bits(0x7ff8_0000_dead_beef); extent + 7];
        for (r, row) in logical.iter().enumerate() {
            for (c, &value) in row.iter().enumerate() {
                data[r * row_stride + c * column_stride] = value;
            }
        }
        Self {
            data,
            rows,
            columns,
            row_stride,
            column_stride,
        }
    }

    fn view(&self) -> RowBatch<'_> {
        RowBatch::strided(
            &self.data,
            self.rows,
            self.columns,
            self.row_stride,
            self.column_stride,
        )
        .unwrap()
    }

    fn subview(&self, start: usize, end: usize) -> RowBatch<'_> {
        let offset = if start == end || self.columns == 0 {
            0
        } else {
            start * self.row_stride
        };
        RowBatch::strided(
            &self.data[offset..],
            end - start,
            self.columns,
            self.row_stride,
            self.column_stride,
        )
        .unwrap()
    }
}

fn assert_bits(actual: &[f64], expected: &[f64]) {
    assert_eq!(
        actual.iter().map(|x| x.to_bits()).collect::<Vec<_>>(),
        expected.iter().map(|x| x.to_bits()).collect::<Vec<_>>(),
    );
}

#[test]
fn every_layout_preserves_scalar_bits_and_row_isolation() {
    let special = [
        0.0,
        -0.0,
        f64::from_bits(1),
        f64::MIN_POSITIVE,
        f64::MAX,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::from_bits(0xfff0_0000_0000_0042),
        f64::from_bits(0x7ff8_0000_0000_1234),
    ];
    let mut words = Words::new(0x0378_ba7c_0000_0001);
    for rows in [0, 1, 2, 3, 4, 7, 8, 9, 32] {
        for columns in [0, 1, 2, 3, 7, 8, 9, 17, 31, 32, 33, 65] {
            let real: Vec<Vec<f64>> = (0..rows)
                .map(|r| {
                    (0..columns)
                        .map(|c| {
                            if (r + c) % 7 == 0 {
                                special[(r + c) % special.len()]
                            } else {
                                words.with_exponent(-30 + i64::try_from(r % 60).unwrap())
                            }
                        })
                        .collect()
                })
                .collect();
            let imaginary: Vec<Vec<f64>> = (0..rows)
                .map(|r| {
                    (0..columns)
                        .map(|c| {
                            if (r + c) % 11 == 0 {
                                special[(r * 3 + c) % special.len()]
                            } else {
                                f64::from_bits(words.next_word())
                            }
                        })
                        .collect()
                })
                .collect();
            let shared: Vec<_> = (0..columns)
                .map(|c| {
                    if c % 13 == 0 {
                        special[c % special.len()]
                    } else {
                        0.5
                    }
                })
                .collect();
            let expected = [
                real.iter().map(|row| reduce::sum(row)).collect::<Vec<_>>(),
                real.iter().map(|row| reduce::dot(row, &shared)).collect(),
                real.iter().map(|row| reduce::sum_squares(row)).collect(),
                real.iter().map(|row| reduce::max_abs(row)).collect(),
                real.iter()
                    .zip(&imaginary)
                    .map(|(re, im)| {
                        reduce::complex_energy(re.iter().zip(im).map(|(&re, &im)| [re, im]))
                    })
                    .collect(),
            ];
            for layout in [
                Layout::Row,
                Layout::Column,
                Layout::Padded,
                Layout::PaddedContiguous,
            ] {
                let re = Storage::new(&real, columns, layout);
                assert_eq!(re.view().rows(), rows);
                assert_eq!(re.view().columns(), columns);
                // Secondary storage deliberately has a different layout.
                let im = Storage::new(&imaginary, columns, Layout::Padded);
                let mut out = vec![f64::NAN; rows];
                sum_rows_into(re.view(), &mut out).unwrap();
                assert_bits(&out, &expected[0]);
                dot_rows_into(re.view(), &shared, &mut out).unwrap();
                assert_bits(&out, &expected[1]);
                sum_squares_rows_into(re.view(), &mut out).unwrap();
                assert_bits(&out, &expected[2]);
                max_abs_rows_into(re.view(), &mut out).unwrap();
                assert_bits(&out, &expected[3]);
                complex_energy_rows_into(re.view(), im.view(), &mut out).unwrap();
                assert_bits(&out, &expected[4]);

                // Partitioning the same immutable rows changes dispatch widths,
                // not the results, including neighbours containing NaNs.
                for (operation, expected) in expected.iter().enumerate() {
                    for split in 0..=rows {
                        for (start, end) in [(0, split), (split, rows)] {
                            let part = re.subview(start, end);
                            let result = &mut out[start..end];
                            match operation {
                                0 => sum_rows_into(part, result),
                                1 => dot_rows_into(part, &shared, result),
                                2 => sum_squares_rows_into(part, result),
                                3 => max_abs_rows_into(part, result),
                                _ => complex_energy_rows_into(part, im.subview(start, end), result),
                            }
                            .unwrap();
                        }
                        assert_bits(&out, expected);
                    }
                }
            }
        }
    }
}

#[test]
fn contiguous_sums_preserve_order_special_values_and_overlapping_rows() {
    // IEEE binary64: 2^53 + 1 rounds to 2^53, before the cancellation.
    let large = 9_007_199_254_740_992.0;
    let first_nan = f64::from_bits(0xfff0_0000_0000_0042);
    let later_nan = f64::from_bits(0x7ff8_0000_0000_1234);
    let tiny = f64::from_bits(1);
    let logical = [
        vec![large, 1.0, -large, 3.0],
        vec![-0.0; 4],
        vec![f64::MAX, f64::MAX, -f64::MAX, -f64::MAX],
        vec![f64::INFINITY, f64::NEG_INFINITY, 1.0, 2.0],
        vec![first_nan, 1.0, later_nan, 0.0],
        vec![1.0, 2.0, 3.0, later_nan],
        vec![tiny; 4],
        vec![-large, -1.0, large, -3.0],
        vec![1.0, 2.0, 3.0, 4.0],
    ];
    let expected = [
        3.0,
        -0.0,
        f64::INFINITY,
        f64::from_bits(0x7ff8_0000_0000_0000),
        first_nan,
        later_nan,
        f64::from_bits(4),
        -3.0,
        10.0,
    ];
    for count in 0..=logical.len() {
        let storage = Storage::new(&logical[..count], 4, Layout::PaddedContiguous);
        let mut out = vec![f64::NAN; count];
        sum_rows_into(storage.view(), &mut out).unwrap();
        assert_bits(&out, &expected[..count]);
    }

    // Sliding windows overlap, but each recurrence still visits its own columns.
    let overlap = [large, 1.0, -large, 3.0].repeat(3);
    let mut out = [f64::NAN; 9];
    sum_rows_into(RowBatch::strided(&overlap, 9, 4, 1, 1).unwrap(), &mut out).unwrap();
    assert_bits(&out, &[3.0, 4.0, 4.0, 4.0, 3.0, 4.0, 4.0, 4.0, 3.0]);
}

#[test]
fn maximum_preserves_magnitude_boundaries_and_first_nan_payload() {
    let tiny = f64::from_bits(1);
    let below_normal = f64::from_bits(0x000f_ffff_ffff_ffff);
    let below_one = f64::from_bits(0x3fef_ffff_ffff_ffff);
    let above_one = f64::from_bits(0x3ff0_0000_0000_0001);
    let first_nan = f64::from_bits(0xfff0_0000_0000_0001);
    let later_nan = f64::from_bits(0x7fff_ffff_ffff_ffff);
    // These are IEEE-format boundary witnesses, not a recomputed maximum.
    let logical = vec![
        vec![-0.0, 0.0, -0.0],
        vec![-3.0 * tiny, tiny, -2.0 * tiny],
        vec![below_normal, -f64::MIN_POSITIVE, below_normal],
        vec![below_one, -1.0, above_one],
        vec![f64::MAX, f64::NEG_INFINITY, f64::MAX],
        vec![first_nan, f64::INFINITY, later_nan],
        vec![f64::INFINITY, first_nan, later_nan],
        vec![later_nan, first_nan, f64::MAX],
        vec![-f64::MAX, f64::MIN_POSITIVE, -tiny],
    ];
    let expected = [
        0.0,
        3.0 * tiny,
        f64::MIN_POSITIVE,
        above_one,
        f64::INFINITY,
        first_nan,
        first_nan,
        later_nan,
        f64::MAX,
    ];
    for layout in [
        Layout::Row,
        Layout::Column,
        Layout::Padded,
        Layout::PaddedContiguous,
    ] {
        let storage = Storage::new(&logical, 3, layout);
        for split in 0..=logical.len() {
            let mut out = [f64::NAN; 9];
            max_abs_rows_into(storage.subview(0, split), &mut out[..split]).unwrap();
            max_abs_rows_into(storage.subview(split, logical.len()), &mut out[split..]).unwrap();
            assert_bits(&out, &expected);
        }
    }
}

#[test]
fn closed_form_integer_rows_are_exact() {
    // Full groups, every scalar remainder count, and a singleton column.
    for (rows, columns) in [(4, 1), (5, 2), (6, 7), (7, 32), (9, 7)] {
        let real: Vec<Vec<_>> = (0..rows)
            .map(|r| (0..columns).map(|c| f64::from(r + c)).collect())
            .collect();
        let imaginary: Vec<Vec<_>> = (0..rows)
            .map(|r| {
                (0..columns)
                    .map(|c| 2.0 * f64::from(c) - f64::from(r))
                    .collect()
            })
            .collect();
        let shared: Vec<_> = (0..columns).map(|c| f64::from(c + 1)).collect();
        let re = Storage::new(&real, columns as usize, Layout::Column);
        let im = Storage::new(&imaginary, columns as usize, Layout::Row);
        let mut out = vec![0.0; rows as usize];
        let n = f64::from(columns);
        let sum_c = n * (n - 1.0) / 2.0;
        let sum_c2 = n * (n - 1.0) * (2.0 * n - 1.0) / 6.0;
        sum_rows_into(re.view(), &mut out).unwrap();
        for (r, actual) in (0..rows).zip(out.iter().copied()) {
            assert_eq!(actual, n * f64::from(r) + sum_c);
        }
        dot_rows_into(re.view(), &shared, &mut out).unwrap();
        for (r, actual) in (0..rows).zip(out.iter().copied()) {
            assert_eq!(actual, f64::from(r) * (sum_c + n) + sum_c2 + sum_c);
        }
        sum_squares_rows_into(re.view(), &mut out).unwrap();
        for (r, actual) in (0..rows).zip(out.iter().copied()) {
            let r = f64::from(r);
            assert_eq!(actual, n * r * r + 2.0 * r * sum_c + sum_c2);
        }
        max_abs_rows_into(re.view(), &mut out).unwrap();
        for (r, actual) in (0..rows).zip(out.iter().copied()) {
            assert_eq!(actual, f64::from(r + columns - 1));
        }
        complex_energy_rows_into(re.view(), im.view(), &mut out).unwrap();
        for (r, actual) in (0..rows).zip(out.iter().copied()) {
            let r = f64::from(r);
            assert_eq!(actual, 2.0 * n * r * r - 2.0 * r * sum_c + 5.0 * sum_c2);
        }
        let re = Storage::new(&real, columns as usize, Layout::PaddedContiguous);
        complex_energy_rows_into(re.view(), im.view(), &mut out).unwrap();
        for (r, actual) in (0..rows).zip(out.iter().copied()) {
            let r = f64::from(r);
            assert_eq!(actual, 2.0 * n * r * r - 2.0 * r * sum_c + 5.0 * sum_c2);
        }
    }
}

#[test]
fn complex_batches_support_independent_component_layouts() {
    let special = [
        -0.0,
        1.0,
        f64::from_bits(1),
        f64::MAX,
        f64::INFINITY,
        f64::from_bits(0xfff0_0000_0000_0042),
        f64::from_bits(0x7ff8_0000_0000_1234),
    ];
    for rows in [0, 1, 2, 3, 4, 7, 8, 9] {
        for columns in [0, 1, 2, 3, 8, 9, 17] {
            let re: Vec<Vec<_>> = (0..rows)
                .map(|r| {
                    (0..columns)
                        .map(|c| special[(r + c) % special.len()])
                        .collect()
                })
                .collect();
            let im: Vec<Vec<_>> = (0..rows)
                .map(|r| {
                    (0..columns)
                        .map(|c| special[(2 * r + c + 1) % special.len()])
                        .collect()
                })
                .collect();
            let expected: Vec<_> = re
                .iter()
                .zip(&im)
                .map(|(re, im)| {
                    reduce::complex_energy(re.iter().zip(im).map(|(&re, &im)| [re, im]))
                })
                .collect();
            for real_layout in [
                Layout::Row,
                Layout::Column,
                Layout::Padded,
                Layout::PaddedContiguous,
            ] {
                for imaginary_layout in [
                    Layout::Row,
                    Layout::Column,
                    Layout::Padded,
                    Layout::PaddedContiguous,
                ] {
                    let real = Storage::new(&re, columns, real_layout);
                    let imaginary = Storage::new(&im, columns, imaginary_layout);
                    let mut out = vec![0.0; rows];
                    complex_energy_rows_into(real.view(), imaginary.view(), &mut out).unwrap();
                    assert_bits(&out, &expected);
                    for split in 0..=rows {
                        for (start, end) in [(0, split), (split, rows)] {
                            complex_energy_rows_into(
                                real.subview(start, end),
                                imaginary.subview(start, end),
                                &mut out[start..end],
                            )
                            .unwrap();
                        }
                        assert_bits(&out, &expected);
                    }
                }
            }
        }
    }
}

#[test]
fn contiguous_products_use_every_shared_column_and_scalar_tail() {
    for rows in 0..=9_u32 {
        for columns in 0..=17_u32 {
            let logical: Vec<Vec<_>> = (0..rows)
                .map(|r| (0..columns).map(|c| f64::from(r + c)).collect())
                .collect();
            let shared: Vec<_> = (0..columns).map(|c| f64::from(c + 1)).collect();
            let n = f64::from(columns);
            // Independent closed forms for sum(c) and sum(c^2), c=0..n-1.
            let sum_c = n * (n - 1.0) / 2.0;
            let sum_c2 = n * (n - 1.0) * (2.0 * n - 1.0) / 6.0;
            for layout in [Layout::Row, Layout::PaddedContiguous, Layout::Column] {
                let storage = Storage::new(&logical, columns as usize, layout);
                let mut out = vec![f64::NAN; rows as usize];
                dot_rows_into(storage.view(), &shared, &mut out).unwrap();
                for (r, &actual) in (0..rows).zip(&out) {
                    assert_eq!(actual, f64::from(r) * (sum_c + n) + sum_c2 + sum_c);
                }
                sum_squares_rows_into(storage.view(), &mut out).unwrap();
                for (r, &actual) in (0..rows).zip(&out) {
                    let r = f64::from(r);
                    assert_eq!(actual, n * r * r + 2.0 * r * sum_c + sum_c2);
                }
            }
        }
    }
}

#[test]
fn contiguous_dot_preserves_payload_order_after_created_nans() {
    let a = f64::from_bits(0xfff0_0000_0000_0042);
    let b = f64::from_bits(0x7ff8_0000_0000_1234);
    for shared_nan_at in [2, 3] {
        let mut shared = [0.0, 2.0, 3.0, 4.0];
        shared[shared_nan_at] = b;
        let logical: Vec<Vec<_>> = (0..9)
            .map(|r| {
                let mut row = vec![f64::INFINITY, 1.0, 1.0, 1.0];
                if r % 5 < 4 {
                    row[r % 5] = a;
                }
                row
            })
            .collect();
        for layout in [Layout::Row, Layout::PaddedContiguous, Layout::Column] {
            let storage = Storage::new(&logical, 4, layout);
            let mut out = [0.0; 9];
            dot_rows_into(storage.view(), &shared, &mut out).unwrap();
            for (r, actual) in out.into_iter().enumerate() {
                let expected = if r % 5 <= shared_nan_at { a } else { b };
                assert_eq!(actual.to_bits(), expected.to_bits());
            }
        }
    }
    let rows = RowBatch::strided(&[-0.0; 4], 9, 4, 0, 1).unwrap();
    let mut out = [0.0; 9];
    dot_rows_into(rows, &[1.0, 2.0, 3.0, 4.0], &mut out).unwrap();
    assert_eq!(out.map(f64::to_bits), [(-0.0_f64).to_bits(); 9]);
}

#[test]
fn shapes_are_checked_before_writing_any_output() {
    let rows = RowBatch::row_major(&[1.0; 6], 2, 3).unwrap();
    let wrong_shape = RowBatch::column_major(&[1.0; 6], 3, 2).unwrap();
    let mut out = [f64::from_bits(0x7ff0_0000_0000_0042), -0.0, 7.0];
    let before = out.map(f64::to_bits);
    for result in [
        sum_rows_into(rows, &mut out),
        sum_squares_rows_into(rows, &mut out),
        max_abs_rows_into(rows, &mut out),
        dot_rows_into(rows, &[1.0; 3], &mut out),
        complex_energy_rows_into(rows, rows, &mut out),
    ] {
        assert_eq!(result, Err(ReductionError::Shape));
    }
    assert_eq!(out.map(f64::to_bits), before);
    assert_eq!(
        dot_rows_into(rows, &[1.0; 2], &mut out[..2]),
        Err(ReductionError::Shape)
    );
    assert_eq!(
        complex_energy_rows_into(rows, wrong_shape, &mut out[..2]),
        Err(ReductionError::Shape)
    );
    // Each shape axis is independently enforced, not only when both disagree.
    for other in [
        RowBatch::row_major(&[1.0; 9], 3, 3).unwrap(),
        RowBatch::row_major(&[1.0; 8], 2, 4).unwrap(),
    ] {
        assert_eq!(
            complex_energy_rows_into(rows, other, &mut out[..2]),
            Err(ReductionError::Shape)
        );
    }
    assert_eq!(out.map(f64::to_bits), before);
    let empty_rows = RowBatch::row_major(&[], 0, 3).unwrap();
    let empty_other = RowBatch::row_major(&[], 0, 4).unwrap();
    assert_eq!(
        complex_energy_rows_into(empty_rows, empty_other, &mut []),
        Err(ReductionError::Shape)
    );
    let empty_columns = RowBatch::row_major(&[], 2, 0).unwrap();
    let empty_other = RowBatch::row_major(&[], 3, 0).unwrap();
    assert_eq!(
        complex_energy_rows_into(empty_columns, empty_other, &mut out[..2]),
        Err(ReductionError::Shape)
    );
    assert_eq!(out.map(f64::to_bits), before);
}

#[test]
fn address_overflow_and_out_of_range_views_are_rejected() {
    for result in [
        RowBatch::row_major(&[], usize::MAX, 2),
        RowBatch::column_major(&[], 2, usize::MAX),
        RowBatch::row_major(&[1.0; 3], 2, 2),
        RowBatch::strided(&[1.0], 2, 2, usize::MAX, 1),
        RowBatch::strided(&[1.0], 3, 1, usize::MAX, 0),
        RowBatch::strided(&[1.0], 1, 3, 0, usize::MAX),
        RowBatch::strided(&[1.0], 1, 2, 0, 1),
    ] {
        assert_eq!(result.unwrap_err(), ReductionError::Shape);
    }
    let empty = RowBatch::strided(&[], 0, usize::MAX, usize::MAX, usize::MAX).unwrap();
    sum_rows_into(empty, &mut []).unwrap();
    let empty_rows = RowBatch::strided(&[], 9, 0, usize::MAX, usize::MAX).unwrap();
    let mut out = [f64::NAN; 9];
    for apply in [sum_rows_into, sum_squares_rows_into, max_abs_rows_into] {
        apply(empty_rows, &mut out).unwrap();
        assert_eq!(out.map(f64::to_bits), [0; 9]);
    }
    dot_rows_into(empty_rows, &[], &mut out).unwrap();
    assert_eq!(out.map(f64::to_bits), [0; 9]);
    complex_energy_rows_into(empty_rows, empty_rows, &mut out).unwrap();
    assert_eq!(out.map(f64::to_bits), [0; 9]);
}

#[test]
fn zero_strides_repeat_inputs_without_copying_or_reassociation() {
    let rows = RowBatch::strided(&[-0.0], 9, 7, 0, 0).unwrap();
    let mut out = [1.0; 9];
    sum_rows_into(rows, &mut out).unwrap();
    assert_eq!(out.map(f64::to_bits), [(-0.0_f64).to_bits(); 9]);
    max_abs_rows_into(rows, &mut out).unwrap();
    assert_eq!(out.map(f64::to_bits), [0; 9]);
    let rows = RowBatch::strided(&[1.0, 2.0, 3.0], 9, 3, 0, 1).unwrap();
    sum_rows_into(rows, &mut out).unwrap();
    assert_eq!(out, [6.0; 9]);
    let rows = RowBatch::strided(&[1.0, 2.0, 3.0], 3, 9, 1, 0).unwrap();
    sum_squares_rows_into(rows, &mut out[..3]).unwrap();
    assert_eq!(out[..3], [9.0, 36.0, 81.0]);
}

#[test]
fn complex_pair_arrays_need_no_unsafe_cast_or_packing() {
    let pairs = [[3.0, 4.0], [0.0, 0.0], [5.0, 12.0], [0.0, 0.0]];
    let flat = pairs.as_flattened();
    let re = RowBatch::strided(flat, 2, 2, 4, 2).unwrap();
    let im = RowBatch::strided(&flat[1..], 2, 2, 4, 2).unwrap();
    let mut out = [0.0; 2];
    complex_energy_rows_into(re, im, &mut out).unwrap();
    assert_eq!(out, [25.0, 169.0]);
}

#[test]
fn mixed_nan_rows_preserve_original_operand_precedence() {
    let a = f64::from_bits(0xfff0_0000_0000_0042);
    let b = f64::from_bits(0x7ff8_0000_0000_1234);
    let data = [
        a,
        1.0,
        b,
        1.0,
        b,
        a,
        1.0,
        2.0,
        3.0,
        f64::INFINITY,
        f64::NEG_INFINITY,
        0.0,
        -0.0,
        -0.0,
        -0.0,
    ];
    let rows = RowBatch::row_major(&data, 5, 3).unwrap();
    let mut out = [0.0; 5];
    sum_rows_into(rows, &mut out).unwrap();
    assert_bits(
        &out,
        &[a, b, 6.0, f64::from_bits(0x7ff8_0000_0000_0000), -0.0],
    );
    max_abs_rows_into(rows, &mut out).unwrap();
    assert_bits(&out, &[a, b, 3.0, f64::INFINITY, 0.0]);
    dot_rows_into(rows, &[b, 1.0, 1.0], &mut out).unwrap();
    assert_bits(&out, &[a, b, b, b, b]);
    let imaginary = [b, 1.0, 1.0];
    let im = RowBatch::strided(&imaginary, 5, 3, 0, 1).unwrap();
    complex_energy_rows_into(rows, im, &mut out).unwrap();
    assert_bits(&out, &[a, b, b, b, b]);
}
