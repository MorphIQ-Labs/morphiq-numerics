use super::*;
use std::vec;

#[test]
fn dense_block_boundaries_preserve_the_first_original_nan_per_output() {
    let real_nan = f64::from_bits(0xfff0_0000_0000_0123);
    let imaginary_nan = f64::from_bits(0x7ff8_0000_0000_0456);
    for earlier in [7, 8, 15, 16, 31, 32] {
        let mut x = [0.0; 34];
        let mut y = [0.0; 34];
        // A created NaN comes first, but the payload comes from the first
        // original NaN, even when it is at a block boundary or in the tail.
        x[0] = f64::INFINITY;
        y[0] = f64::INFINITY;
        x[earlier + 1] = real_nan;
        y[earlier] = imaginary_nan;
        let out = distance_energy(&x, &y).unwrap();
        assert_eq!(out.squared_distance.to_bits(), imaginary_nan.to_bits());
        assert_eq!(out.reference_energy.to_bits(), imaginary_nan.to_bits());
        x[earlier] = real_nan;
        let out = distance_energy(&x, &y).unwrap();
        assert_eq!(out.squared_distance.to_bits(), real_nan.to_bits());
        assert_eq!(out.reference_energy.to_bits(), imaginary_nan.to_bits());
    }
}

#[test]
fn row_nan_scans_ignore_padding_and_preserve_component_precedence() {
    let real_nan = f64::from_bits(0xfff0_0000_0000_0123);
    let imaginary_nan = f64::from_bits(0x7ff8_0000_0000_0456);
    let poison = f64::from_bits(0x7ff0_0000_0000_0789);
    for columns in [8, 31, 32, 33, 65] {
        for (rs, is) in [(1, 1), (1, 2), (2, 1), (3, 2)] {
            let re_step = columns * rs + 5;
            let im_step = columns * is + 7;
            let mut re = vec![poison; 2 * re_step + (columns - 1) * rs + 1];
            let mut im = vec![poison; 2 * im_step + (columns - 1) * is + 1];
            for row in 0..3 {
                for column in 0..columns {
                    re[row * re_step + column * rs] = 2.0;
                    im[row * im_step + column * is] = 3.0;
                }
            }
            for at in [0, 7, 8, 15, 16, 31, 32, columns - 1] {
                if at >= columns {
                    continue;
                }
                let re_at = re_step + at * rs;
                let im_at = im_step + at * is;
                im[im_at] = imaginary_nan;
                for expected in [imaginary_nan, real_nan] {
                    let real = RowBatch::strided(&re, 3, columns, re_step, rs).unwrap();
                    let imaginary = RowBatch::strided(&im, 3, columns, im_step, is).unwrap();
                    let mut out = [0.0; 3];
                    complex_energy_rows_into(real, imaginary, &mut out).unwrap();
                    assert_eq!(out[0], (13 * columns) as f64);
                    assert_eq!(out[1].to_bits(), expected.to_bits());
                    assert_eq!(out[2], (13 * columns) as f64);
                    re[re_at] = real_nan;
                }
                re[re_at] = 2.0;
                im[im_at] = 3.0;
            }
        }
    }
}

#[test]
fn borrowed_pairs_keep_exact_targets_and_every_original_nan_position() {
    assert_eq!(complex_energy(&[]).to_bits(), 0);
    assert_eq!(complex_energy(&[[-0.0, -0.0]]).to_bits(), 0);
    let witness = grouped_witness().map(|value| [value, 0.0]);
    assert_eq!(complex_energy(&witness).to_bits(), 0x4350_0000_0000_0001);
    for n in (1_usize..=97).chain([4095, 4096, 4097]) {
        let mut pairs: std::vec::Vec<_> = (0..n)
            .map(|i| [(i % 7 + 1) as f64, (i % 5 + 1) as f64])
            .collect();
        let exact = (0..n)
            .map(|i| ((i % 7 + 1).pow(2) + (i % 5 + 1).pow(2)) as f64)
            .sum::<f64>();
        assert_eq!(complex_energy(&pairs).to_bits(), exact.to_bits());
        for at in [0, n / 2, n - 1] {
            let old = pairs[at];
            pairs[at] = [f64::from_bits(0xfff0_0000_0000_0123), f64::NAN];
            assert_eq!(complex_energy(&pairs).to_bits(), 0xfff0_0000_0000_0123);
            pairs[at] = [old[0], f64::from_bits(0x7ff0_0000_0000_0456)];
            assert_eq!(complex_energy(&pairs).to_bits(), 0x7ff0_0000_0000_0456);
            pairs[at] = [f64::MAX, old[1]];
            assert_eq!(complex_energy(&pairs), f64::INFINITY);
            pairs[at] = old;
        }
    }
}

#[test]
fn single_split_nan_uses_the_first_column_then_the_real_payload() {
    let real_nan = f64::from_bits(0xfff0_0000_0000_0123);
    let imaginary_nan = f64::from_bits(0x7ff0_0000_0000_0456);
    for n in 1..=35 {
        for at in 0..n {
            let mut re = [f64::INFINITY; 36];
            let mut im = [1.0; 36];
            im[at] = imaginary_nan;
            re[at + 1] = real_nan;
            for expected in [imaginary_nan, real_nan] {
                let mut out = [0.0];
                complex_energy_rows_into(
                    RowBatch::row_major(&re[..n], 1, n).unwrap(),
                    RowBatch::row_major(&im[..n], 1, n).unwrap(),
                    &mut out,
                )
                .unwrap();
                assert_eq!(out[0].to_bits(), expected.to_bits(), "n={n}, at={at}");
                re[at] = real_nan;
            }
        }
    }
}

#[test]
fn scaled_block_overflow_replays_finite_original_squares() {
    let mut re = [0.0; 32];
    re[0] = f64::from_bits((1023 - 537) << 52);
    re[31] = f64::from_bits((1023 + 500) << 52);
    let im = [0.0; 32];
    // The large square is 2^1000. Scaling by 2^52 would overflow.
    let expected = f64::from_bits((1023 + 1000) << 52);
    let mut out = [0.0];
    complex_energy_rows_into(
        RowBatch::row_major(&re, 1, 32).unwrap(),
        RowBatch::row_major(&im, 1, 32).unwrap(),
        &mut out,
    )
    .unwrap();
    assert_eq!(out[0].to_bits(), expected.to_bits());
    assert_eq!(
        complex_energy(&re.map(|x| [x, 0.0])).to_bits(),
        expected.to_bits()
    );
}

#[test]
fn single_contiguous_row_rounds_each_tiny_square_before_adding() {
    // (2^-537)^2 is one minimum subnormal. Each (2^-538)^2 rounds
    // to zero, even though 32 such terms would sum exactly to eight units.
    let real = [f64::from_bits((1023 - 537) << 52); 32];
    let imag = [f64::from_bits((1023 - 538) << 52); 32];
    let mut out = [f64::NAN];
    complex_energy_rows_into(
        RowBatch::row_major(&real, 1, 32).unwrap(),
        RowBatch::row_major(&imag, 1, 32).unwrap(),
        &mut out,
    )
    .unwrap();
    assert_eq!(out[0].to_bits(), 32);
}

#[test]
fn single_contiguous_row_uses_only_its_original_components() {
    let real_nan = f64::from_bits(0xfff0_0000_0000_0123);
    let imaginary_nan = f64::from_bits(0x7ff8_0000_0000_0456);
    for n in [2, 31, 32, 33, 65] {
        let mut re = [real_nan; 66];
        let mut im = [imaginary_nan; 66];
        re[..n].fill(2.0);
        im[..n].fill(3.0);
        let evaluate = |re: &[f64], im: &[f64]| {
            // Independent row strides have no effect on row zero. Padding
            // beyond the logical columns contains NaNs and must be ignored.
            let re = RowBatch::strided(re, 1, n, usize::MAX, 1).unwrap();
            let im = RowBatch::strided(im, 1, n, 0, 1).unwrap();
            let mut out = [0.0];
            complex_energy_rows_into(re, im, &mut out).unwrap();
            out[0].to_bits()
        };
        assert_eq!(evaluate(&re, &im), ((13 * n) as f64).to_bits());
        im[0] = imaginary_nan;
        re[n - 1] = real_nan;
        assert_eq!(evaluate(&re, &im), imaginary_nan.to_bits());
        re[0] = real_nan;
        assert_eq!(evaluate(&re, &im), real_nan.to_bits());
        re[0] = f64::MAX;
        re[n - 1] = 2.0;
        im[0] = 3.0;
        assert_eq!(evaluate(&re, &im), f64::INFINITY.to_bits());
    }
}

#[cfg(feature = "simd")]
struct SinglePairProbe<'a, 'o> {
    pairs: &'a [f64],
    out: &'o mut f64,
}

#[cfg(feature = "simd")]
impl WithSimd for SinglePairProbe<'_, '_> {
    type Output = ();

    #[inline(always)]
    fn with<S: Simd>(self, s: S) {
        *self.out = SinglePair { pairs: self.pairs }.with(s);
    }
}

#[cfg(feature = "simd")]
#[test]
fn every_required_backend_executes_the_fast_complex_graph() {
    // Reuse the existing fail-closed backend guard, including SDE's required
    // AVX512/AVX2/SSE2/scalar list; dispatching only to the widest is not enough.
    let backends = crate::lanes::tests::backends();
    let mut state = 0x0378_0032_0011_0001_u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        f64::from_bits(
            (state & ((1 << 63) | ((1 << 52) - 1))) | ((973 + (state >> 52) % 100) << 52),
        )
    };
    for columns in (0..=97).chain([4095, 4096, 4097]) {
        for rows in [1, 3, 8, 9] {
            let mut re: std::vec::Vec<_> = (0..rows * columns).map(|_| next()).collect();
            let mut im: std::vec::Vec<_> = (0..rows * columns).map(|_| next()).collect();
            if columns != 0 && rows > 1 {
                re[columns] = f64::MAX;
                let last = rows * columns - 1;
                re[last] = f64::from_bits(0xfff0_0000_0000_0123);
                im[last] = f64::from_bits(0x7ff8_0000_0000_0456);
            }
            let pairs: std::vec::Vec<_> = re.iter().zip(&im).flat_map(|(&a, &b)| [a, b]).collect();
            let pair_im = if pairs.is_empty() {
                &pairs[..]
            } else {
                &pairs[1..]
            };
            let mut col_re = vec![0.0; re.len()];
            let mut col_im = vec![0.0; im.len()];
            for c in 0..columns {
                for r in 0..rows {
                    col_re[c * rows + r] = re[r * columns + c];
                    col_im[c * rows + r] = im[r * columns + c];
                }
            }
            for (real, imaginary) in [
                (
                    RowBatch::row_major(&re, rows, columns).unwrap(),
                    RowBatch::row_major(&im, rows, columns).unwrap(),
                ),
                (
                    RowBatch::strided(&pairs, rows, columns, 2 * columns, 2).unwrap(),
                    RowBatch::strided(pair_im, rows, columns, 2 * columns, 2).unwrap(),
                ),
                (
                    RowBatch::column_major(&col_re, rows, columns).unwrap(),
                    RowBatch::column_major(&col_im, rows, columns).unwrap(),
                ),
            ] {
                let mut expected = vec![0.0; rows];
                ComplexRows {
                    real: &real,
                    imaginary: &imaginary,
                    out: &mut expected,
                }
                .with(morphiq_numerics_arch::Scalar::new());
                for backend in &backends {
                    let mut actual = vec![0.0; rows];
                    if rows == 1
                        && let Some(pairs) = real.native_pair_row(imaginary, 0)
                    {
                        backend.vectorize(SinglePairProbe {
                            pairs,
                            out: &mut actual[0],
                        });
                    } else if let Some(pairs) = real.native_pair_rows(imaginary) {
                        backend.vectorize(PairRows {
                            pairs,
                            out: &mut actual,
                        });
                    } else if let Some((real, imaginary)) =
                        real.column_major_rows().zip(imaginary.column_major_rows())
                    {
                        if columns > PARTIALS + 1 {
                            backend.vectorize(ColumnRows::<true> {
                                real,
                                imaginary,
                                out: &mut actual,
                            });
                        } else {
                            backend.vectorize(ColumnRows::<false> {
                                real,
                                imaginary,
                                out: &mut actual,
                            });
                        }
                    } else {
                        backend.vectorize(ComplexRows {
                            real: &real,
                            imaginary: &imaginary,
                            out: &mut actual,
                        });
                    }
                    for (a, e) in actual.iter().zip(&expected) {
                        assert_eq!(
                            a.to_bits(),
                            e.to_bits(),
                            "{}: {rows}x{columns}",
                            backend.name()
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn single_pair_row_ignores_row_steps_but_keeps_full_extent_and_projection() {
    for columns in (1_usize..=97).chain([4095, 4096, 4097]) {
        let mut pairs: std::vec::Vec<_> = (0..columns)
            .flat_map(|c| [(c % 7 + 1) as f64, (c % 5 + 1) as f64])
            .collect();
        for exceptional in [
            None,
            Some(f64::MAX),
            Some(f64::from_bits(0xfff0_0000_0000_0123)),
        ] {
            if let Some(value) = exceptional {
                pairs[2 * (columns - 1)] = value;
            }
            let expected = if let Some(value) = exceptional {
                if value.is_nan() { value } else { f64::INFINITY }
            } else {
                (0..columns)
                    .map(|c| ((c % 7 + 1).pow(2) + (c % 5 + 1).pow(2)) as f64)
                    .sum::<f64>()
            };
            for (rs, is) in [(0, usize::MAX), (usize::MAX, 0), (7, 13)] {
                let re = RowBatch::strided(&pairs, 1, columns, rs, 2).unwrap();
                let im = RowBatch::strided(&pairs[1..], 1, columns, is, 2).unwrap();
                assert!(
                    re.native_pair_row(im, 0)
                        .unwrap()
                        .iter()
                        .zip(&pairs)
                        .all(|(a, b)| a.to_bits() == b.to_bits())
                );
                let mut out = [0.0];
                complex_energy_rows_into(re, im, &mut out).unwrap();
                assert_eq!(out[0].to_bits(), expected.to_bits());
                let re_min =
                    RowBatch::strided(&pairs[..pairs.len() - 1], 1, columns, rs, 2).unwrap();
                assert!(re_min.native_pair_row(im, 0).is_none());
                complex_energy_rows_into(re_min, im, &mut out).unwrap();
                assert_eq!(out[0].to_bits(), expected.to_bits());
            }
            let re = RowBatch::strided(&pairs, 3, columns, 0, 2).unwrap();
            let im = RowBatch::strided(&pairs[1..], 3, columns, 0, 2).unwrap();
            let mut out = [0.0; 3];
            complex_energy_rows_into(re, im, &mut out).unwrap();
            assert!(out.iter().all(|v| v.to_bits() == expected.to_bits()));
        }
    }
}

#[test]
fn whole_pair_capability_checks_every_row_and_original_partner_extent() {
    let data: std::vec::Vec<_> = (1..=128).map(f64::from).collect();
    for columns in 1..=8 {
        for stride in [0, 1, 2, 7, 16] {
            let rows = 4;
            let end = (rows - 1) * stride + 2 * columns;
            let re = RowBatch::strided(&data[..end], rows, columns, stride, 2).unwrap();
            let im = RowBatch::strided(&data[1..end], rows, columns, stride, 2).unwrap();
            let pairs = re.native_pair_rows(im).unwrap();
            for row in 0..rows {
                for column in 0..columns {
                    assert_eq!(pairs.row(row)[2 * column], re.value(row, column));
                    assert_eq!(pairs.row(row)[2 * column + 1], im.value(row, column));
                }
            }
            let minimal = RowBatch::strided(&data[..end - 1], rows, columns, stride, 2).unwrap();
            assert!(minimal.native_pair_rows(im).is_none());
            let shifted = RowBatch::strided(&data[2..], rows, columns, stride, 2).unwrap();
            assert!(re.native_pair_rows(shifted).is_none());
            let other_step = RowBatch::strided(&data[1..], rows, columns, stride + 1, 2).unwrap();
            assert!(re.native_pair_rows(other_step).is_none());
        }
    }
    let empty = RowBatch::strided(&[], 0, usize::MAX, usize::MAX, 2).unwrap();
    assert!(empty.native_pair_rows(empty).is_none());
    let no_columns = RowBatch::strided(&[], usize::MAX, 0, usize::MAX, 2).unwrap();
    assert!(no_columns.native_pair_rows(no_columns).is_none());
}

#[test]
fn column_packets_keep_independent_origins_tails_and_exceptional_peers() {
    // Exact integer energies are independent witnesses; the separately rounded
    // midpoint pair and original NaN bits cover non-integer/exceptional results.
    for columns in (0..=34).chain([63, 64, 65]) {
        for rows in 0..=17 {
            let mut real = vec![17.0; 3 + rows * columns + 5];
            let mut imaginary = vec![19.0; 7 + rows * columns + 2];
            let mut expected = vec![0.0_f64; rows];
            for column in 0..columns {
                for row in 0..rows {
                    let re = (row + 1) as f64;
                    let im = (column + 1) as f64;
                    real[3 + column * rows + row] = re;
                    imaginary[7 + column * rows + row] = im;
                    expected[row] += re * re + im * im;
                }
            }
            if columns != 0 && rows >= 3 {
                real[3] = f64::from_bits(0xfff0_0000_0000_0123);
                imaginary[7] = f64::from_bits(0x7ff8_0000_0000_0456);
                expected[0] = real[3];
                real[4] = f64::MAX;
                expected[1] = f64::INFINITY;
            }
            let re = RowBatch::strided(&real[3..], rows, columns, 1, rows).unwrap();
            let im = RowBatch::strided(&imaginary[7..], rows, columns, 1, rows).unwrap();
            assert!(re.column_major_rows().is_some());
            assert!(im.column_major_rows().is_some());
            let mut out = vec![-1.0; rows];
            complex_energy_rows_into(re, im, &mut out).unwrap();
            for (row, (&a, &e)) in out.iter().zip(&expected).enumerate() {
                assert_eq!(a.to_bits(), e.to_bits(), "{rows}x{columns} row {row}");
            }
            let mut invalid = vec![-123.0; rows + 1];
            assert_eq!(
                complex_energy_rows_into(re, im, &mut invalid),
                Err(ReductionError::Shape)
            );
            assert!(invalid.iter().all(|&x| x == -123.0));
        }
    }
}

#[test]
fn column_packet_tail_updates_residue_zero_before_rounding_the_tree() {
    const ROWS: usize = 9;
    const COLS: usize = 33;
    let mut real = [0.0; ROWS * COLS];
    let imaginary = [0.0; ROWS * COLS];
    let large_root = f64::from_bits(0x41a0_0000_0000_0000); // 2^27
    let nan = 0xfff0_0000_0000_0123;
    for row in 0..ROWS {
        real[row] = 1.0;
        real[ROWS + row] = 1.0;
        real[2 * ROWS + row] = large_root;
        real[32 * ROWS + row] = 1.0;
    }
    real[32 * ROWS + 1] = f64::from_bits(nan);
    let mut out = [0.0; ROWS];
    complex_energy_rows_into(
        RowBatch::column_major(&real, ROWS, COLS).unwrap(),
        RowBatch::column_major(&imaginary, ROWS, COLS).unwrap(),
        &mut out,
    )
    .unwrap();
    // The left subtree adds 1+1+1 to 2^54 and rounds up. Adding the tail
    // after the merge would round down both times.
    for (row, result) in out.into_iter().enumerate() {
        let expected = if row == 1 { nan } else { 0x4350_0000_0000_0001 };
        assert_eq!(result.to_bits(), expected, "row {row}");
    }
}

#[test]
fn short_row_tail_updates_only_residue_zero_before_the_merge() {
    let mut terms = [0.0; 33];
    let zero = [0.0; 33];
    terms[0] = 1.0;
    terms[1] = 1.0;
    terms[2] = f64::from_bits(0x41a0_0000_0000_0000); // 2^27
    terms[32] = 1.0;
    let expected = 0x4350_0000_0000_0001; // 2^54 + 4
    let distance = distance_energy(&zero, &terms).unwrap();
    assert_eq!(distance.squared_distance.to_bits(), expected);
    assert_eq!(distance.reference_energy.to_bits(), expected);
    let re = RowBatch::row_major(&terms, 1, 33).unwrap();
    let im = RowBatch::row_major(&zero, 1, 33).unwrap();
    let mut out = [0.0];
    complex_energy_rows_into(re, im, &mut out).unwrap();
    assert_eq!(out[0].to_bits(), expected);
    let pairs: [[f64; 2]; 33] = terms.map(|v| [v, 0.0]);
    assert_eq!(complex_energy(&pairs).to_bits(), expected);
}

#[test]
fn generic_logical_lookup_covers_independent_strides_and_every_tail() {
    let padding = f64::from_bits(0xfff0_0000_0000_0bad);
    for columns in 0..=97 {
        for rs in [0, 1, 2, 3, 8, 13] {
            for is in [0, 1, 2, 5, 8, 11] {
                let span = |stride| {
                    if columns == 0 {
                        0
                    } else {
                        (columns - 1) * stride + 1
                    }
                };
                let mut re = vec![padding; 2 + span(rs)];
                let mut im = vec![padding; 3 + span(is)];
                for c in 0..columns {
                    re[2 + c * rs] = if rs == 0 { 2.0 } else { c as f64 + 1.0 };
                    im[3 + c * is] = if is == 0 { 3.0 } else { c as f64 - 2.0 };
                }
                let real = RowBatch::strided(&re[2..], 1, columns, 0, rs).unwrap();
                let imaginary = RowBatch::strided(&im[3..], 1, columns, 0, is).unwrap();
                let n = columns as i64;
                let re_exact = if rs == 0 {
                    4 * n
                } else {
                    n * (n + 1) * (2 * n + 1) / 6
                };
                let im_exact = if is == 0 {
                    9 * n
                } else {
                    n * (n - 1) * (2 * n - 1) / 6 - 2 * n * (n - 1) + 4 * n
                };
                let expected = ((re_exact + im_exact) as f64).to_bits();
                assert_eq!(complex_core(real, imaginary, 0).to_bits(), expected);
                let mut out = [0.0];
                complex_energy_rows_into(real, imaginary, &mut out).unwrap();
                assert_eq!(out[0].to_bits(), expected, "{columns}/{rs}/{is}");
            }
        }
    }
}

#[test]
fn generic_lookup_retains_rounding_and_row_local_nan_ownership() {
    let values = grouped_witness();
    for stride in [3, 8, 13] {
        let mut data = vec![f64::from_bits(0x7ff0_0000_0000_0bad); 2 + 33 * stride + 1];
        for (c, &value) in values.iter().enumerate() {
            data[2 + c * stride] = value;
        }
        let real = RowBatch::strided(&data[2..], 1, 34, 0, stride).unwrap();
        let imaginary = RowBatch::strided(&[0.0], 1, 34, 0, 0).unwrap();
        let mut out = [0.0];
        complex_energy_rows_into(real, imaginary, &mut out).unwrap();
        assert_eq!(out[0].to_bits(), 0x4350_0000_0000_0001);
    }
    for columns in 1..=65 {
        let rows = 5;
        let mut real = vec![0.0; rows * columns];
        let mut imaginary = vec![0.0; rows * columns];
        for c in 0..columns {
            for r in 0..rows {
                real[c * rows + r] = r as f64 + 1.0;
                imaginary[c * rows + r] = c as f64;
            }
        }
        real[(columns - 1) * rows + 2] = f64::from_bits(0xfff0_0000_0000_0789);
        imaginary[(columns - 1) * rows + 2] = f64::from_bits(0x7ff8_0000_0000_0123);
        let mut out = vec![0.0; rows];
        complex_energy_rows_into(
            RowBatch::column_major(&real, rows, columns).unwrap(),
            RowBatch::column_major(&imaginary, rows, columns).unwrap(),
            &mut out,
        )
        .unwrap();
        for (r, value) in out.into_iter().enumerate() {
            let n = columns as u64;
            if r == 2 {
                assert_eq!(value.to_bits(), 0xfff0_0000_0000_0789);
            } else {
                let expected = (n * (r as u64 + 1).pow(2) + n * (n - 1) * (2 * n - 1) / 6) as f64;
                assert_eq!(value.to_bits(), expected.to_bits());
            }
        }
    }
}

#[test]
fn constructor_family_keeps_empty_overflow_and_layout_contracts() {
    let values = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0];
    for make in [RowBatch::row_major, RowBatch::column_major] {
        assert!(make(&values[..5], 2, 3).is_err());
        assert!(make(&values, 1, 5).is_err());
        assert!(make(&[], usize::MAX, 2).is_err());
        assert!(make(&[], 2, usize::MAX).is_err());
        for (rows, columns) in [(0, usize::MAX), (usize::MAX, 0), (0, 0)] {
            let view = make(&[], rows, columns).unwrap();
            assert_eq!((view.rows(), view.columns()), (rows, columns));
        }
    }
    let imaginary = RowBatch::strided(&[0.0], 2, 3, 0, 0).unwrap();
    for (real, expected) in [
        (RowBatch::row_major(&values, 2, 3).unwrap(), [14.0, 77.0]),
        (RowBatch::column_major(&values, 2, 3).unwrap(), [35.0, 56.0]),
    ] {
        let mut out = [0.0; 2];
        complex_energy_rows_into(real, imaginary, &mut out).unwrap();
        assert_eq!(out.map(f64::to_bits), expected.map(f64::to_bits));
    }
}

#[test]
fn native_pairs_require_the_complete_real_owned_span() {
    let storage: std::vec::Vec<_> = (0..130).map(|i| i as f64).collect();
    let real = RowBatch::strided(&storage[1..], 2, 32, 64, 2).unwrap();
    let imaginary = RowBatch::strided(&storage[2..], 2, 32, 64, 2).unwrap();
    for row in 0..2 {
        let pairs = real.native_pair_row(imaginary, row).unwrap();
        assert_eq!(pairs.len(), 64);
        assert!(core::ptr::eq(
            pairs.as_ptr(),
            storage[1 + row * 64..].as_ptr()
        ));
    }
    assert!(real.native_pair_row(imaginary, 2).is_none());
    assert!(real.native_pair_row(imaginary, usize::MAX).is_none());
    assert!(imaginary.native_pair_row(real, 0).is_none());
    let minimal = RowBatch::strided(&storage[1..64], 1, 32, 0, 2).unwrap();
    let im = RowBatch::strided(&storage[2..65], 1, 32, 0, 2).unwrap();
    assert!(minimal.native_pair_row(im, 0).is_none());
    let full = RowBatch::strided(&storage[1..65], 1, 32, 0, 2).unwrap();
    assert!(full.native_pair_row(im, 0).is_some());
    let separate = storage.clone();
    let independent = RowBatch::strided(&separate[2..65], 1, 32, 0, 2).unwrap();
    assert!(full.native_pair_row(independent, 0).is_none());
    let broadcast = RowBatch::strided(&storage[1..65], 3, 32, 0, 2).unwrap();
    let same_rows = RowBatch::strided(&storage[2..65], 3, 32, 0, 2).unwrap();
    assert!(broadcast.native_pair_row(same_rows, 2).is_some());
    let differing_rows = RowBatch::strided(&storage[2..], 3, 32, 1, 2).unwrap();
    assert!(broadcast.native_pair_row(differing_rows, 0).is_some());
    assert!(broadcast.native_pair_row(differing_rows, 1).is_none());
    let broadcast_component = RowBatch::strided(&storage[2..3], 1, 32, 0, 0).unwrap();
    assert!(full.native_pair_row(broadcast_component, 0).is_none());
    let empty = RowBatch::strided(&[], 2, 0, usize::MAX, 2).unwrap();
    assert!(empty.native_pair_row(empty, 0).is_none());
    let empty = RowBatch::strided(&[], usize::MAX, 0, usize::MAX, 2).unwrap();
    assert!(empty.native_pair_row(empty, usize::MAX - 1).is_none());
    let repeated = RowBatch::strided(&storage[..2], usize::MAX, 1, 0, 2).unwrap();
    let repeated_im = RowBatch::strided(&storage[1..2], usize::MAX, 1, 0, 2).unwrap();
    assert_eq!(
        repeated.native_pair_row(repeated_im, usize::MAX - 1),
        Some(&storage[..2])
    );
    assert!(RowBatch::strided(&storage[..2], 2, 1, usize::MAX, 2).is_err());
}

#[test]
fn native_pair_nan_and_overflow_ownership_covers_every_tail() {
    for n in 1..=97 {
        let mut pairs = vec![-0.0; 2 * n];
        let result = |pairs: &[f64]| {
            let real = RowBatch::strided(pairs, 1, n, 0, 2).unwrap();
            let imaginary = RowBatch::strided(&pairs[1..], 1, n, 0, 2).unwrap();
            let mut out = [1.0];
            complex_energy_rows_into(real, imaginary, &mut out).unwrap();
            out[0].to_bits()
        };
        assert_eq!(result(&pairs), 0);
        pairs[0] = f64::MAX;
        assert_eq!(result(&pairs), f64::INFINITY.to_bits());
        pairs[0] = 0.0;
        for column in 0..n {
            pairs[2 * column] = f64::from_bits(0xfff0_0000_0000_0123);
            pairs[2 * column + 1] = f64::from_bits(0x7ff8_0000_0000_0456);
            assert_eq!(result(&pairs), 0xfff0_0000_0000_0123);
            if column > 0 {
                pairs[2 * column - 1] = f64::from_bits(0x7ff0_0000_0000_0789);
                assert_eq!(result(&pairs), 0x7ff0_0000_0000_0789);
                pairs[2 * column - 1] = 0.0;
            }
            pairs[2 * column] = 0.0;
            pairs[2 * column + 1] = 0.0;
        }
    }
}

#[test]
fn lane_execution_preserves_scalar_bits_and_exact_span_tails() {
    // Backend correspondence, separate from the external accuracy oracle.
    // Widely separated magnitudes expose reassociation and tail routing.
    let mut state = 0x0378_0032_0050_0001_u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        f64::from_bits(
            (state & ((1_u64 << 63) | ((1_u64 << 52) - 1))) | ((800 + (state >> 52) % 400) << 52),
        )
    };
    for n in (1..=257).chain([1023, 1024, 1025, 4095, 4096, 4097]) {
        let re: std::vec::Vec<_> = (0..n).map(|_| next()).collect();
        let im: std::vec::Vec<_> = (0..n).map(|_| next()).collect();
        let mut pairs = vec![f64::NAN];
        pairs.extend(re.iter().zip(&im).flat_map(|(&a, &b)| [a, b]));
        let split_re = RowBatch::row_major(&re, 1, n).unwrap();
        let split_im = RowBatch::row_major(&im, 1, n).unwrap();
        let mut expected = [0.0];
        ComplexRows {
            real: &split_re,
            imaginary: &split_im,
            out: &mut expected,
        }
        .with(morphiq_numerics_arch::Scalar::new());
        for (real, imaginary) in [
            (split_re, split_im),
            (
                RowBatch::strided(&pairs[1..], 1, n, 0, 2).unwrap(),
                RowBatch::strided(&pairs[2..], 1, n, 0, 2).unwrap(),
            ),
            (
                RowBatch::strided(&pairs[1..2 * n], 1, n, 0, 2).unwrap(),
                RowBatch::strided(&pairs[2..], 1, n, 0, 2).unwrap(),
            ),
        ] {
            let mut actual = [0.0];
            complex_energy_rows_into(real, imaginary, &mut actual).unwrap();
            assert_eq!(actual[0].to_bits(), expected[0].to_bits(), "length {n}");
        }
    }
}

fn grouped_witness() -> [f64; 34] {
    // Exact target: 2^54 + 3. Residues 0/1 first merge to 3; the
    // adjacent tree then rounds 2^54 + 3 to 2^54 + 4. Ordered or
    // sixteen-residue accumulation loses the three units instead.
    let mut values = [0.0; 34];
    values[0] = 1.0;
    values[16] = f64::from_bits(0x41a0_0000_0000_0000); // 2^27
    values[32] = 1.0;
    values[33] = 1.0;
    values
}

#[test]
fn length_certificate_uses_the_strict_depth_premise() {
    let admitted_by_depth = |n: usize| {
        let n = n as u128;
        let updates = n / 32 + u128::from(!n.is_multiple_of(32));
        updates + 7 < 1_u128 << 53
    };
    for n in [0, 1, 31, 32, 33, usize::MAX] {
        assert_eq!(supported_length(n), admitted_by_depth(n));
    }
    // Derived from ceil(n/32)+7 < 2^53, without allocating any input.
    if let Ok(endpoint) = usize::try_from((1_u128 << 58) - 256) {
        for n in [endpoint - 1, endpoint, endpoint + 1] {
            assert_eq!(supported_length(n), admitted_by_depth(n));
        }
        assert!(supported_length(endpoint));
        assert!(!supported_length(endpoint + 1));
    } else {
        // Every representable length on narrower usize targets satisfies it.
        assert!(admitted_by_depth(usize::MAX));
        assert!(supported_length(usize::MAX));
    }
}

#[test]
fn every_distance_tail_matches_exact_polynomial_targets() {
    for n in (0..=33).chain(64..96) {
        let x: std::vec::Vec<_> = (0..n).map(|i| (2 * i + 1) as f64).collect();
        let y: std::vec::Vec<_> = (0..n).map(|i| i as f64 - 3.0).collect();
        let count = n as i64;
        let sum_i = count * (count - 1) / 2;
        let sum_i2 = count * (count - 1) * (2 * count - 1) / 6;
        // delta=i+4 and y=i-3; all terms and totals are exact small integers.
        let d = (sum_i2 + 8 * sum_i + 16 * count) as f64;
        let e = (sum_i2 - 6 * sum_i + 9 * count) as f64;
        for result in [distance_core(&x, &y), distance_energy(&x, &y).unwrap()] {
            assert_eq!(result.squared_distance.to_bits(), d.to_bits());
            assert_eq!(result.reference_energy.to_bits(), e.to_bits());
        }
    }
}

#[test]
fn short_native_pairs_keep_the_last_subtree_and_ignore_neighbors() {
    // At 2^54 the spacing is four. Three unit leaves in a separate
    // eight-column subtree round up together; a left fold loses all three.
    for start in [8, 16, 24] {
        let mut pairs = [[-0.0, 0.0]; 32];
        pairs[0][0] = 134_217_728.0;
        pairs[start..start + 3].fill([0.0, 1.0]);
        for n in start..start + 8 {
            let mut storage = pairs;
            storage[n] = [f64::NAN, f64::INFINITY];
            let expected = 0x4350_0000_0000_0000 + u64::from(n >= start + 3);
            assert_eq!(complex_energy(&storage[..n]).to_bits(), expected, "n={n}");
        }
    }
}

#[test]
fn long_distance_rounds_squares_before_residue_updates() {
    // (1 + 3*2^-28)^2 rounds up by 7*2^-56; (1 + 2^-27)^2 rounds
    // down by 4*2^-56. Their rounded sum is a midpoint above an even
    // significand. Fusing the second square with the update rounds up.
    for n in [34, 63, 64, 65, 96] {
        for lane in 0..(n - 32).min(32) {
            let mut y = [0.0; 96];
            y[lane] = f64::from_bits(0x3ff0_0000_0300_0000);
            y[lane + 32] = f64::from_bits(0x3ff0_0000_0200_0000);
            let result = distance_energy(&[0.0; 96][..n], &y[..n]).unwrap();
            assert_eq!(result.squared_distance.to_bits(), 0x4000_0000_0500_0000);
            assert_eq!(result.reference_energy.to_bits(), 0x4000_0000_0500_0000);
        }
    }
}

#[test]
fn long_distance_rows_keep_each_residue_in_index_order() {
    // The documented graph, written out independently of the kernel's passes:
    // term i enters partial i mod 32 in index order, then adjacent partials
    // merge in five levels. Widely separated magnitudes make every rounding
    // order-sensitive, including full blocks, both residue halves and tails.
    fn graph(terms: impl Iterator<Item = f64>) -> f64 {
        let mut partials = [0.0_f64; 32];
        let mut seeded = [false; 32];
        for (i, term) in terms.enumerate() {
            let r = i % 32;
            partials[r] = if seeded[r] { partials[r] + term } else { term };
            seeded[r] = true;
        }
        let mut width = 32;
        while width > 1 {
            width /= 2;
            for k in 0..width {
                partials[k] = partials[2 * k] + partials[2 * k + 1];
            }
        }
        partials[0]
    }
    let mut state = 0x0378_0034_0016_0002_u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        f64::from_bits(
            (state & ((1_u64 << 63) | ((1_u64 << 52) - 1))) | ((960 + (state >> 52) % 120) << 52),
        )
    };
    #[cfg(feature = "simd")]
    let backends = crate::lanes::tests::backends();
    for n in (34..=200).chain([1023, 1024, 1025, 4095, 4096, 4097]) {
        let x: std::vec::Vec<_> = (0..n).map(|_| next()).collect();
        let y: std::vec::Vec<_> = (0..n).map(|_| next()).collect();
        let d = graph(x.iter().zip(&y).map(|(&a, &b)| (a - b) * (a - b)));
        let e = graph(y.iter().map(|&b| b * b));
        for result in [distance_core(&x, &y), distance_energy(&x, &y).unwrap()] {
            assert_eq!(result.squared_distance.to_bits(), d.to_bits(), "length {n}");
            assert_eq!(result.reference_energy.to_bits(), e.to_bits(), "length {n}");
        }
        #[cfg(feature = "simd")]
        for backend in &backends {
            let pair = backend.vectorize(lanes::LongDistance { x: &x, y: &y });
            let name = backend.name();
            assert_eq!(pair.squared_distance.to_bits(), d.to_bits(), "{name} D {n}");
            assert_eq!(pair.reference_energy.to_bits(), e.to_bits(), "{name} E {n}");
        }
    }
}

#[test]
fn every_layout_keeps_each_residue_in_index_order() {
    // The same independent graph as for long distance rows, here for rows at
    // run-time strides, including zero, and for column-major row packets:
    // the first residue's revisit at 33 columns, long rows and their tails.
    fn graph(terms: impl Iterator<Item = f64>) -> f64 {
        let mut partials = [0.0_f64; 32];
        let mut seeded = [false; 32];
        for (i, term) in terms.enumerate() {
            let r = i % 32;
            partials[r] = if seeded[r] { partials[r] + term } else { term };
            seeded[r] = true;
        }
        let mut width = 32;
        while width > 1 {
            width /= 2;
            for k in 0..width {
                partials[k] = partials[2 * k] + partials[2 * k + 1];
            }
        }
        partials[0]
    }
    // Magnitudes within a few binades keep every addition's rounding sensitive
    // to which partial a term enters and to the merge order.
    let mut state = 0x0378_0005_0003_0007_u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        f64::from_bits(
            (state & ((1_u64 << 63) | ((1_u64 << 52) - 1))) | ((1020 + (state >> 52) % 6) << 52),
        )
    };
    for columns in (1..=130).chain([257, 1023, 1025]) {
        for (rs, is) in [
            (2, 2),
            (1, 2),
            (2, 1),
            (2, 3),
            (3, 2),
            (0, 5),
            (7, 0),
            (5, 9),
        ] {
            let span = |stride: usize| (columns - 1) * stride + 1;
            let re: std::vec::Vec<_> = (0..span(rs)).map(|_| next()).collect();
            let im: std::vec::Vec<_> = (0..span(is)).map(|_| next()).collect();
            let expected = graph((0..columns).map(|c| {
                let (a, b) = (re[c * rs], im[c * is]);
                a * a + b * b
            }));
            let real = RowBatch::strided(&re, 1, columns, 0, rs).unwrap();
            let imaginary = RowBatch::strided(&im, 1, columns, 0, is).unwrap();
            let mut out = [0.0];
            complex_energy_rows_into(real, imaginary, &mut out).unwrap();
            assert_eq!(out[0].to_bits(), expected.to_bits(), "{columns}/{rs}/{is}");
        }
        // Contiguous split rows and native pairs take the lane kernels.
        let re: std::vec::Vec<_> = (0..columns).map(|_| next()).collect();
        let im: std::vec::Vec<_> = (0..columns).map(|_| next()).collect();
        let expected = graph(re.iter().zip(&im).map(|(&a, &b)| a * a + b * b));
        let mut out = [0.0];
        complex_energy_rows_into(
            RowBatch::row_major(&re, 1, columns).unwrap(),
            RowBatch::row_major(&im, 1, columns).unwrap(),
            &mut out,
        )
        .unwrap();
        assert_eq!(out[0].to_bits(), expected.to_bits(), "split {columns}");
        let pairs: std::vec::Vec<[f64; 2]> = re.iter().zip(&im).map(|(&a, &b)| [a, b]).collect();
        assert_eq!(
            complex_energy(&pairs).to_bits(),
            expected.to_bits(),
            "pairs {columns}"
        );
        // Column-major packets: full and partial, short and long rows.
        for rows in [1, 2, 3, 4, 5, 7, 8, 9, 17] {
            let re: std::vec::Vec<_> = (0..rows * columns).map(|_| next()).collect();
            let im: std::vec::Vec<_> = (0..rows * columns).map(|_| next()).collect();
            let mut out = vec![0.0; rows];
            complex_energy_rows_into(
                RowBatch::column_major(&re, rows, columns).unwrap(),
                RowBatch::column_major(&im, rows, columns).unwrap(),
                &mut out,
            )
            .unwrap();
            for (r, value) in out.into_iter().enumerate() {
                let expected = graph((0..columns).map(|c| {
                    let (a, b) = (re[c * rows + r], im[c * rows + r]);
                    a * a + b * b
                }));
                assert_eq!(value.to_bits(), expected.to_bits(), "{columns}x{rows}/{r}");
            }
        }
    }
}

#[test]
fn tiny_components_keep_the_unscaled_graph_bits() {
    #[cfg(feature = "simd")]
    struct Probe<'a> {
        re: &'a [f64],
        im: &'a [f64],
        pairs: &'a [[f64; 2]],
        expected: [f64; 3],
    }

    #[cfg(feature = "simd")]
    impl WithSimd for Probe<'_> {
        type Output = ();

        #[inline(always)]
        fn with<S: Simd>(self, s: S) {
            let [c, d, e] = self.expected;
            if c.is_finite() {
                let split = SingleSplit {
                    re: self.re,
                    im: self.im,
                }
                .with(s);
                let pairs = SinglePair {
                    pairs: self.pairs.as_flattened(),
                }
                .with(s);
                assert_eq!(split.to_bits(), c.to_bits(), "{} split", S::NAME);
                assert_eq!(pairs.to_bits(), c.to_bits(), "{} pairs", S::NAME);
            }
            let pair = if self.re.len() <= 33 {
                lanes::ShortDistance {
                    x: self.re,
                    y: self.im,
                }
                .with(s)
            } else {
                lanes::LongDistance {
                    x: self.re,
                    y: self.im,
                }
                .with(s)
            };
            if d.is_finite() {
                assert_eq!(
                    pair.squared_distance.to_bits(),
                    d.to_bits(),
                    "{} D",
                    S::NAME
                );
            }
            if e.is_finite() {
                assert_eq!(
                    pair.reference_energy.to_bits(),
                    e.to_bits(),
                    "{} E",
                    S::NAME
                );
            }
            if S::FMA && self.re.len() >= 32 {
                let scaled = lanes::ScaledLongDistance {
                    x: self.re,
                    y: self.im,
                }
                .with(s);
                // A small nonnegative root bounds all its partial sums. Both
                // projections therefore fit after scaling and must be returned.
                if d <= 1.0 && e <= 1.0 {
                    assert!(scaled.is_some(), "{} small scaled root", S::NAME);
                }
                if let Some(pair) = scaled {
                    assert_eq!(
                        pair.squared_distance.to_bits(),
                        d.to_bits(),
                        "{} D",
                        S::NAME
                    );
                    assert_eq!(
                        pair.reference_energy.to_bits(),
                        e.to_bits(),
                        "{} E",
                        S::NAME
                    );
                }
            }
        }
    }

    #[cfg(feature = "simd")]
    let backends = crate::lanes::tests::backends();
    // Squares and sums below 2^-1022 round on the subnormal grid. Rows mix
    // components whose squares underflow, sit at the normal boundary, are
    // ordinary, are zero, or are large enough to overflow a scaled domain.
    fn graph(terms: impl Iterator<Item = f64>) -> f64 {
        let mut partials = [0.0_f64; 32];
        let mut seeded = [false; 32];
        for (i, term) in terms.enumerate() {
            let r = i % 32;
            partials[r] = if seeded[r] { partials[r] + term } else { term };
            seeded[r] = true;
        }
        let mut width = 32;
        while width > 1 {
            width /= 2;
            for k in 0..width {
                partials[k] = partials[2 * k] + partials[2 * k + 1];
            }
        }
        partials[0]
    }
    let mut state = 0x0378_0007_0011_0013_u64;
    let mut next = |kind: u64| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        let sign_mantissa = state & ((1_u64 << 63) | ((1_u64 << 52) - 1));
        let exponent = match kind {
            // Squares below, at and just above the normal boundary.
            0 => 470 + (state >> 52) % 60,
            // Squares whose sums stay subnormal: every rounding is visible.
            4 => 483 + (state >> 52) % 18,
            // Squares on both sides of 2^-1022, near it.
            5 => 508 + (state >> 52) % 6,
            // Ordinary magnitudes.
            1 => 1000 + (state >> 52) % 40,
            // Squares that overflow 2^52 times their value but not their own.
            2 => 1023 + 487 + (state >> 52) % 24,
            // Subnormal components.
            _ => 0,
        };
        let value = f64::from_bits(sign_mantissa | (exponent << 52));
        if (state >> 40).is_multiple_of(17) {
            0.0
        } else {
            value
        }
    };
    // Whole rows, rows that turn tiny after several blocks, tiny rows with a
    // single ordinary, large or subnormal component, and ordinary rows.
    let shapes: [(u64, u64, usize); 10] = [
        (0, 0, 0),
        (4, 4, 0),
        (5, 5, 0),
        (1, 4, 70),
        (1, 0, 70),
        (0, 1, 40),
        (4, 1, 40),
        (0, 2, 90),
        (4, 3, 5),
        (1, 1, 0),
    ];
    for columns in (1..=70).chain([95, 96, 97, 257, 1025, 4096]) {
        for &(early, late, switch) in &shapes {
            let kind = |c: usize| {
                if early != late && c == switch {
                    late
                } else if c < switch || switch == 0 {
                    early
                } else if late == 4 {
                    4
                } else {
                    late.min(1)
                }
            };
            let re: std::vec::Vec<_> = (0..columns).map(|c| next(kind(c))).collect();
            let im: std::vec::Vec<_> = (0..columns).map(|c| next(kind(c))).collect();
            let pairs: std::vec::Vec<[f64; 2]> =
                re.iter().zip(&im).map(|(&a, &b)| [a, b]).collect();
            let expected = graph(re.iter().zip(&im).map(|(&a, &b)| a * a + b * b));
            let mut out = [0.0];
            complex_energy_rows_into(
                RowBatch::row_major(&re, 1, columns).unwrap(),
                RowBatch::row_major(&im, 1, columns).unwrap(),
                &mut out,
            )
            .unwrap();
            if expected.is_finite() {
                assert_eq!(
                    out[0].to_bits(),
                    expected.to_bits(),
                    "split {columns} {early}{late}"
                );
                assert_eq!(
                    complex_energy(&pairs).to_bits(),
                    expected.to_bits(),
                    "pairs {columns} {early}{late}"
                );
            }
            let d = graph(re.iter().zip(&im).map(|(&a, &b)| (a - b) * (a - b)));
            let e = graph(im.iter().map(|&b| b * b));
            #[cfg(feature = "simd")]
            for backend in &backends {
                backend.vectorize(Probe {
                    re: &re,
                    im: &im,
                    pairs: &pairs,
                    expected: [expected, d, e],
                });
            }
            let pair = distance_energy(&re, &im).unwrap();
            if d.is_finite() {
                assert_eq!(
                    pair.squared_distance.to_bits(),
                    d.to_bits(),
                    "distance {columns}"
                );
            }
            if e.is_finite() {
                assert_eq!(
                    pair.reference_energy.to_bits(),
                    e.to_bits(),
                    "energy {columns}"
                );
            }
        }
    }
}

#[test]
fn singleton_distance_preserves_independent_outputs_and_special_bits() {
    let smallest_square_root = f64::from_bits(0x1e60_0000_0000_0000); // 2^-537
    let tiny = f64::from_bits(0x1e50_0000_0000_0000); // 2^-538
    let x_nan = 0xfff0_0000_0000_0123;
    let y_nan = 0x7ff8_0000_0000_0456;
    let infinity = f64::INFINITY.to_bits();
    let cases = [
        (-0.0, 0.0, 0, 0),
        (0.0, -0.0, 0, 0),
        (0.0, smallest_square_root, 1, 1),
        (0.0, tiny, 0, 0),
        (f64::from_bits(x_nan), 2.0, x_nan, 4.0_f64.to_bits()),
        (1.0, f64::from_bits(y_nan), y_nan, y_nan),
        (f64::from_bits(x_nan), f64::from_bits(y_nan), x_nan, y_nan),
        (
            f64::INFINITY,
            f64::INFINITY,
            0x7ff8_0000_0000_0000,
            infinity,
        ),
        (f64::INFINITY, 2.0, infinity, 4.0_f64.to_bits()),
        (f64::MAX, f64::MAX, 0, infinity),
        (f64::MAX, -f64::MAX, infinity, infinity),
    ];
    for (x, y, distance, energy) in cases {
        let pair = distance_energy(&[x], &[y]).unwrap();
        assert_eq!(
            (
                pair.squared_distance.to_bits(),
                pair.reference_energy.to_bits()
            ),
            (distance, energy),
            "inputs ({:016x}, {:016x})",
            x.to_bits(),
            y.to_bits()
        );
    }
}

#[cfg(feature = "simd")]
#[test]
fn every_required_backend_preserves_short_distance_tree_rounding() {
    struct Probe<'a> {
        y: &'a [f64],
        expected: u64,
    }

    impl WithSimd for Probe<'_> {
        type Output = ();

        #[inline(always)]
        fn with<S: Simd>(self, s: S) {
            let zeros = [0.0; PARTIALS];
            let pair = lanes::ShortDistance {
                x: &zeros[..self.y.len()],
                y: self.y,
            }
            .with(s);
            assert_eq!(pair.squared_distance.to_bits(), self.expected);
            assert_eq!(pair.reference_energy.to_bits(), self.expected);
        }
    }

    let backends = crate::lanes::tests::backends();
    let mut y = [0.0; PARTIALS];
    // The left half is 2^54; the small terms in the right half sum exactly
    // before the root rounds. An ordered fold loses each of those terms.
    y[0] = f64::from_bits(0x41a0_0000_0000_0000); // 2^27
    y[16..19].fill(1.0);
    for n in 0..=PARTIALS {
        let expected = match n {
            0 => 0,
            1..=18 => 0x4350_0000_0000_0000,
            _ => 0x4350_0000_0000_0001,
        };
        for backend in &backends {
            backend.vectorize(Probe {
                y: &y[..n],
                expected,
            });
        }
    }
}

#[test]
fn tails_enter_logical_residues_before_the_balanced_merge() {
    let values = grouped_witness();
    let expected = 0x4350_0000_0000_0001; // 2^54 + 4
    let energy = distance_energy(&values, &values).unwrap();
    assert_eq!(energy.squared_distance.to_bits(), 0);
    assert_eq!(energy.reference_energy.to_bits(), expected);
    let distance = distance_energy(&values, &[0.0; 34]).unwrap();
    assert_eq!(distance.squared_distance.to_bits(), expected);
    let real = RowBatch::row_major(&values, 1, 34).unwrap();
    let imaginary = RowBatch::strided(&[0.0], 1, 34, 0, 0).unwrap();
    let mut out = [0.0];
    complex_energy_rows_into(real, imaginary, &mut out).unwrap();
    assert_eq!(out[0].to_bits(), expected);
}

#[test]
fn finite_reference_energy_is_not_downgraded_for_an_x_nan() {
    let mut y = vec![f64::from_bits(0x3e44_0000_0000_0000); 4096]; // 5*2^-29
    y[..16].fill(1.0);
    let mut x = y.clone();
    x[0] = f64::from_bits(0xfff0_0000_0000_007b);
    let actual = distance_energy(&x, &y).unwrap();
    assert_eq!(actual.squared_distance.to_bits(), 0xfff0_0000_0000_007b);
    assert_eq!(actual.reference_energy.to_bits(), 0x4030_0000_0000_0032);
    assert_eq!(
        crate::reduce::distance_energy(&x, &y)
            .unwrap()
            .reference_energy
            .to_bits(),
        0x4030_0000_0000_0000
    );
}

#[test]
fn finite_distance_is_not_downgraded_when_energy_overflows() {
    // Original-input dyadic witness, frozen before evaluation in #378:
    // y0=next_down(2^512), yi=2^484; x0=2^512, xi=next_up(2^484).
    // D terms are 2^918 then 4095 copies of 2^864.
    let mut x = vec![f64::from_bits(0x5e30_0000_0000_0001); 4096];
    let mut y = vec![f64::from_bits(0x5e30_0000_0000_0000); 4096];
    x[0] = f64::from_bits(0x5ff0_0000_0000_0000);
    y[0] = f64::from_bits(0x5fef_ffff_ffff_ffff);
    let raw = distance_core(&x, &y);
    assert_eq!(raw.reference_energy, f64::INFINITY);
    let actual = distance_energy(&x, &y).unwrap();
    assert_eq!(actual.squared_distance.to_bits(), 0x7950_0000_0000_03e0);
    assert_eq!(actual.reference_energy.to_bits(), 0x7fef_ffff_ffff_fffe);
    assert_eq!(
        crate::reduce::distance_energy(&x, &y)
            .unwrap()
            .squared_distance
            .to_bits(),
        0x7950_0000_0000_0000
    );
}

#[test]
fn every_tail_ignores_padding_and_preserves_original_nan_order() {
    let padding = f64::from_bits(0x7ff0_0000_0000_0abc);
    let first = f64::from_bits(0xfff0_0000_0000_0123);
    let later = f64::from_bits(0x7ff8_0000_0000_0456);
    for tail in 0..32 {
        let n = 32 + tail;
        let mut real = vec![padding; 2 * n];
        let mut imaginary = vec![padding; 3 * n];
        for column in 0..n {
            real[2 * column] = 1.0;
            imaginary[3 * column + 1] = 2.0;
        }
        let evaluate = |real: &[f64], imaginary: &[f64]| {
            let re = RowBatch::strided(real, 1, n, 2 * n, 2).unwrap();
            let im = RowBatch::strided(&imaginary[1..], 1, n, 3 * n, 3).unwrap();
            let mut out = [0.0];
            complex_energy_rows_into(re, im, &mut out).unwrap();
            out[0]
        };
        assert_eq!(evaluate(&real, &imaginary), 5.0 * n as f64);
        real[2 * (n - 1)] = first;
        imaginary[3 * (n - 1) + 1] = later;
        assert_eq!(evaluate(&real, &imaginary).to_bits(), first.to_bits());
        imaginary[1] = later;
        assert_eq!(evaluate(&real, &imaginary).to_bits(), later.to_bits());
    }
}

#[test]
fn unsupported_neighbor_does_not_change_a_certified_row() {
    let good = grouped_witness();
    let mut real = vec![0.0; 3 * good.len()];
    real[..good.len()].copy_from_slice(&good);
    real[good.len()] = f64::from_bits(0xfff0_0000_0000_0666);
    real[2 * good.len()..].copy_from_slice(&good);
    let re = RowBatch::row_major(&real, 3, good.len()).unwrap();
    let im = RowBatch::strided(&[0.0], 3, good.len(), 0, 0).unwrap();
    let mut out = [0.0; 3];
    complex_energy_rows_into(re, im, &mut out).unwrap();
    assert_eq!(
        out.map(f64::to_bits),
        [
            0x4350_0000_0000_0001,
            0xfff0_0000_0000_0666,
            0x4350_0000_0000_0001,
        ]
    );
}

#[test]
fn broadcast_and_overlapping_rows_keep_logical_values() {
    let real = [1.0, 2.0, 3.0, 4.0];
    let re = RowBatch::strided(&real, 2, 3, 1, 1).unwrap();
    let im = RowBatch::strided(&[-0.0], 2, 3, 0, 0).unwrap();
    let mut out = [0.0; 2];
    complex_energy_rows_into(re, im, &mut out).unwrap();
    assert_eq!(out, [14.0, 29.0]);
    let re = RowBatch::strided(&real, 3, 3, 0, 1).unwrap();
    let im = RowBatch::strided(&[4.0], 3, 3, 0, 0).unwrap();
    let mut out = [0.0; 3];
    complex_energy_rows_into(re, im, &mut out).unwrap();
    assert_eq!(out, [62.0; 3]);
}

#[test]
fn shape_errors_precede_all_output_writes() {
    assert_eq!(distance_energy(&[1.0], &[]), Err(ReductionError::Shape));
    let re = RowBatch::row_major(&[1.0, 2.0], 2, 1).unwrap();
    let im = RowBatch::row_major(&[3.0, 4.0], 1, 2).unwrap();
    let seed = f64::from_bits(0xfff0_0000_0000_0777);
    let mut out = [seed; 2];
    assert_eq!(
        complex_energy_rows_into(re, im, &mut out),
        Err(ReductionError::Shape)
    );
    assert_eq!(out.map(f64::to_bits), [seed.to_bits(); 2]);
    let mut short = [seed];
    assert_eq!(
        complex_energy_rows_into(re, re, &mut short),
        Err(ReductionError::Shape)
    );
    assert_eq!(short[0].to_bits(), seed.to_bits());
}

#[test]
fn minimal_storage_spans_cover_every_stride_pair_and_tail() {
    let padding = f64::from_bits(0xfff0_0000_0000_0abc);
    for n in 0..=96 {
        for rs in [0, 1, 2, 3, 7] {
            for is in [0, 1, 2, 3, 7] {
                let re_len = if n == 0 { 0 } else { (n - 1) * rs + 1 };
                let im_len = if n == 0 { 0 } else { (n - 1) * is + 1 };
                let mut re = vec![padding; re_len];
                let mut im = vec![padding; im_len];
                let mut exact = 0_i64;
                for i in 0..n {
                    let a = if rs == 0 { 2 } else { (i % 11) as i64 - 5 };
                    let b = if is == 0 { 3 } else { (i % 7) as i64 - 3 };
                    re[i * rs] = a as f64;
                    im[i * is] = b as f64;
                    exact += a * a + b * b;
                }
                let real = RowBatch::strided(&re, 3, n, 0, rs).unwrap();
                let imaginary = RowBatch::strided(&im, 3, n, 0, is).unwrap();
                let mut out = [padding; 3];
                complex_energy_rows_into(real, imaginary, &mut out).unwrap();
                assert_eq!(out.map(f64::to_bits), [(exact as f64).to_bits(); 3]);
            }
        }
    }
}

#[test]
fn storage_chunk_boundaries_preserve_the_rounding_witness() {
    let values = grouped_witness();
    let padding = f64::from_bits(0x7ff0_0000_0000_0abc);
    for rs in [1, 2, 3] {
        for is in [1, 2, 3] {
            let mut re = vec![padding; 3 + (values.len() - 1) * rs + 1];
            let mut im = vec![padding; 2 + (values.len() - 1) * is + 1];
            for (i, &v) in values.iter().enumerate() {
                re[3 + i * rs] = v;
                im[2 + i * is] = -0.0;
            }
            let real = RowBatch::strided(&re[3..], 1, values.len(), 0, rs).unwrap();
            let imaginary = RowBatch::strided(&im[2..], 1, values.len(), 0, is).unwrap();
            let mut out = [0.0];
            complex_energy_rows_into(real, imaginary, &mut out).unwrap();
            assert_eq!(out[0].to_bits(), 0x4350_0000_0000_0001);
        }
    }
}

#[test]
fn complete_logical_blocks_need_no_trailing_storage_partner() {
    fn check<const STRIDE: usize>() {
        for n in [
            0, 1, 31, 32, 33, 63, 64, 65, 95, 96, 97, 255, 256, 257, 4095, 4096, 4097,
        ] {
            let count = if n == 0 { 0 } else { (n - 1) * STRIDE + 1 };
            let mut allocation = vec![f64::from_bits(0xfff0_0000_0000_0abc); count + 3];
            let storage = &mut allocation[3..];
            for i in 0..n {
                storage[i * STRIDE] = (i + 1) as f64;
            }
            let (blocks, tail) = component_parts::<STRIDE>(storage, n);
            // This observes the helper the kernel actually consumes, not just
            // a numerically equivalent result from a residual-only route.
            assert_eq!(blocks.len(), n / PARTIALS);
            let mut logical = 0;
            for block in blocks {
                let mut in_block = 0;
                for &value in block.iter().step_by(STRIDE) {
                    logical += 1;
                    in_block += 1;
                    assert_eq!(value, logical as f64);
                }
                assert_eq!(in_block, PARTIALS);
            }
            let mut in_tail = 0;
            for &value in tail.iter().step_by(STRIDE) {
                logical += 1;
                in_tail += 1;
                assert_eq!(value, logical as f64);
            }
            assert_eq!(in_tail, n % PARTIALS);
            assert_eq!(logical, n);
            if n % PARTIALS == 0 {
                assert!(tail.is_empty());
            }
        }
    }
    check::<1>();
    check::<2>();
    check::<3>();
    check::<7>();
}

#[test]
fn every_initial_population_has_exact_polynomial_energies() {
    for n in 0..=96 {
        let x: std::vec::Vec<_> = (0..n).map(|i| i as f64 - 4.0).collect();
        let y: std::vec::Vec<_> = (0..n).map(|i| (2 * i + 1) as f64).collect();
        let count = n as i64;
        let sum_i = count * (count - 1) / 2;
        let sum_i2 = count * (count - 1) * (2 * count - 1) / 6;
        let expected_d = (sum_i2 + 10 * sum_i + 25 * count) as f64;
        let expected_e = (4 * sum_i2 + 4 * sum_i + count) as f64;
        let result = distance_energy(&x, &y).unwrap();
        assert_eq!(result.squared_distance.to_bits(), expected_d.to_bits());
        assert_eq!(result.reference_energy.to_bits(), expected_e.to_bits());
    }
}

#[test]
fn seeded_and_later_residues_keep_special_value_ownership() {
    let signal = f64::from_bits(0xfff0_0000_0000_0321);
    for n in [1, 2, 31, 32, 33, 63, 64, 65, 96] {
        for position in 0..n {
            let mut x = vec![-0.0; n];
            let mut y = vec![-0.0; n];
            x[position] = signal;
            y[position] = 1.0;
            if position != 0 {
                x[0] = f64::INFINITY;
                y[0] = f64::INFINITY;
            }
            let result = distance_energy(&x, &y).unwrap();
            assert_eq!(result.squared_distance.to_bits(), signal.to_bits());
            assert_eq!(
                result.reference_energy,
                if position == 0 { 1.0 } else { f64::INFINITY }
            );
            let mut out = [0.0];
            complex_energy_rows_into(
                RowBatch::row_major(&x, 1, n).unwrap(),
                RowBatch::row_major(&y, 1, n).unwrap(),
                &mut out,
            )
            .unwrap();
            assert_eq!(out[0].to_bits(), signal.to_bits());
            x.fill(-0.0);
            y.fill(0.0);
            x[position] = f64::INFINITY;
            let result = distance_energy(&x, &y).unwrap();
            assert_eq!(result.squared_distance, f64::INFINITY);
            assert_eq!(result.reference_energy.to_bits(), 0);
        }
    }
}

#[test]
fn empty_and_all_signed_zero_results_are_positive() {
    let empty = distance_energy(&[], &[]).unwrap();
    assert_eq!(empty.squared_distance.to_bits(), 0);
    assert_eq!(empty.reference_energy.to_bits(), 0);
    let zeros = distance_energy(&[-0.0; 65], &[0.0; 65]).unwrap();
    assert_eq!(zeros.squared_distance.to_bits(), 0);
    assert_eq!(zeros.reference_energy.to_bits(), 0);
    let re = RowBatch::strided(&[], 3, 0, usize::MAX, usize::MAX).unwrap();
    let mut out = [-1.0; 3];
    complex_energy_rows_into(re, re, &mut out).unwrap();
    assert_eq!(out.map(f64::to_bits), [0; 3]);
}

#[test]
fn arithmetic_nan_does_not_override_a_later_original_nan() {
    let payload = f64::from_bits(0xfff0_0000_0000_0246);
    let actual = distance_energy(&[f64::INFINITY, payload], &[f64::INFINITY, 1.0]).unwrap();
    assert_eq!(actual.squared_distance.to_bits(), payload.to_bits());
    assert_eq!(actual.reference_energy, f64::INFINITY);
    let created = distance_energy(&[f64::INFINITY], &[f64::INFINITY]).unwrap();
    assert_eq!(created.squared_distance.to_bits(), 0x7ff8_0000_0000_0000);
}

#[test]
#[ignore = "writes untimed implementation observations for the pinned external oracle"]
fn write_fast_reduction_observations() {
    use std::io::{BufRead, BufReader, BufWriter, Write};

    let input = std::env::var("MORPHIQ_FAST_REDUCE_INPUT").expect("input path");
    let output = std::env::var("MORPHIQ_FAST_REDUCE_OUTPUT").expect("fresh output path");
    let input = BufReader::new(std::fs::File::open(input).unwrap());
    let mut output = BufWriter::new(
        std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(output)
            .unwrap(),
    );
    writeln!(
        output,
        "# id n raw_d raw_e raw_c d e c_split c_pairs c_strided ordered_d ordered_e ordered_c"
    )
    .unwrap();
    for line in input.lines() {
        let line = line.unwrap();
        let mut words = line.split_whitespace();
        let id: usize = words.next().unwrap().parse().unwrap();
        let n: usize = words.next().unwrap().parse().unwrap();
        assert!(n <= 131_072, "oracle transport limit, not an API domain");
        let mut x = std::vec::Vec::with_capacity(n);
        let mut y = std::vec::Vec::with_capacity(n);
        for _ in 0..n {
            x.push(f64::from_bits(
                u64::from_str_radix(words.next().unwrap(), 16).unwrap(),
            ));
            y.push(f64::from_bits(
                u64::from_str_radix(words.next().unwrap(), 16).unwrap(),
            ));
        }
        assert!(words.next().is_none(), "extra input words");
        let raw = distance_core(&x, &y);
        let actual = distance_energy(&x, &y).unwrap();
        let ordered = crate::reduce::distance_energy(&x, &y).unwrap();
        let re = RowBatch::row_major(&x, 1, n).unwrap();
        let im = RowBatch::row_major(&y, 1, n).unwrap();
        let raw_c = complex_core(re, im, 0);
        let mut split = [0.0];
        complex_energy_rows_into(re, im, &mut split).unwrap();
        // Replay the same externally checked input bits through every short
        // column-packet/remainder placement without changing the oracle format.
        if n <= PARTIALS + 1 {
            for rows in [1, 3, 7, 8, 9, 17] {
                let re: std::vec::Vec<_> = x
                    .iter()
                    .flat_map(|&v| core::iter::repeat_n(v, rows))
                    .collect();
                let im: std::vec::Vec<_> = y
                    .iter()
                    .flat_map(|&v| core::iter::repeat_n(v, rows))
                    .collect();
                let mut out = vec![0.0; rows];
                complex_energy_rows_into(
                    RowBatch::column_major(&re, rows, n).unwrap(),
                    RowBatch::column_major(&im, rows, n).unwrap(),
                    &mut out,
                )
                .unwrap();
                for value in out {
                    assert_eq!(value.to_bits(), split[0].to_bits(), "{id}: {rows}x{n}");
                }
            }
        }
        // These are untimed layout fixtures, not free packing in a benchmark.
        let pairs: std::vec::Vec<_> = x.iter().zip(&y).map(|(&a, &b)| [a, b]).collect();
        let flat = pairs.as_flattened();
        let im_flat = if flat.is_empty() { flat } else { &flat[1..] };
        let re = RowBatch::strided(flat, 1, n, 0, 2).unwrap();
        let im = RowBatch::strided(im_flat, 1, n, 0, 2).unwrap();
        let mut paired = [0.0];
        complex_energy_rows_into(re, im, &mut paired).unwrap();
        assert_eq!(
            complex_energy(&pairs).to_bits(),
            paired[0].to_bits(),
            "{id}"
        );
        let pad = f64::from_bits(0x7ff0_0000_0000_00a1);
        let mut re_data = vec![pad; 2 * n];
        let mut im_data = vec![pad; 3 * n];
        for i in 0..n {
            re_data[2 * i] = x[i];
            im_data[3 * i] = y[i];
        }
        let re = RowBatch::strided(&re_data, 1, n, 0, 2).unwrap();
        let im = RowBatch::strided(&im_data, 1, n, 0, 3).unwrap();
        let mut strided = [0.0];
        complex_energy_rows_into(re, im, &mut strided).unwrap();
        let ordered_c = crate::reduce::complex_energy(pairs);
        write!(output, "{id} {n}").unwrap();
        for value in [
            raw.squared_distance,
            raw.reference_energy,
            raw_c,
            actual.squared_distance,
            actual.reference_energy,
            split[0],
            paired[0],
            strided[0],
            ordered.squared_distance,
            ordered.reference_energy,
            ordered_c,
        ] {
            write!(output, " {:016x}", value.to_bits()).unwrap();
        }
        writeln!(output).unwrap();
    }
    output.flush().unwrap();
}

#[test]
fn first_reference_nan_preserves_original_bits_and_shape_precedence() {
    for n in [1, 2, 8, 31, 32, 33, 65, 257] {
        for y_bits in [0x7ff0_0000_0000_0042, 0xfff8_0000_0000_0123] {
            for x_bits in [
                0_u64,
                0x7ff0_0000_0000_0000,
                0xfff0_0000_0000_0456,
                0x7ff8_0000_0000_0789,
            ] {
                let mut x = vec![f64::NAN; n];
                let mut y = vec![f64::NAN; n];
                x[0] = f64::from_bits(x_bits);
                y[0] = f64::from_bits(y_bits);
                let pair = distance_energy(&x, &y).unwrap();
                assert_eq!(
                    pair.squared_distance.to_bits(),
                    if x[0].is_nan() { x_bits } else { y_bits }
                );
                assert_eq!(pair.reference_energy.to_bits(), y_bits);
                assert_eq!(distance_energy(&x, &y[..n - 1]), Err(ReductionError::Shape));
            }
        }
    }
}
