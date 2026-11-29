//! Ordered energy reductions against exact integer arithmetic.
//!
//! Targets use the original binary64 inputs, not rounded differences/products.

use morphiq_numerics::reduce::{ReductionError, complex_energy, distance_energy, sum_squares};
use morphiq_numerics_reference::{Exact, Words};
use std::cell::Cell;

fn targets(x: &[f64], y: &[f64]) -> [Exact; 3] {
    let mut distance = Exact::integer(0);
    let mut energy = Exact::integer(0);
    let mut complex = Exact::integer(0);
    for (&x, &y) in x.iter().zip(y) {
        let (x, y) = (Exact::of(x), Exact::of(y));
        let difference = &x - &y;
        distance = &distance + &(&difference * &difference);
        energy = &energy + &(&y * &y);
        complex = &complex + &(&(&x * &x) + &(&y * &y));
    }
    [distance, energy, complex]
}

/// Decide `error <= gamma_a*target + n*2^e/(1-b*u)` by clearing
/// the positive denominators. No floating tolerance or rounded bound.
fn assert_bound(computed: f64, target: &Exact, n: usize, a: usize, b: usize, e: i64) {
    let u = Exact::power_of_two(-53);
    let au = &Exact::integer(i64::try_from(a).unwrap()) * &u;
    let bu = &Exact::integer(i64::try_from(b).unwrap()) * &u;
    let da = &Exact::integer(1) - &au;
    let db = &Exact::integer(1) - &bu;
    assert!(da > Exact::integer(0) && db > Exact::integer(0));
    let error = (&Exact::of(computed) - target).abs();
    let lhs = &(&error * &da) * &db;
    let rounding = &(&au * target) * &db;
    let underflow = &Exact::integer(i64::try_from(n).unwrap()) * &Exact::power_of_two(e);
    assert!(
        lhs <= &rounding + &(&underflow * &da),
        "bound failed: n={n}, gamma index={a}, output={:016x}",
        computed.to_bits(),
    );
}

fn check_bounds(x: &[f64], y: &[f64]) -> [usize; 3] {
    let n = x.len();
    let exact = targets(x, y);
    let pair = distance_energy(x, y).unwrap();
    let results = [
        pair.squared_distance,
        pair.reference_energy,
        complex_energy(x.iter().zip(y).map(|(&x, &y)| [x, y])),
    ];
    assert_eq!(pair.reference_energy.to_bits(), sum_squares(y).to_bits());
    let mut checked = [0; 3];
    for (i, (result, (a, b, e))) in results
        .into_iter()
        .zip([
            (n + 2, n.saturating_sub(1), -1075),
            (n, n.saturating_sub(1), -1075),
            (n + 1, n, -1074),
        ])
        .enumerate()
    {
        if result.is_finite() {
            assert_bound(result, &exact[i], n, a, b, e);
            checked[i] = 1;
        } else {
            // Finite inputs can overflow, but cannot create a NaN here.
            // Such results are outside the bound, not counted as passing it.
            assert_eq!(result, f64::INFINITY);
        }
    }
    checked
}

#[test]
fn finite_energies_obey_bounds_including_product_underflow() {
    let mut words = Words::new(0x0378_e0e0_0a11_0001);
    let lengths = [
        0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 31, 32, 33, 64, 65, 128, 129,
    ];
    let mut checked = [0; 3];
    for case in 0..2_000 {
        let n = lengths[case % lengths.len()];
        let exponent = match case % 5 {
            0 => -538,
            1 => -1022,
            2 => 0,
            3 => 500,
            _ => 1023,
        };
        let x: Vec<f64> = (0..n).map(|_| words.with_exponent(exponent)).collect();
        let y: Vec<f64> = if case % 3 == 0 {
            x.iter()
                .map(|x| {
                    let next = x.next_up();
                    if next.is_finite() { next } else { *x }
                })
                .collect()
        } else {
            (0..n).map(|_| words.with_exponent(exponent)).collect()
        };
        for (total, count) in checked.iter_mut().zip(check_bounds(&x, &y)) {
            *total += count;
        }
    }
    for count in checked {
        assert!(count >= 1_500, "finite bound coverage: {count}");
    }
}

#[test]
fn extreme_scale_and_cancellation_witnesses_use_original_inputs() {
    let values = [
        0.0,
        -0.0,
        f64::from_bits(1),
        f64::MIN_POSITIVE.next_down(),
        f64::MIN_POSITIVE,
        f64::from_bits((1023 - 538) << 52),
        f64::from_bits((1023 - 537) << 52),
        1.0,
        -1.0,
        f64::MAX,
        -f64::MAX,
    ];
    for x in values {
        for y in values {
            check_bounds(&[x], &[y]);
            check_bounds(&[x, -x, y], &[y, -y, x]);
        }
    }
    let pair = distance_energy(&[f64::MAX], &[-f64::MIN_POSITIVE]).unwrap();
    assert_eq!(pair.squared_distance, f64::INFINITY);
    assert_eq!(pair.reference_energy.to_bits(), 0);
    let pair = distance_energy(&[f64::MAX], &[f64::MAX]).unwrap();
    assert_eq!(pair.squared_distance.to_bits(), 0);
    assert_eq!(pair.reference_energy, f64::INFINITY);
}

#[test]
fn underflow_is_not_hidden_by_a_relative_tolerance() {
    let x = f64::from_bits((1023 - 538) << 52);
    let pair = distance_energy(&[x], &[0.0]).unwrap();
    assert_eq!(pair.squared_distance.to_bits(), 0);
    let exact = &Exact::of(x) * &Exact::of(x);
    let error = (&Exact::of(pair.squared_distance) - &exact).abs();
    let three_u = &Exact::integer(3) * &Exact::power_of_two(-53);
    // The relative-only gamma_3 bound fails this independent exact witness.
    assert!(&error * &(&Exact::integer(1) - &three_u) > &three_u * &exact);
    check_bounds(&[x], &[0.0]);
}

#[test]
fn empty_signed_zero_and_shape_contracts_are_explicit() {
    let empty = distance_energy(&[], &[]).unwrap();
    assert_eq!(empty.squared_distance.to_bits(), 0);
    assert_eq!(empty.reference_energy.to_bits(), 0);
    assert_eq!(complex_energy([]).to_bits(), 0);
    assert_eq!(distance_energy(&[1.0], &[]), Err(ReductionError::Shape));
    assert_eq!(distance_energy(&[], &[1.0]), Err(ReductionError::Shape));
    for (x, y) in [(-0.0, -0.0), (-0.0, 0.0), (0.0, -0.0)] {
        let pair = distance_energy(&[x], &[y]).unwrap();
        assert_eq!(pair.squared_distance.to_bits(), 0);
        assert_eq!(pair.reference_energy.to_bits(), 0);
        assert_eq!(complex_energy([[x, y]]).to_bits(), 0);
    }
    let pair = distance_energy(&[4.0, 6.0], &[1.0, 2.0]).unwrap();
    assert_eq!(pair.squared_distance, 25.0);
    assert_eq!(pair.reference_energy, 5.0);
    assert_eq!(complex_energy([[3.0, 4.0], [5.0, 12.0]]), 194.0);
}

#[test]
fn complex_terms_are_paired_before_the_ordered_sum() {
    // Pairing gives 2 + RN(1+2^54), a tie rounding to 2^54.
    // A flattened fold instead gives RN(3+2^54) = 2^54+4.
    let large = f64::from_bits((1023 + 27) << 52);
    assert_eq!(complex_energy([[1.0, 1.0], [1.0, large]]), large * large);
    assert_eq!(
        complex_energy([[1.0, 1.0], [1.0, 0.0], [large, 0.0]]),
        (large * large).next_up()
    );
}

#[test]
fn nan_payloads_follow_each_outputs_original_input_order() {
    let nans = [
        0x7ff0_0000_0000_0042,
        0xfff0_0000_0000_0043,
        0x7ff8_0000_0000_1234,
        0xfff8_0000_0000_5678,
    ]
    .map(f64::from_bits);
    for a in nans {
        for b in nans {
            let result = distance_energy(&[a, 0.0], &[2.0, b]).unwrap();
            assert_eq!(result.squared_distance.to_bits(), a.to_bits());
            assert_eq!(result.reference_energy.to_bits(), b.to_bits());
            let result = distance_energy(&[1.0, a], &[b, 2.0]).unwrap();
            assert_eq!(result.squared_distance.to_bits(), b.to_bits());
            let result = distance_energy(&[a, 0.0], &[2.0, 3.0]).unwrap();
            assert_eq!(result.reference_energy, 13.0);
            assert_eq!(complex_energy([[a, b]]).to_bits(), a.to_bits());
            assert_eq!(complex_energy([[1.0, b], [a, 2.0]]).to_bits(), b.to_bits());
        }
    }
}

#[test]
fn created_nan_yields_to_a_later_input_nan() {
    let inf = f64::INFINITY;
    let nan = f64::from_bits(0xfff0_0000_0000_1234);
    let pair = distance_energy(&[inf], &[inf]).unwrap();
    assert_eq!(pair.squared_distance.to_bits(), 0x7ff8_0000_0000_0000);
    assert_eq!(pair.reference_energy, inf);
    let pair = distance_energy(&[inf, nan], &[inf, 1.0]).unwrap();
    assert_eq!(pair.squared_distance.to_bits(), nan.to_bits());
    assert_eq!(pair.reference_energy, inf);
    assert_eq!(
        complex_energy([[inf, 0.0], [nan, 1.0]]).to_bits(),
        nan.to_bits()
    );
}

#[test]
fn first_nan_bits_survive_later_packets_and_remainders() {
    let first = f64::from_bits(0x7ff0_0000_0000_0042);
    let later = f64::from_bits(0xfff8_0000_0000_1234);
    for at in [0, 1, 7, 8, 15, 16, 31] {
        let mut x = [1.0; 43];
        let mut y = [2.0; 43];
        x[at] = first;
        y[at + 1] = later;
        x[at + 9] = later;
        let result = distance_energy(&x, &y).unwrap();
        assert_eq!(result.squared_distance.to_bits(), first.to_bits());
        assert_eq!(result.reference_energy.to_bits(), later.to_bits());
        assert_eq!(
            complex_energy(x.into_iter().zip(y).map(|(x, y)| [x, y])).to_bits(),
            first.to_bits(),
        );
    }
}

#[test]
fn component_streams_need_no_layout_hint_length_hint_or_replay() {
    struct Opaque {
        imaginary: f64,
        label: u8,
        real: f64,
    }
    let data = [
        Opaque {
            imaginary: 4.0,
            label: 7,
            real: 3.0,
        },
        Opaque {
            imaginary: 12.0,
            label: 9,
            real: 5.0,
        },
    ];
    assert_eq!(data[0].label + data[1].label, 16);
    let calls = Cell::new(0);
    let mut position = 0;
    let stream = std::iter::from_fn(|| {
        calls.set(calls.get() + 1);
        let z = data.get(position)?;
        position += 1;
        Some([z.real, z.imaginary])
    });
    assert_eq!(complex_energy(stream), 194.0);
    assert_eq!(calls.get(), data.len() + 1);

    let nan = f64::from_bits(0x7ff0_0000_0000_0042);
    let mut calls = 0;
    let stream = std::iter::from_fn(|| {
        calls += 1;
        match calls {
            1 => Some([nan, 1.0]),
            // Nine items leave a partial packet on every vector backend
            // (2, 4 or 8 lanes), so resuming after its None is observable.
            2..=9 => Some([3.0, 4.0]),
            10 => None,
            _ => panic!("iterator resumed after its first None"),
        }
    });
    assert_eq!(complex_energy(stream).to_bits(), nan.to_bits());
    assert_eq!(calls, 10);
}

#[test]
fn every_stream_prefix_stops_once_even_after_a_nan() {
    let nan = f64::from_bits(0xfff0_0000_0000_0042);
    for n in 0..=17_u32 {
        for nan_at in 0..=n {
            let calls = Cell::new(0);
            let stream = std::iter::from_fn(|| {
                let at = calls.get();
                calls.set(at + 1);
                assert!(at <= n, "resumed after None");
                if at == n {
                    None
                } else if at == nan_at {
                    Some([nan, 4.0])
                } else {
                    Some([3.0, 4.0])
                }
            });
            let actual = complex_energy(stream);
            // Each finite pair has exact energy 25; these sums are exact integers.
            let expected = if nan_at < n { nan } else { 25.0 * f64::from(n) };
            assert_eq!(
                actual.to_bits(),
                expected.to_bits(),
                "n={n}, nan_at={nan_at}"
            );
            assert_eq!(calls.get(), n + 1);
        }
    }
}
