//! Exact-input quantile roots, independently bracketed by generators/norm_inv_reference.py.

use morphiq_numerics::{fast, normal, ulp::ulps_between};

type Scalar = fn(f64) -> f64;
type Slice = fn(&[f64], &mut [f64]);
const ENTRIES: [(Scalar, Slice); 2] = [
    (normal::norm_inv, normal::norm_inv_slice),
    (fast::normal::norm_inv, fast::normal::norm_inv_slice),
];

#[test]
fn roots_match_independent_midpoint_brackets() {
    let word = |s| f64::from_bits(u64::from_str_radix(s, 16).unwrap());
    let mut worst = [[0; 2]; 2];
    let mut inputs = Vec::new();
    for line in include_str!("../fixtures/norm_inv.txt").lines() {
        let (p, root) = line.split_once(' ').unwrap();
        let (p, root) = (word(p), word(root));
        inputs.push(p);
        let tail = usize::from((p - 0.5).abs() > 0.425);
        for (tier, (scalar, _)) in ENTRIES.iter().enumerate() {
            let error = ulps_between(scalar(p), root).unwrap();
            let budget = [[1, 1], [4, 8]][tier][tail];
            assert!(error <= budget, "tier {tier}, p={p:e}, {error} ULP");
            worst[tier][tail] = worst[tier][tail].max(error);
        }
    }
    assert!(inputs.len() > 2000);
    eprintln!("{} roots; central/tail ULP maxima: {worst:?}", inputs.len());
    for (scalar, slice) in ENTRIES {
        let mut out = vec![0.0; inputs.len()];
        slice(&inputs, &mut out);
        for (&p, y) in inputs.iter().zip(out) {
            assert_eq!(y.to_bits(), scalar(p).to_bits(), "p={p:e}");
        }
    }
}

#[test]
fn mixed_packets_and_remainders_preserve_endpoint_and_nan_bits() {
    let nan = f64::from_bits(0xfff0_0000_0000_0123);
    let inputs = [
        0.5,
        0.0,
        -0.0,
        1.0,
        nan,
        f64::INFINITY,
        f64::NEG_INFINITY,
        -0.01,
        1.0_f64.next_up(),
        0.125,
        f64::from_bits(1),
        0.5_f64.next_up(),
        1.0_f64.next_down(),
        0.875,
        0.5_f64.next_down(),
        0.3,
        0.6,
    ];
    let expected = [
        0.0,
        f64::NEG_INFINITY,
        f64::NEG_INFINITY,
        f64::INFINITY,
        nan,
        f64::NAN,
        f64::NAN,
        f64::NAN,
        f64::NAN,
    ];
    for (scalar, slice) in ENTRIES {
        for (&p, answer) in inputs.iter().zip(expected) {
            assert_eq!(scalar(p).to_bits(), answer.to_bits());
        }
        // The direct singleton route must handle more than the median.
        for &p in &inputs {
            let mut out = [f64::NAN];
            slice(&[p], &mut out);
            assert_eq!(out[0].to_bits(), scalar(p).to_bits());
        }
        for n in 0..=inputs.len() {
            let mut out = [0.0; 17];
            slice(&inputs[..n], &mut out[..n]);
            for (&p, y) in inputs[..n].iter().zip(out) {
                assert_eq!(y.to_bits(), scalar(p).to_bits());
            }
        }
    }
}

#[test]
#[cfg(panic = "unwind")]
fn length_mismatch_does_not_write() {
    for (_, slice) in ENTRIES {
        let mut out = [7.0];
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            slice(&[0.2, 0.3], &mut out);
        }));
        assert!(result.is_err());
        assert_eq!(out, [7.0]);
    }
}
