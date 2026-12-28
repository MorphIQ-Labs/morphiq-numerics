//! Compare two linked builds at a real scalar or slice call site.
use before::random::{SplitMix64, unit_closed_open};
use std::{hint::black_box, time::Instant};
const N: usize = 4096;
type Apply = fn(&[f64], &mut [f64]);

fn bank(name: &str) -> Vec<f64> {
    let seed = name.bytes().fold(0xcbf2_9ce4_8422_2325_u64, |h, b| {
        (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3)
    });
    let mut rng = SplitMix64::new(seed);
    let special = [
        f64::from_bits(0x7ff0_0000_0000_0001),
        -0.,
        0.,
        1.,
        -1.,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::MAX,
        f64::MIN_POSITIVE,
    ];
    (0..N)
        .map(|i| {
            let bits = rng.next_u64();
            let u = unit_closed_open(bits);
            match name {
                "ln/ratios" => 0.99 + 0.02 * u,
                "ln/broad" => before::elementary::exp2(
                    -700. * std::f64::consts::LOG2_E + 1400. * std::f64::consts::LOG2_E * u,
                ),
                "ln/subnormal" => f64::from_bits(1 + bits % 0x000f_ffff_ffff_ffff),
                "ln/close_to_one" => 1. - 2.0 / 562949953421312. + u / 140737488355328.,
                "ln/special" => {
                    if i % 3 == 0 {
                        special[(i / 3) % special.len()]
                    } else {
                        0.5 + 1.5 * u
                    }
                }
                "ln_1p/control" => -0.9 + 10.9 * u,
                "exp/broad" => -700. + 1400. * u,
                "log_norm_cdf/ordinary" => -5. + 10. * u,
                "norm_inv/tail" => 0.01 * u,
                "asinh/large" => 1e25 + 1e50 * u,
                "ln/common" | "log2/common" | "log10/common" | "fast_ln/common" => 0.5 + 1.5 * u,
                _ => unreachable!(),
            }
        })
        .collect()
}

#[inline(never)]
fn scalar(xs: &[f64], ys: &mut [f64], f: impl Fn(f64) -> f64) {
    for (x, y) in xs.iter().zip(ys) {
        *y = f(*x);
    }
}
#[inline(never)]
fn chain(xs: &[f64], ys: &mut [f64], f: impl Fn(f64) -> f64) {
    let mut last = 0;
    for x in xs {
        let input = f64::from_bits(x.to_bits() ^ (black_box(last) & 1));
        last = f(input).to_bits();
    }
    ys[0] = f64::from_bits(last);
}

fn compare(name: &str, mode: &str, xs: &[f64], ops: [Apply; 2], passes: u32) {
    let [a, b] = ops.map(|op| {
        let mut ys = vec![0.; N];
        op(xs, &mut ys);
        ys
    });
    assert!(
        a.iter().zip(&b).all(|(x, y)| x.to_bits() == y.to_bits()),
        "{name} {mode}"
    );
    let mut ys = a;
    for round in 0..=11 {
        for j in 0..2 {
            let m = (round + j) % 2;
            let op = ops[m];
            let start = Instant::now();
            for _ in 0..passes {
                op(black_box(xs), black_box(&mut ys));
                black_box(&ys);
            }
            let ns = start.elapsed().as_nanos();
            println!("{name},{mode},{round},{m},{ns},{passes},{N}");
        }
    }
}

// Emit the same input words for the independent C ABI timer.
#[cfg(emit_inputs)]
fn main() {
    for bank_name in [
        "ln/common",
        "ln/ratios",
        "ln/broad",
        "ln/subnormal",
        "ln/close_to_one",
    ] {
        for x in bank(bank_name) {
            println!("{bank_name} {:016x}", x.to_bits());
        }
    }
}

#[cfg(not(emit_inputs))]
fn main() {
    use after::elementary as new;
    use before::elementary as old;
    for name in [
        "ln/common",
        "ln/ratios",
        "ln/broad",
        "ln/special",
        "ln/subnormal",
        "ln/close_to_one",
    ] {
        let xs = bank(name);
        let passes = if name.ends_with("close_to_one") {
            1
        } else {
            64
        };
        compare(
            name,
            "scalar",
            &xs,
            [|x, y| scalar(x, y, old::ln), |x, y| scalar(x, y, new::ln)],
            passes,
        );
        compare(
            name,
            "chain",
            &xs,
            [|x, y| chain(x, y, old::ln), |x, y| chain(x, y, new::ln)],
            passes,
        );
        compare(name, "slice", &xs, [old::ln_slice, new::ln_slice], passes);
    }
    macro_rules! control {
        ($name:literal,$before:path,$after:path,$passes:literal) => {
            compare(
                $name,
                "scalar",
                &bank($name),
                [|x, y| scalar(x, y, $before), |x, y| scalar(x, y, $after)],
                $passes,
            )
        };
    }
    control!("ln_1p/control", old::ln_1p, new::ln_1p, 64);
    control!("exp/broad", old::exp, new::exp, 64);
    control!("log2/common", old::log2, new::log2, 32);
    control!("log10/common", old::log10, new::log10, 32);
    control!(
        "fast_ln/common",
        before::fast::elementary::ln,
        after::fast::elementary::ln,
        64
    );
    control!("asinh/large", old::asinh, new::asinh, 8);
    control!(
        "log_norm_cdf/ordinary",
        before::normal::log_norm_cdf,
        after::normal::log_norm_cdf,
        4
    );
    control!(
        "norm_inv/tail",
        before::normal::norm_inv,
        after::normal::norm_inv,
        1
    );
}
