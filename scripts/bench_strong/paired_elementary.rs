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
    let screened = [f64::NAN, f64::INFINITY, -40.0, 710.0, 1e-300, 0.0];
    let exp_screened = [
        f64::NAN,
        f64::INFINITY,
        f64::NEG_INFINITY,
        709.79,
        710.,
        1000.,
        -746.,
        -1000.,
    ];
    (0..N)
        .map(|i| {
            if name == "expm1/mixed" && i % 4 == 2 {
                return screened[(i / 4) % screened.len()];
            }
            if name == "exp/mixed" && i % 4 == 2 {
                return exp_screened[(i / 4) % exp_screened.len()];
            }
            let bits = rng.next_u64();
            let u = unit_closed_open(bits);
            // The same eight pools as native_performance_normal.
            const TINY: f64 = f64::from_bits(0x3de0_0000_0000_0000);
            match name {
                "expm1/common" | "exp/common" => -30.0 + 30.0 * u,
                "expm1/domain" => -37.4 + 746.4 * u,
                "expm1/small" => -1.0 / 32.0 + u / 16.0,
                "expm1/mixed" => match i % 4 {
                    0 => -30.0 + 30.0 * u,
                    1 => -1.0 / 32.0 + u / 16.0,
                    3 => -37.4 + 746.4 * u,
                    _ => unreachable!(),
                },
                "expm1/screened" => screened[i % screened.len()],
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
                "exp/screened" => exp_screened[i % exp_screened.len()],
                "exp/domain" => -745. + 1454. * u,
                "exp/unit" => -1. + 2. * u,
                "exp/subnormal" => -745. + 36.6 * u,
                "exp/mixed" => match i % 4 {
                    0 => -30. + 30. * u,
                    1 => -745. + 1454. * u,
                    3 => -745. + 36.6 * u,
                    _ => unreachable!(),
                },
                "exp/broad" => -700. + 1400. * u,
                "log_norm_cdf/tiny" => -0.5 * TINY + TINY * u,
                "log_norm_cdf/tiny_mixed" if i % 2 == 0 => -0.5 * TINY + TINY * u,
                "log_norm_cdf/tiny_mixed" | "log_norm_cdf/central" => -0.5 + u,
                "log_norm_cdf/ordinary" => -5. + 10. * u,
                "log_norm_cdf/negative_ordinary" => -8. + 8. * u,
                "log_norm_cdf/negative_tail" => -36. + 28. * u,
                "log_norm_cdf/positive_tail" => 8. + 28. * u,
                "log_norm_cdf/mixed" => match i % 5 {
                    0 => -0.5 + u,
                    1 => -3. + 3. * u,
                    2 => 6. * u,
                    3 => -36. + 28. * u,
                    _ => 20. * u,
                },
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
        let mut ys = vec![0.; xs.len()];
        op(xs, &mut ys);
        ys
    });
    assert!(
        a.iter().zip(&b).all(|(x, y)| x.to_bits() == y.to_bits()),
        "{name} {mode}"
    );
    if std::env::args().nth(2).as_deref() == Some("--check") {
        println!("{name},{mode},{}", xs.len());
        for x in xs {
            println!("{:016x}", x.to_bits());
        }
        // The dependency chain only stores its final result.
        for y in &a[..if mode == "chain" { 1 } else { a.len() }] {
            println!("{:016x}", y.to_bits());
        }
        return;
    }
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
            println!("{name},{mode},{round},{m},{ns},{passes},{}", xs.len());
        }
    }
}

const LN: &[&str] = &[
    "ln/common",
    "ln/ratios",
    "ln/broad",
    "ln/subnormal",
    "ln/close_to_one",
];
const EXPM1: &[&str] = &["expm1/common", "expm1/small", "expm1/domain"];

fn main() {
    let primitive = std::env::args()
        .nth(1)
        .expect("expected ln, exp, expm1 or log_norm_cdf");
    let banks = match primitive.as_str() {
        "log_norm_cdf" => &[
            "log_norm_cdf/tiny",
            "log_norm_cdf/tiny_mixed",
            "log_norm_cdf/central",
            "log_norm_cdf/ordinary",
            "log_norm_cdf/negative_ordinary",
            "log_norm_cdf/negative_tail",
            "log_norm_cdf/positive_tail",
            "log_norm_cdf/mixed",
        ][..],
        "exp" => &["exp/common", "exp/broad"][..],
        "ln" => LN,
        "expm1" => EXPM1,
        _ => panic!("unknown primitive {primitive}"),
    };
    #[cfg(emit_inputs)]
    for name in banks {
        for x in bank(name) {
            println!("{name} {:016x}", x.to_bits());
        }
    }
    #[cfg(not(emit_inputs))]
    run(&primitive, banks);
}

#[cfg(not(emit_inputs))]
fn run(primitive: &str, banks: &[&str]) {
    use after::elementary as new;
    use before::elementary as old;
    macro_rules! measure {
        ($name:expr,$f:ident,$slice:ident) => {
            measure!($name, elementary, $f, $slice)
        };
        ($name:expr,$module:ident,$f:ident,$slice:ident) => {{
            let name = $name;
            let xs = bank(name);
            let passes = if name.ends_with("close_to_one") {
                1
            } else if name.starts_with("log_norm_cdf/") {
                4
            } else {
                64
            };
            compare(
                name,
                "scalar",
                &xs,
                [
                    |x, y| scalar(x, y, before::$module::$f),
                    |x, y| scalar(x, y, after::$module::$f),
                ],
                passes,
            );
            compare(
                name,
                "chain",
                &xs,
                [
                    |x, y| chain(x, y, before::$module::$f),
                    |x, y| chain(x, y, after::$module::$f),
                ],
                passes,
            );
            compare(
                name,
                "slice",
                &xs,
                [before::$module::$slice, after::$module::$slice],
                passes,
            );
        }};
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
    if primitive == "log_norm_cdf" {
        for &name in banks {
            measure!(name, normal, log_norm_cdf, log_norm_cdf_slice);
            let xs = bank(name);
            for n in [1, 8, 13] {
                compare(
                    name,
                    &format!("slice{n}"),
                    &xs[..n],
                    [
                        before::normal::log_norm_cdf_slice,
                        after::normal::log_norm_cdf_slice,
                    ],
                    (4 * N / n) as u32,
                );
            }
        }
        return;
    }
    control!("ln_1p/control", old::ln_1p, new::ln_1p, 64);
    if primitive == "exp" {
        for &name in banks {
            measure!(name, exp, exp_slice);
            let xs = bank(name);
            for n in [1, 8, 13, 64] {
                compare(
                    name,
                    &format!("slice{n}"),
                    &xs[..n],
                    [old::exp_slice, new::exp_slice],
                    (65536 / n) as u32,
                );
            }
        }
        for name in [
            "exp/unit",
            "exp/domain",
            "exp/mixed",
            "exp/subnormal",
            "exp/screened",
        ] {
            let passes = match name {
                "exp/subnormal" => 2,
                "exp/mixed" => 8,
                _ => 32,
            };
            compare(
                name,
                "slice",
                &bank(name),
                [old::exp_slice, new::exp_slice],
                passes,
            );
        }
        let common = bank("exp/common");
        compare(
            "exp2/control",
            "slice",
            &common,
            [old::exp2_slice, new::exp2_slice],
            64,
        );
        compare(
            "expm1/control",
            "slice",
            &common,
            [old::expm1_slice, new::expm1_slice],
            64,
        );
        return;
    }
    control!("exp/broad", old::exp, new::exp, 64);
    if primitive == "expm1" {
        for &name in banks.iter().chain(&["expm1/mixed", "expm1/screened"]) {
            measure!(name, expm1, expm1_slice);
        }
        control!("exp/common", old::exp, new::exp, 64);
        control!("ln/common", old::ln, new::ln, 64);
        return;
    }
    for &name in banks.iter().chain(&["ln/special"]) {
        measure!(name, ln, ln_slice);
    }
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
