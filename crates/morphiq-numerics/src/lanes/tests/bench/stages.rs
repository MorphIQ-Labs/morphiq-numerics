//! Fixed-work scalar prefixes for local hardware counters. Run one case per
//! process with MORPHIQ_STAGE, e.g. erfcx/table/eval. Every prefix consumes
//! the same input bits as its native_performance bank. Output materialization
//! differs, so these costs cannot be subtracted to price individual operations.
use super::{
    ASYMPTOTIC, DISCOUNT, ERFCX_TABLE, LN_COMMON, POOL, PRICING, RATIOS, REFLECTION, SplitMix64,
    black_box, draw_one, seed,
};
use crate::{erfcx, exp, expm1, ln};
use std::{println, time::Instant, vec::Vec};

#[inline(never)]
fn measure<T>(xs: &[f64], passes: u32, op: impl Fn(f64) -> T) {
    for _ in 0..passes {
        for &x in black_box(xs) {
            black_box(op(x));
        }
    }
}

fn run<T>(name: &str, xs: &[f64], op: impl Fn(f64) -> T) {
    let passes =
        std::env::var("MORPHIQ_STAGE_PASSES").map_or(2048_u32, |n| n.parse().expect("passes"));
    assert!(passes > 0);
    measure(xs, 8, &op);
    let start = Instant::now();
    measure(xs, passes, &op);
    println!(
        "stage,{name},{passes},{POOL},{}",
        start.elapsed().as_nanos()
    );
}

#[test]
#[ignore = "isolated scalar kernel measurements for perf stat"]
fn scalar_stage_profile() {
    let name = std::env::var("MORPHIQ_STAGE").expect("set MORPHIQ_STAGE to function/bank/prefix");
    let (function, tail) = name.split_once('/').expect("function/bank/prefix");
    let (bank, prefix) = tail.split_once('/').expect("bank/prefix");
    let draw = match (function, bank) {
        ("erfcx", "pricing") => PRICING,
        ("erfcx", "table") => ERFCX_TABLE,
        ("erfcx", "asymptotic") => ASYMPTOTIC,
        ("erfcx", "reflection") => REFLECTION,
        ("ln", "ratios") => RATIOS,
        ("ln", "common") => LN_COMMON,
        ("exp" | "expm1", "common") => DISCOUNT,
        _ => panic!("unknown stage workload {name}"),
    };
    let mut rng = SplitMix64::new(seed(function, bank));
    let mut xs: Vec<_> = (0..POOL).map(|i| draw_one(&draw, &mut rng, i)).collect();
    match (function, bank, prefix) {
        (_, _, "identity") => run(&name, &xs, core::convert::identity),
        ("erfcx", _, "public") => run(&name, &xs, erfcx::erfcx),
        ("erfcx", "pricing", "sorted") => {
            xs.sort_unstable_by(f64::total_cmp);
            run(&name, &xs, erfcx::erfcx);
        }
        ("erfcx", "table", "reduce") => run(&name, &xs, erfcx::t_reduce),
        ("erfcx", "table", "eval") => run(&name, &xs, erfcx::t_eval),
        ("erfcx", "asymptotic", "square") => run(&name, &xs, erfcx::reciprocal_square),
        ("erfcx", "asymptotic", "eval") => run(&name, &xs, erfcx::ya_eval),
        ("erfcx", "reflection", "exp") => run(&name, &xs, |x| {
            let (h, l) = crate::eft::two_prod_d(x, x);
            erfcx::exp_dw(h, l)
        }),
        ("erfcx", "reflection", "eval") => run(&name, &xs, erfcx::n_eval),
        ("ln", _, "public") => run(&name, &xs, ln::ln),
        ("ln", _, "reduce") => run(&name, &xs, ln::Reduced::of),
        ("ln", _, "stage") => run(&name, &xs, |x| {
            if ln::stage::unit_cell(x.to_bits()) {
                ln::stage::unit_parts(x).3
            } else {
                ln::stage::normalized_parts(&ln::Reduced::of(x)).3
            }
        }),
        ("exp", _, "public") => run(&name, &xs, exp::exp),
        ("exp" | "expm1", _, "reduce") => run(&name, &xs, exp::Stages::of),
        ("exp", _, "a") => run(&name, &xs, |x| exp::Stages::of(x).a()),
        ("exp", _, "b") => run(&name, &xs, |x| exp::Stages::of(x).b()),
        ("expm1", _, "public") => run(&name, &xs, expm1::expm1),
        ("expm1", _, "stages") => run(&name, &xs, expm1::stages::stages),
        _ => panic!("unknown stage prefix {name}"),
    }
}
