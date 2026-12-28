use morphiq_numerics::linalg::tridiagonal::{Error, UnpivotedTridiagonal};
use std::{hint::black_box, time::Instant};
fn main() {
    let args: Vec<_> = std::env::args().collect();
    let n: usize = args[1].parse().unwrap();
    let mode = &args[2];
    let calls: usize = args[3].parse().unwrap();
    let off = vec![-1.; n - 1];
    let diag = vec![4.; n];
    let mut pivots = vec![0.; n];
    let mut upper = vec![0.; n - 1];
    let f = UnpivotedTridiagonal::new(&off, &diag, &off)
        .unwrap()
        .factor_into(&mut pivots, &mut upper)
        .unwrap();
    let mut out = vec![0.; n];
    let mut tmp = vec![0.; n];
    let mut work = vec![0.; n - 1];
    let mut obstacle = vec![-1.; n];
    let mut rhs = vec![0.; n];
    for i in 0..n {
        let contact = match mode.as_str() {
            "free" | "solve" => false,
            "contact" => true,
            "mixed" => i >= n / 2,
            "refusal" | "policy" => i == 0,
            _ => panic!(),
        };
        if contact {
            obstacle[i] = 1.;
        }
        if !matches!(mode.as_str(), "refusal" | "policy") {
            rhs[i] = 4. - f64::from(i > 0) - f64::from(i + 1 < n) - f64::from(contact);
        }
    }
    let execute = |x: &mut [f64], v: &mut [f64], w: &mut [f64]| match mode.as_str() {
        "policy" => f.solve_obstacle_policy_into(black_box(&rhs), black_box(&obstacle), v, w, x),
        "solve" => f.solve_into(black_box(&rhs), x).map(|_| 0),
        _ => f
            .solve_obstacle_into(black_box(&rhs), black_box(&obstacle), x)
            .map(|_| 0),
    };
    let status = execute(&mut out, &mut tmp, &mut work);
    match mode.as_str() {
        "refusal" => assert_eq!(status, Err(Error::NotComplementary(1))),
        "policy" => assert_eq!(status, Ok(1)),
        _ => assert_eq!(status, Ok(0)),
    }
    if calls == 0 {
        println!(
            "{status:?} {:?}",
            out.iter().map(|v| v.to_bits()).collect::<Vec<_>>()
        );
        return;
    }
    let start = Instant::now();
    for _ in 0..calls {
        let _ = black_box(execute(&mut out, &mut tmp, &mut work));
        black_box(&out);
    }
    println!("{}", start.elapsed().as_nanos());
}
