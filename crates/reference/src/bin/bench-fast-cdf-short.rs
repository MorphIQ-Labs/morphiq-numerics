//! Short fast CDF slices and a long-slice control. See scripts/bench_fast/README.md.
//! Verify scalar equivalence and optional recorded results outside the timer.
//! Each row reports workload-length, passes, elapsed ns and ns per value.
use morphiq_numerics::fast::normal::{norm_cdf, norm_cdf_slice};
use std::{
    hint::black_box,
    time::{Duration, Instant},
};

fn measure(name: &str, n: usize, xs: &[f64], millis: u64) {
    let mut out = vec![0.; n];
    let check = |ys: &[f64], inputs: &[f64]| {
        for (x, y) in inputs.iter().zip(ys) {
            assert_eq!(norm_cdf(*x).to_bits(), y.to_bits());
        }
    };
    assert_eq!(xs.len() % n, 0);
    for chunk in xs.chunks_exact(n) {
        norm_cdf_slice(chunk, &mut out);
        check(&out, chunk);
    }
    let mut run = || {
        for chunk in xs.chunks_exact(n) {
            norm_cdf_slice(black_box(chunk), black_box(&mut out));
            black_box(&out);
        }
    };
    let warm = Instant::now();
    while warm.elapsed() < Duration::from_millis(millis / 4) {
        run();
    }
    let start = Instant::now();
    let mut passes = 0u64;
    while start.elapsed() < Duration::from_millis(millis) {
        for _ in 0..8 {
            run();
        }
        passes += 8;
    }
    let elapsed = start.elapsed().as_nanos();
    println!(
        "{name}-{n} {passes} {elapsed} {:.5}",
        elapsed as f64 / (passes as f64 * xs.len() as f64)
    );
}

fn main() {
    let ms = std::env::var("MORPHIQ_CDF_MS").map_or(100, |v| v.parse().unwrap());
    assert!(ms > 0);
    if let Some(path) = std::env::args().nth(1) {
        let mut xs = Vec::new();
        for line in std::fs::read_to_string(path).unwrap().lines() {
            let words: Vec<u64> = line
                .split_whitespace()
                .map(|s| s.parse().unwrap())
                .collect();
            assert_eq!(words.len(), 32);
            let row: Vec<_> = words[..16].iter().map(|&x| f64::from_bits(x)).collect();
            let mut out = [0.; 16];
            norm_cdf_slice(&row, &mut out);
            assert_eq!(out.map(f64::to_bits), &words[16..]);
            xs.extend(row);
        }
        assert!(!xs.is_empty());
        measure("trace", 16, &xs, ms);
    }
    let mut seed = 17u64;
    for (name, n) in [
        ("body", 16),
        ("outer", 16),
        ("mixed", 16),
        ("ordinary", 16),
        ("screened", 16),
        ("ordinary", 2),
        ("ordinary", 4),
        ("ordinary", 7),
        ("ordinary", 17),
        ("ordinary", 4096),
    ] {
        let input: Vec<_> = (0..n * (4096 / n))
            .map(|i| {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                let z = (seed >> 11) as f64 * f64::EPSILON - 1.;
                match name {
                    "body" => z * 0.65,
                    "outer" => z.signum() * (0.7 + z.abs() * 6.9),
                    "mixed" if i % 2 == 0 => z * 0.65,
                    "mixed" => z.signum() * (0.7 + z.abs() * 6.9),
                    "screened" => [-12., 0., 8.125, 0.125, -2., -9., 9., f64::INFINITY][i % 8],
                    _ => z * 4.,
                }
            })
            .collect();
        measure(name, n, &input, ms);
    }
}
