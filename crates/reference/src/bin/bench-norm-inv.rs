//! Native diagnostic, not a CI timing gate. See docs/norm_inv.md.

use morphiq_numerics::{fast, normal};
use std::{hint::black_box, time::Instant};

type Scalar = fn(f64) -> f64;
type Slice = fn(&[f64], &mut [f64]);

fn inputs(region: &str, n: usize) -> Vec<f64> {
    let mut seed = 1_u64;
    (0..n)
        .map(|i| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let unit = f64::from_bits(1.0_f64.to_bits() | (seed >> 12)) - 1.0;
            let region = if region == "mixed" {
                ["central", "tail", "subnormal", "uniform"][i % 4]
            } else {
                region
            };
            match region {
                "central" => 0.125 + 0.75 * unit,
                "tail" => f64::from_bits(1 + seed % (0.125_f64.to_bits() - 1)),
                "subnormal" => f64::from_bits((seed >> 12) | 1),
                "uniform" => unit,
                _ => unreachable!(),
            }
        })
        .collect()
}

fn sample(mode: &str, f: Scalar, batch: Slice, xs: &[f64], out: &mut [f64]) -> f64 {
    let runs = 65536_usize.div_ceil(xs.len());
    let mut previous = 0_u64;
    let start = Instant::now();
    for _ in 0..runs {
        match mode {
            "slice" => batch(black_box(xs), black_box(out)),
            "map" => {
                for (&p, y) in black_box(xs).iter().zip(black_box(&mut *out)) {
                    *y = f(p);
                }
            }
            "chain" => {
                for &p in black_box(xs) {
                    // Keep the data dependency but not a tier-dependent
                    // workload. The zero mask is opaque to the compiler.
                    let arg = p.to_bits() ^ (previous & black_box(0_u64));
                    previous = f(f64::from_bits(arg)).to_bits();
                }
            }
            _ => unreachable!(),
        }
    }
    black_box((previous, out));
    start.elapsed().as_secs_f64() * 1e9 / (runs * xs.len()) as f64
}

fn main() {
    let entries: [(&str, Scalar, Slice); 2] = [
        ("strong", normal::norm_inv, normal::norm_inv_slice),
        ("fast", fast::normal::norm_inv, fast::normal::norm_inv_slice),
    ];
    println!("region,n,mode,pair,tier,ns_per_value");
    for region in ["central", "uniform", "tail", "subnormal", "mixed"] {
        for n in [1, 7, 16, 257, 4096] {
            let xs = inputs(region, n);
            let mut out = vec![0.0; n];
            for mode in ["map", "slice", "chain"] {
                if mode == "chain" && n != 4096 {
                    continue;
                }
                for pair in 0..=15 {
                    for j in 0..2 {
                        let (name, f, batch) = entries[(pair + j) % 2];
                        let ns = sample(mode, f, batch, &xs, &mut out);
                        if pair != 0 {
                            println!("{region},{n},{mode},{pair},{name},{ns}");
                        }
                    }
                }
            }
        }
    }
}
