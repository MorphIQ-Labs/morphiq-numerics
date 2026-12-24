//! Native diagnostic, not a CI timing gate. See docs/norm_inv.md.

use morphiq_numerics::{fast, normal};
use std::{hint::black_box, time::Instant};

type Scalar = fn(f64) -> f64;
type Slice = fn(&[f64], &mut [f64]);
type Entry = (&'static str, Scalar, Slice);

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
    // Keep even the fastest short-slice measurements in the millisecond
    // range. Every tier sees the same number of input words per pair.
    let runs = 2_097_152_usize.div_ceil(xs.len());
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
    if std::env::args().nth(1).as_deref() == Some("--sweep") {
        write_sweep();
        return;
    }
    measure(&[
        ("strong", normal::norm_inv, normal::norm_inv_slice),
        ("fast", fast::normal::norm_inv, fast::normal::norm_inv_slice),
    ]);
}

// The separate MPFR sweep uses the same input positions as the original
// consumer screen. Never include these checks in the timing loop.
fn write_sweep() {
    use std::io::Write;
    let mut seed = 1_u64;
    let inputs: Vec<_> = (0..400_000)
        .map(|i| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            if i % 4 == 0 {
                f64::from_bits(1 + seed % 0x3fb0_0000_0000_0000)
            } else {
                ((seed >> 11) as f64 + 0.5) * f64::EPSILON * 0.5
            }
        })
        .collect();
    let mut strong = vec![0.0; inputs.len()];
    let mut fast = vec![0.0; inputs.len()];
    normal::norm_inv_slice(&inputs, &mut strong);
    fast::normal::norm_inv_slice(&inputs, &mut fast);
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    for ((p, x), y) in inputs.into_iter().zip(strong).zip(fast) {
        assert_eq!(x.to_bits(), normal::norm_inv(p).to_bits());
        assert_eq!(y.to_bits(), fast::normal::norm_inv(p).to_bits());
        for word in [p, x, y] {
            out.write_all(&word.to_le_bytes()).unwrap();
        }
    }
    out.flush().unwrap();
}

// A consumer can compile this file as a module and supply a local
// comparator without making the reference crate depend on the consumer.
pub(crate) fn measure(entries: &[Entry]) {
    println!("region,n,mode,pair,tier,ns_per_value");
    for region in ["central", "uniform", "tail", "subnormal", "mixed"] {
        for n in [1, 7, 16, 257, 4096] {
            let xs = inputs(region, n);
            let mut out = vec![0.0; n];
            for &(_, f, batch) in entries {
                batch(&xs, &mut out);
                for (&x, &y) in xs.iter().zip(&out) {
                    assert_eq!(f(x).to_bits(), y.to_bits());
                }
            }
            for mode in ["map", "slice", "chain"] {
                if mode == "chain" && n != 4096 {
                    continue;
                }
                for pair in 0..=15 {
                    for j in 0..entries.len() {
                        let (name, f, batch) = entries[(pair + j) % entries.len()];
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
