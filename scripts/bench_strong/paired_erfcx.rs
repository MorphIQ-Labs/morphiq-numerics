//! Paired public erfcx_slice comparison of two builds linked into one process.
use before::random::{SplitMix64, unit_closed_open};
use std::{hint::black_box, time::Instant};

fn bank(name: &str) -> Vec<f64> {
    let seed = format!("erfcx/{name}")
        .bytes()
        .fold(0xcbf2_9ce4_8422_2325_u64, |h, b| {
            (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3)
        });
    let mut rng = SplitMix64::new(seed);
    let edge = [
        f64::from_bits(0xfff0_0000_0000_0001),
        -0.,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::MAX,
        16.,
        -0.5,
        512.,
        -2.,
        0.,
        f64::from_bits(0x7ff8_dead_beef_cafe),
    ];
    (0..4096)
        .map(|i| {
            let u = unit_closed_open(rng.next_u64());
            let regions = [
                -5. + 4.5 * u,
                -0.5 + 16.5 * u,
                16. + 496. * u,
                512. + 4096. * u,
            ];
            match name {
                "pricing" => -5. + 35. * u,
                "dense" => regions[i % 4],
                "clustered" => regions[(i / 128) % 4],
                "skew" => regions[1 + usize::from(i % 64 == 1)],
                "reflection" => regions[0],
                "table" => regions[1],
                "asymptotic" => regions[2],
                "reciprocal" => regions[3],
                "special" => edge[i % edge.len()],
                "subnormal" => {
                    f64::from_bits(0x7fc2_0dd7_5042_9b6e + rng.next_u64() % 0x002d_f228_afbd_6491)
                }
                "raw" => f64::from_bits(rng.next_u64()),
                _ => unreachable!(),
            }
        })
        .collect()
}

fn main() {
    let check = std::env::args().nth(1).as_deref() == Some("--check");
    let modes = [before::normal::erfcx_slice, after::normal::erfcx_slice];
    for name in [
        "pricing",
        "dense",
        "table",
        "reflection",
        "asymptotic",
        "reciprocal",
        "clustered",
        "skew",
        "special",
        "subnormal",
        "raw",
    ] {
        let xs = bank(name);
        let scalar: Vec<_> = xs
            .iter()
            .map(|&x| before::normal::erfcx(x).to_bits())
            .collect();
        for &n in if name == "pricing" {
            &[1, 8, 13, 64, 255, 256, 257, 511, 512, 513, 769, 4096][..]
        } else {
            &[4096][..]
        } {
            let len = xs.len() / n * n;
            let mut out = vec![f64::NAN; len];
            for op in modes {
                for (x, y) in xs.chunks_exact(n).zip(out.chunks_exact_mut(n)) {
                    y.fill(f64::from_bits(0xdead_beef_dead_beef));
                    op(x, y);
                }
                assert!(
                    out.iter()
                        .map(|y| y.to_bits())
                        .eq(scalar[..len].iter().copied()),
                    "{name} {n}"
                );
            }
            if check {
                println!("{name},{n},{len}");
                for (x, y) in xs.iter().zip(&out) {
                    println!("{:016x} {:016x}", x.to_bits(), y.to_bits());
                }
                continue;
            }
            for round in 0..=11 {
                for j in 0..2 {
                    let mode = (round + j) % 2;
                    let op = modes[mode];
                    let passes = 32;
                    let t = Instant::now();
                    for _ in 0..passes {
                        for (x, y) in black_box(&xs).chunks_exact(n).zip(out.chunks_exact_mut(n)) {
                            op(x, y);
                        }
                        black_box(&out);
                    }
                    let elapsed = t.elapsed().as_nanos();
                    println!("{name},{n},{round},{mode},{elapsed},{passes},{len}");
                }
            }
        }
    }
}
