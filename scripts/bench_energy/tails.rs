//! Same-contract regression screen, not a competitor qualification worker.
#![forbid(unsafe_code)]

use std::{hint::black_box, time::Instant};

struct Bank {
    x: Vec<f64>,
    y: Vec<f64>,
    pairs: Vec<[f64; 2]>,
}

impl Bank {
    fn new(n: usize, seed: usize, region: &str) -> Self {
        let mut x = Vec::with_capacity(n);
        let mut y = Vec::with_capacity(n);
        for i in 0..n {
            let a = ((73 * i + 19 * seed) % 1024) as f64 / 1024.0 + 0.5;
            let b = ((31 * i + 11 * seed) % 1024) as f64 / 1024.0;
            let (a, b) = match region {
                "near" => (a, a.next_up()),
                "tiny" => (a * f64::from_bits(510 << 52), b * f64::from_bits(510 << 52)),
                "overflow" if i == n - 1 => (a, f64::MAX),
                "nan" if i == n / 2 => (f64::from_bits(0x7ff8_0000_0000_002a), b),
                _ => (a, b),
            };
            x.push(a);
            y.push(b);
        }
        let pairs = x.iter().zip(&y).map(|(&a, &b)| [a, b]).collect();
        Self { x, y, pairs }
    }
}

type Kernel = fn(&Bank) -> [u64; 2];

macro_rules! kernels {
    ($lib:ident) => {
        [
            |bank| {
                let p = $lib::fast::reduce::distance_energy(&bank.x, &bank.y).unwrap();
                [p.squared_distance.to_bits(), p.reference_energy.to_bits()]
            },
            |bank| [$lib::fast::reduce::complex_energy(&bank.pairs).to_bits(), 0],
        ]
    };
}

fn sample(f: Kernel, banks: &[Bank; 8], count: usize, chain: bool) -> f64 {
    let mut index = 0;
    let start = Instant::now();
    for i in 0..count {
        let [a, b] = black_box(f(&banks[index]));
        index = if chain {
            ((a ^ b).rotate_left(29) as usize) & 7
        } else {
            (i + 1) & 7
        };
    }
    start.elapsed().as_nanos() as f64 / count as f64
}

fn main() -> Result<(), &'static str> {
    match std::env::args().skip(1).collect::<Vec<_>>().as_slice() {
        [arg] if arg == "--help" => return Ok(println!("tails --measure | --version | --help")),
        [arg] if arg == "--version" => return Ok(println!("tails 1")),
        [arg] if arg == "--measure" => {}
        _ => return Err("expected --measure; see --help"),
    }
    let methods: [[Kernel; 2]; 2] = [kernels!(baseline), kernels!(candidate)];
    println!("region,n,kernel,mode,round,baseline_ns,candidate_ns");
    for region in ["ordinary", "near", "tiny", "overflow", "nan"] {
        for n in [
            7, 8, 9, 15, 16, 17, 18, 23, 24, 25, 31, 32, 33, 34, 63, 64, 65, 255, 256, 257, 1024,
            4096,
        ] {
            if region != "ordinary" && ![17, 256, 4096].contains(&n) {
                continue;
            }
            let banks = std::array::from_fn(|i| Bank::new(n, i, region));
            for (k, name) in ["distance", "complex"].iter().enumerate() {
                let functions = methods.map(|m| m[k]);
                for bank in &banks {
                    assert_eq!(
                        functions[0](bank),
                        functions[1](bank),
                        "{name}/{region}/{n}"
                    );
                }
                let count = 4_000_000 / (n + 32);
                for mode in ["throughput", "chain"] {
                    let measure = |i: usize| sample(functions[i], &banks, count, mode == "chain");
                    for round in 0..=20 {
                        let mut times = [0.0; 2];
                        for i in [round % 2, 1 - round % 2] {
                            times[i] = measure(i);
                        }
                        if round != 0 {
                            println!(
                                "{region},{n},{name},{mode},{round},{},{}",
                                times[0], times[1]
                            );
                        }
                    }
                }
            }
        }
    }
    Ok(())
}
