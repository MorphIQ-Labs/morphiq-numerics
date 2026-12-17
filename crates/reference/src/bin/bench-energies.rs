//! Native workload worker for scripts/bench_energy/run.py; never a CI timing gate.
use morphiq_numerics::reduce::{complex_energy, distance_energy, sum, sum_squares};
use std::{
    hint::black_box,
    io::{self, BufRead, Write},
    time::Instant,
};

#[path = "bench_energies/batches.rs"]
mod batches;

#[derive(Clone, Copy)]
struct Complex {
    re: f64,
    im: f64,
}

struct Bank {
    x: Vec<f64>,
    y: Vec<f64>,
    pairs: Vec<[f64; 2]>,
    typed: Vec<Complex>,
}

impl Bank {
    fn new(n: usize, seed: usize, near: bool) -> Self {
        // Exact dyadic, bounded synthetic values; no platform math or PRNG.
        let x: Vec<_> = (0..n)
            .map(|i| f64::from(u16::try_from((i * 73 + seed * 19) % 1024).unwrap()) / 1024.0 + 0.5)
            .collect();
        let y: Vec<_> = x
            .iter()
            .enumerate()
            .map(|(i, &x)| {
                if near {
                    x.next_up()
                } else {
                    f64::from(u16::try_from((i * 31 + seed * 11) % 1024).unwrap()) / 1024.0
                }
            })
            .collect();
        let pairs = x.iter().zip(&y).map(|(&x, &y)| [x, y]).collect();
        let typed = x
            .iter()
            .zip(&y)
            .map(|(&re, &im)| Complex { re, im })
            .collect();
        Self { x, y, pairs, typed }
    }
}

#[derive(Clone, Copy)]
enum Operation {
    Distance,
    Complex,
}

#[derive(Clone, Copy)]
enum Layout {
    Split,
    Pairs,
    Typed,
}

#[derive(Clone, Copy)]
enum Method {
    Candidate,
    Scalar,
    Composition,
}

fn defined(value: f64, x: &[f64], y: &[f64]) -> f64 {
    if !value.is_nan() {
        return value;
    }
    for (&x, &y) in x.iter().zip(y) {
        if x.is_nan() {
            return x;
        }
        if y.is_nan() {
            return y;
        }
    }
    f64::from_bits(0x7ff8_0000_0000_0000)
}

// Independent mathematical reference, not a numerical oracle. Each product and
// addition rounds separately, with the same first-term initialization as the API.
fn scalar_distance(bank: &Bank) -> [f64; 2] {
    assert_eq!(bank.x.len(), bank.y.len());
    let Some((&x, &y)) = bank.x.first().zip(bank.y.first()) else {
        return [0.0; 2];
    };
    let d = x - y;
    let (mut distance, mut energy) = (d * d, y * y);
    for (&x, &y) in bank.x[1..].iter().zip(&bank.y[1..]) {
        let d = x - y;
        distance += d * d;
        energy += y * y;
    }
    [
        defined(distance, &bank.x, &bank.y),
        defined(energy, &bank.y, &bank.y),
    ]
}

fn scalar_complex(pairs: impl Iterator<Item = [f64; 2]>) -> f64 {
    let mut total = None;
    let mut first_nan = None;
    for [re, im] in pairs {
        let term = re * re + im * im;
        if term.is_nan() && first_nan.is_none() {
            if re.is_nan() {
                first_nan = Some(re.to_bits());
            } else if im.is_nan() {
                first_nan = Some(im.to_bits());
            }
        }
        total = Some(match total {
            None => term,
            Some(sum) => sum + term,
        });
    }
    let total: f64 = total.unwrap_or(0.0);
    if total.is_nan() {
        f64::from_bits(first_nan.unwrap_or(0x7ff8_0000_0000_0000))
    } else {
        total
    }
}

fn evaluate(
    bank: &Bank,
    scratch: &mut [f64],
    operation: Operation,
    layout: Layout,
    method: Method,
) -> [f64; 2] {
    match (operation, method) {
        (Operation::Distance, Method::Candidate) => {
            let pair = distance_energy(&bank.x, &bank.y).unwrap();
            [pair.squared_distance, pair.reference_energy]
        }
        (Operation::Distance, Method::Scalar) => scalar_distance(bank),
        (Operation::Distance, Method::Composition) => {
            for ((d, &x), &y) in scratch.iter_mut().zip(&bank.x).zip(&bank.y) {
                *d = x - y;
            }
            [
                defined(sum_squares(scratch), &bank.x, &bank.y),
                sum_squares(&bank.y),
            ]
        }
        (Operation::Complex, Method::Candidate) => [
            match layout {
                Layout::Split => {
                    complex_energy(bank.x.iter().zip(&bank.y).map(|(&re, &im)| [re, im]))
                }
                Layout::Pairs => complex_energy(bank.pairs.iter().copied()),
                Layout::Typed => complex_energy(bank.typed.iter().map(|z| [z.re, z.im])),
            },
            0.0,
        ],
        (Operation::Complex, Method::Scalar) => [
            match layout {
                Layout::Split => {
                    scalar_complex(bank.x.iter().zip(&bank.y).map(|(&re, &im)| [re, im]))
                }
                Layout::Pairs => scalar_complex(bank.pairs.iter().copied()),
                Layout::Typed => scalar_complex(bank.typed.iter().map(|z| [z.re, z.im])),
            },
            0.0,
        ],
        (Operation::Complex, Method::Composition) => {
            match layout {
                Layout::Split => {
                    for ((out, &re), &im) in scratch.iter_mut().zip(&bank.x).zip(&bank.y) {
                        *out = re * re + im * im;
                    }
                }
                Layout::Pairs => {
                    for (out, &[re, im]) in scratch.iter_mut().zip(&bank.pairs) {
                        *out = re * re + im * im;
                    }
                }
                Layout::Typed => {
                    for (out, z) in scratch.iter_mut().zip(&bank.typed) {
                        *out = z.re * z.re + z.im * z.im;
                    }
                }
            }
            [defined(sum(scratch), &bank.x, &bank.y), 0.0]
        }
    }
}

fn measure(
    banks: &[Bank],
    scratch: &mut [f64],
    operation: Operation,
    layout: Layout,
    method: Method,
    chain: bool,
    count: usize,
) -> (u128, u64) {
    let mut index = 0;
    let mut checksum = 0;
    let start = Instant::now();
    for i in 0..count {
        let result = black_box(evaluate(
            black_box(&banks[index]),
            black_box(scratch),
            operation,
            layout,
            method,
        ));
        let bits = result[0].to_bits().rotate_left(17) ^ result[1].to_bits();
        checksum ^= bits;
        // A real result-dependent address chain, always in the declared bank.
        // Matching output bits imply identical feedback inputs for every method.
        index = if chain {
            usize::try_from((bits >> 13) & 7).unwrap()
        } else {
            (i + 1) % banks.len()
        };
    }
    (start.elapsed().as_nanos(), black_box(checksum))
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let before_end = args.iter().take_while(|arg| *arg != "--");
    if before_end.clone().any(|arg| arg == "--help") {
        println!(
            "bench-energies [--] distance|complex split|pairs|typed LENGTH ordinary|near throughput|chain\n\
                  bench-energies [--] batch-sum|batch-dot|batch-squares|batch-maximum|batch-complex row-major|column-major COLUMNS ordinary|mixed throughput|chain ROWS\n\
                  Reads 'candidate|scalar|composition ITERATIONS' or 'quit' from stdin.\n\
                  This worker emits native samples; scripts/bench_energy/run.py owns the protocol."
        );
        return Ok(());
    }
    if before_end.clone().any(|arg| arg == "--version") {
        println!("bench-energies {}", env!("CARGO_PKG_VERSION"));
        return Ok(());
    }
    let args = args
        .strip_prefix(&[std::string::String::from("--")])
        .unwrap_or(&args);
    if args.first().is_some_and(|arg| arg.starts_with("batch-")) {
        return batches::run(args);
    }
    let [operation, layout, n, population, mode] = args else {
        return Err("expected five workload arguments; use --help".into());
    };
    let operation = match operation.as_str() {
        "distance" => Operation::Distance,
        "complex" => Operation::Complex,
        _ => return Err("unknown operation".into()),
    };
    let layout = match layout.as_str() {
        "split" => Layout::Split,
        "pairs" if matches!(operation, Operation::Complex) => Layout::Pairs,
        "typed" if matches!(operation, Operation::Complex) => Layout::Typed,
        _ => return Err("unsupported operation/layout combination".into()),
    };
    let n: usize = n.parse()?;
    // Harness-only inventory, not a library input limit.
    if ![0, 1, 2, 7, 8, 9, 31, 32, 33, 256, 4096].contains(&n) {
        return Err("length is outside the declared benchmark inventory".into());
    }
    let near = match population.as_str() {
        "ordinary" => false,
        "near" => true,
        _ => return Err("unknown population".into()),
    };
    let chain = match mode.as_str() {
        "throughput" => false,
        "chain" => true,
        _ => return Err("unknown mode".into()),
    };
    let banks: Vec<_> = (0..8).map(|seed| Bank::new(n, seed, near)).collect();
    let mut scratch = vec![0.0; n];
    for (index, bank) in banks.iter().enumerate() {
        let expected =
            evaluate(bank, &mut scratch, operation, layout, Method::Scalar).map(f64::to_bits);
        for method in [Method::Candidate, Method::Composition] {
            assert_eq!(
                evaluate(bank, &mut scratch, operation, layout, method).map(f64::to_bits),
                expected,
                "observation mismatch for bank {index}",
            );
        }
        println!(
            "ENERGY observe {index} {:016x} {:016x}",
            expected[0], expected[1]
        );
    }
    serve(|method, count| {
        measure(
            &banks,
            &mut scratch,
            operation,
            layout,
            method,
            chain,
            count,
        )
    })
}

fn serve(
    mut measure: impl FnMut(Method, usize) -> (u128, u64),
) -> Result<(), Box<dyn std::error::Error>> {
    println!("ENERGY ready");
    io::stdout().flush()?;
    for line in io::stdin().lock().lines() {
        let line = line?;
        if line == "quit" {
            break;
        }
        let (method, count) = line.split_once(' ').ok_or("expected METHOD ITERATIONS")?;
        let method = match method {
            "candidate" => Method::Candidate,
            "scalar" => Method::Scalar,
            "composition" => Method::Composition,
            _ => return Err("unknown method".into()),
        };
        let count: usize = count.parse()?;
        if count == 0 {
            return Err("iteration count must be positive".into());
        }
        let (ns, checksum) = measure(method, count);
        println!("ENERGY sample {count} {ns} {checksum:016x}");
        io::stdout().flush()?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_layouts_and_comparators_have_the_same_bits() {
        for n in [0, 1, 2, 8, 33, 256] {
            let mut bank = Bank::new(n, 0, false);
            if n > 1 {
                bank.x[1] = f64::from_bits(0x7ff0_0000_0000_0042);
                bank.pairs[1][0] = bank.x[1];
                bank.typed[1].re = bank.x[1];
            }
            let mut scratch = vec![0.0; n];
            for operation in [Operation::Distance, Operation::Complex] {
                let expected = evaluate(
                    &bank,
                    &mut scratch,
                    operation,
                    Layout::Split,
                    Method::Scalar,
                )
                .map(f64::to_bits);
                for layout in [Layout::Split, Layout::Pairs, Layout::Typed] {
                    for method in [Method::Candidate, Method::Scalar, Method::Composition] {
                        assert_eq!(
                            evaluate(&bank, &mut scratch, operation, layout, method)
                                .map(f64::to_bits),
                            expected,
                        );
                    }
                }
            }
        }
    }
}
