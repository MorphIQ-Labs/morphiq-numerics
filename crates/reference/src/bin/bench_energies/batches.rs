//! Batch workloads using the same worker protocol/timer as the single reductions.
use morphiq_numerics::reduce::{
    self, RowBatch, complex_energy_rows_into, dot_rows_into, max_abs_rows_into, sum_rows_into,
    sum_squares_rows_into,
};
use std::{hint::black_box, time::Instant};

use super::{Method, serve};

#[derive(Clone, Copy)]
enum Operation {
    Sum,
    Dot,
    Squares,
    Maximum,
    Complex,
}

struct Bank {
    real: Vec<f64>,
    imaginary: Vec<f64>,
    shared: Vec<f64>,
    rows: usize,
    columns: usize,
    column_major: bool,
}

impl Bank {
    fn new(rows: usize, columns: usize, column_major: bool, mixed: bool, seed: usize) -> Self {
        let mut real = vec![0.0; rows * columns];
        let mut imaginary = real.clone();
        for r in 0..rows {
            for c in 0..columns {
                let at = if column_major {
                    c * rows + r
                } else {
                    r * columns + c
                };
                let sign = if mixed && c % 2 == 1 { -1.0 } else { 1.0 };
                real[at] = sign
                    * (0.5
                        + f64::from(u16::try_from((r * 17 + c * 73 + seed * 19) % 1024).unwrap())
                            / 1024.0);
                imaginary[at] =
                    f64::from(u16::try_from((r * 31 + c * 11 + seed * 7) % 1024).unwrap()) / 1024.0;
            }
        }
        let shared = (0..columns)
            .map(|c| 0.5 + f64::from(u16::try_from((c * 13 + seed) % 128).unwrap()) / 128.0)
            .collect();
        Self {
            real,
            imaginary,
            shared,
            rows,
            columns,
            column_major,
        }
    }

    fn at(&self, r: usize, c: usize) -> usize {
        if self.column_major {
            c * self.rows + r
        } else {
            r * self.columns + c
        }
    }

    fn prepare(&self) -> Input<'_> {
        let view = if self.column_major {
            RowBatch::column_major
        } else {
            RowBatch::row_major
        };
        Input {
            bank: self,
            real: view(&self.real, self.rows, self.columns).unwrap(),
            imaginary: view(&self.imaginary, self.rows, self.columns).unwrap(),
        }
    }
}

struct Input<'a> {
    bank: &'a Bank,
    real: RowBatch<'a>,
    imaginary: RowBatch<'a>,
}

// Independent same-contract scalar fold for column-strided real data.
// Contiguous rows and complex component iterators use existing public APIs.
fn strided_scalar(bank: &Bank, row: usize, operation: Operation) -> f64 {
    if bank.columns == 0 {
        return 0.0;
    }
    let term = |c| {
        let x = bank.real[bank.at(row, c)];
        match operation {
            Operation::Sum => x,
            Operation::Dot => x * bank.shared[c],
            Operation::Squares => x * x,
            Operation::Maximum => x.abs(),
            Operation::Complex => unreachable!(),
        }
    };
    let mut total = term(0);
    for c in 1..bank.columns {
        let t = term(c);
        total = if matches!(operation, Operation::Maximum) {
            if t.is_nan() || t > total { t } else { total }
        } else {
            total + t
        };
    }
    if total.is_nan() {
        for c in 0..bank.columns {
            let x = bank.real[bank.at(row, c)];
            if x.is_nan() {
                return x;
            }
            if matches!(operation, Operation::Dot) && bank.shared[c].is_nan() {
                return bank.shared[c];
            }
        }
        f64::from_bits(0x7ff8_0000_0000_0000)
    } else {
        total
    }
}

fn row_call(real: &[f64], imaginary: &[f64], shared: &[f64], operation: Operation) -> f64 {
    match operation {
        Operation::Sum => reduce::sum(real),
        Operation::Dot => reduce::dot(real, shared),
        Operation::Squares => reduce::sum_squares(real),
        Operation::Maximum => reduce::max_abs(real),
        Operation::Complex => {
            reduce::complex_energy(real.iter().zip(imaginary).map(|(&re, &im)| [re, im]))
        }
    }
}

fn evaluate(
    input: &Input<'_>,
    out: &mut [f64],
    scratch: &mut [f64],
    operation: Operation,
    method: Method,
) {
    let bank = input.bank;
    if matches!(method, Method::Candidate) {
        match operation {
            Operation::Sum => sum_rows_into(input.real, out),
            Operation::Dot => dot_rows_into(input.real, &bank.shared, out),
            Operation::Squares => sum_squares_rows_into(input.real, out),
            Operation::Maximum => max_abs_rows_into(input.real, out),
            Operation::Complex => complex_energy_rows_into(input.real, input.imaginary, out),
        }
        .unwrap();
        return;
    }
    for (row, output) in out.iter_mut().enumerate() {
        *output = if matches!(method, Method::Composition) {
            let (real, imaginary) = scratch.split_at_mut(bank.columns);
            for c in 0..bank.columns {
                real[c] = bank.real[bank.at(row, c)];
                if matches!(operation, Operation::Complex) {
                    imaginary[c] = bank.imaginary[bank.at(row, c)];
                }
            }
            row_call(real, imaginary, &bank.shared, operation)
        } else if !bank.column_major {
            let range = row * bank.columns..(row + 1) * bank.columns;
            row_call(
                &bank.real[range.clone()],
                &bank.imaginary[range],
                &bank.shared,
                operation,
            )
        } else if matches!(operation, Operation::Complex) {
            reduce::complex_energy((0..bank.columns).map(|c| {
                let at = bank.at(row, c);
                [bank.real[at], bank.imaginary[at]]
            }))
        } else {
            strided_scalar(bank, row, operation)
        };
    }
}

pub(super) fn run(args: &[String]) -> Result<(), Box<dyn std::error::Error>> {
    let [operation, layout, columns, population, mode, rows] = args else {
        return Err("batch worker expects six arguments; use --help".into());
    };
    let operation = match operation.as_str() {
        "batch-sum" => Operation::Sum,
        "batch-dot" => Operation::Dot,
        "batch-squares" => Operation::Squares,
        "batch-maximum" => Operation::Maximum,
        "batch-complex" => Operation::Complex,
        _ => return Err("unknown batch operation".into()),
    };
    let column_major = match layout.as_str() {
        "row-major" => false,
        "column-major" => true,
        _ => return Err("unknown batch layout".into()),
    };
    let rows: usize = rows.parse()?;
    let columns: usize = columns.parse()?;
    if ![0, 1, 2, 3, 4, 7, 8, 9, 32].contains(&rows)
        || ![0, 1, 2, 7, 8, 9, 31, 32, 33, 256, 4096].contains(&columns)
    {
        return Err("shape is outside the declared benchmark inventory".into());
    }
    let mixed = match population.as_str() {
        "ordinary" => false,
        "mixed" => true,
        _ => return Err("unknown population".into()),
    };
    let chain = match mode.as_str() {
        "throughput" => false,
        "chain" => true,
        _ => return Err("unknown mode".into()),
    };
    let banks: Vec<_> = (0..8)
        .map(|seed| Bank::new(rows, columns, column_major, mixed, seed))
        .collect();
    // Admission is outside timing; the checked views are reused. Output and
    // vector-length validation in each public reduction remains inside timing.
    let inputs: Vec<_> = banks.iter().map(Bank::prepare).collect();
    let mut out = vec![0.0; rows];
    let mut scratch = vec![0.0; columns * 2];
    for (index, input) in inputs.iter().enumerate() {
        evaluate(input, &mut out, &mut scratch, operation, Method::Scalar);
        let expected: Vec<_> = out.iter().map(|x| x.to_bits()).collect();
        for method in [Method::Candidate, Method::Composition] {
            evaluate(input, &mut out, &mut scratch, operation, method);
            assert_eq!(
                out.iter().map(|x| x.to_bits()).collect::<Vec<_>>(),
                expected
            );
        }
        println!("ENERGY observe {index} {expected:016x?}");
    }
    serve(|method, count| {
        let mut index = 0;
        let mut checksum = 0;
        let start = Instant::now();
        for i in 0..count {
            evaluate(
                black_box(&inputs[index]),
                black_box(&mut out),
                black_box(&mut scratch),
                operation,
                method,
            );
            let result = black_box(out.as_slice());
            let bits = result
                .first()
                .copied()
                .unwrap_or(0.0)
                .to_bits()
                .rotate_left(17)
                ^ result.last().copied().unwrap_or(0.0).to_bits();
            checksum ^= bits;
            index = if chain {
                usize::try_from((bits >> 13) & 7).unwrap()
            } else {
                (i + 1) % inputs.len()
            };
        }
        (start.elapsed().as_nanos(), black_box(checksum))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_batch_comparator_preserves_the_same_output_bits() {
        for rows in [0, 1, 3, 8, 9] {
            for columns in [0, 1, 7, 32] {
                for column_major in [false, true] {
                    let mut bank = Bank::new(rows, columns, column_major, true, 0);
                    if !bank.real.is_empty() {
                        bank.real[0] = f64::from_bits(0xfff0_0000_0000_0042);
                    }
                    let input = bank.prepare();
                    let mut out = vec![0.0; rows];
                    let mut scratch = vec![0.0; columns * 2];
                    for operation in [
                        Operation::Sum,
                        Operation::Dot,
                        Operation::Squares,
                        Operation::Maximum,
                        Operation::Complex,
                    ] {
                        evaluate(&input, &mut out, &mut scratch, operation, Method::Scalar);
                        let expected: Vec<_> = out.iter().map(|x| x.to_bits()).collect();
                        for method in [Method::Candidate, Method::Composition] {
                            evaluate(&input, &mut out, &mut scratch, operation, method);
                            assert_eq!(
                                out.iter().map(|x| x.to_bits()).collect::<Vec<_>>(),
                                expected
                            );
                        }
                    }
                }
            }
        }
    }
}
