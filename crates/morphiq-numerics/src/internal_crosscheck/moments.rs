//! Compare the checked double-word operations and `Moments2` with Coq
//! (`formal/binary64/CheckedOps.v`, `formal/ln/Moments2Ops.v`).
use super::{DoubleWord, SplitMix64, String};
use crate::double_word::{CheckError, Hypothesis};
use crate::reduce::{MomentEstimate, Moments2, MomentsError};
use std::fmt::Write as _;
use std::vec::Vec;

fn check_code(e: CheckError) -> u64 {
    match e {
        CheckError::InvalidOperand => 10,
        CheckError::DivisionByZero => 11,
        CheckError::OutsideProvenDomain(h) => match h {
            Hypothesis::Magnitude => 12,
            Hypothesis::ProductUnderflow => 13,
            Hypothesis::QuotientRange => 14,
            Hypothesis::ZeroResult => 15,
        },
    }
}

fn code<T>(r: &Result<T, MomentsError>) -> u64 {
    match r {
        Ok(_) => 0,
        Err(MomentsError::NonFiniteSample) => 1,
        Err(MomentsError::CountOverflow) => 2,
        Err(MomentsError::Empty) => 3,
        Err(MomentsError::InsufficientSamples) => 4,
        Err(MomentsError::Range) => 5,
        Err(MomentsError::Arithmetic(e)) => check_code(*e),
    }
}

/// A word near the screens' boundaries: a chosen binade with a plain, full or
/// random significand, either sign; sometimes zero or not finite.
fn word(rng: &mut SplitMix64) -> f64 {
    const BINADES: [i32; 26] = [
        -1074, -1023, -1022, -1000, -970, -969, -968, -600, -538, -537, -485, -459, -458, -1, 0,
        53, 457, 458, 507, 508, 994, 1016, 1018, 1020, 1021, 1023,
    ];
    let pick = rng.next_u64();
    match pick % 24 {
        0 => 0.0,
        1 => -0.0,
        2 => f64::INFINITY,
        3 => f64::NAN,
        _ => {
            let e = BINADES[(pick >> 8) as usize % BINADES.len()];
            let fraction = match (pick >> 20) % 3 {
                0 => 0,
                1 => (1 << 52) - 1,
                _ => rng.next_u64() >> 12,
            };
            let magnitude = if e < -1022 {
                1 + (fraction >> 40)
            } else {
                (u64::from((e + 1023).unsigned_abs()) << 52) | fraction
            };
            f64::from_bits(magnitude | ((pick >> 40) << 63))
        }
    }
}

/// A word pair: usually a normalized double word, sometimes arbitrary.
fn pair(rng: &mut SplitMix64) -> [f64; 2] {
    let hi = word(rng);
    let pick = rng.next_u64();
    let lo = match pick % 4 {
        0 => 0.0,
        1 => word(rng),
        _ => hi * f64::from_bits((1023 - 54 - ((pick >> 8) % 60)) << 52),
    };
    [hi, lo]
}

fn emit_checked(out: &mut String, words: [f64; 4]) {
    for op in 0..9_u8 {
        write!(out, "checked_op {op:016x}").unwrap();
        for w in words {
            write!(out, " {:016x}", w.to_bits()).unwrap();
        }
        let (c, h, l) = match DoubleWord::crosscheck_checked(op, words) {
            Ok(z) => (0, z.hi().to_bits(), z.lo().to_bits()),
            Err(e) => (check_code(e), 0, 0),
        };
        writeln!(out, " : {c:016x} {h:016x} {l:016x}").unwrap();
    }
}

fn readout(out: &mut String, r: Result<MomentEstimate, MomentsError>) {
    let (v, e) = r.map_or((0, 0), |r| {
        (r.value().to_bits(), r.absolute_error().to_bits())
    });
    write!(out, " {:016x} {v:016x} {e:016x}", code(&r)).unwrap();
}

/// Push `xs` and `ys` into two accumulators, merge the second with itself
/// `doublings` times, merge it into the first, and read everything.
fn emit_moments(out: &mut String, doublings: u64, xs: &[f64], ys: &[f64]) {
    write!(out, "moments {doublings:016x} {:016x}", xs.len() as u64).unwrap();
    for x in xs.iter().chain(ys) {
        write!(out, " {:016x}", x.to_bits()).unwrap();
    }
    out.push_str(" :");
    let build = |out: &mut String, values: &[f64]| {
        let mut m = Moments2::new();
        for &x in values {
            let r = m.push(x);
            write!(out, " {:016x}", code(&r)).unwrap();
        }
        m
    };
    let mut a = build(out, xs);
    let mut b = build(out, ys);
    for _ in 0..doublings {
        let copy = b;
        let r = b.merge(&copy);
        write!(out, " {:016x}", code(&r)).unwrap();
    }
    for m in [a, b] {
        for w in m.crosscheck_words() {
            write!(out, " {w:016x}").unwrap();
        }
        readout(out, m.mean());
        readout(out, m.variance());
        readout(out, m.standard_error());
    }
    let r = a.merge(&b);
    write!(out, " {:016x}", code(&r)).unwrap();
    for w in a.crosscheck_words() {
        write!(out, " {w:016x}").unwrap();
    }
    readout(out, a.mean());
    readout(out, a.variance());
    readout(out, a.standard_error());
    out.push('\n');
}

fn samples(rng: &mut SplitMix64) -> Vec<f64> {
    let pick = rng.next_u64();
    let n = (pick % 7) as usize;
    let family = (pick >> 8) % 6;
    let shared = word(rng);
    (0..n)
        .map(|_| {
            let r = rng.next_u64();
            let unit = (r >> 11) as f64 * f64::from_bits((1023 - 53) << 52);
            match family {
                0 => shared,
                1 => 1e15 + (r % 17) as f64 * 0.125,
                2 => (unit - 0.5) * 1e3,
                3 => (unit - 0.5) * f64::from_bits((1023 + (pick >> 16) % 900 - 450) << 52),
                4 => word(rng),
                _ => {
                    if r & 1 == 0 {
                        shared
                    } else {
                        -shared
                    }
                }
            }
        })
        .collect()
}

pub(super) fn write(out: &mut String) {
    let mut rng = SplitMix64::new(0x7163_726f_7373_0026);
    for _ in 0..3000 {
        let [a, b] = pair(&mut rng);
        let [c, d] = pair(&mut rng);
        emit_checked(out, [a, b, c, d]);
        // Opposite operands, where the exact sum is zero.
        emit_checked(out, [a, b, -a, -b]);
    }
    for _ in 0..1500 {
        let xs = samples(&mut rng);
        let ys = samples(&mut rng);
        emit_moments(out, 0, &xs, &ys);
        let doublings = [1, 3, 52, 53][(rng.next_u64() % 4) as usize];
        emit_moments(out, doublings, &xs, &ys);
    }
}
