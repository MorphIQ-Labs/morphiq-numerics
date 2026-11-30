//! Compare the public `eft` functions and unchecked `DoubleWord` operations,
//! NaN bits included, with Coq (`formal/binary64/EftNan.v`).
use super::{SplitMix64, String};
use crate::double_word::DoubleWord as Public;
use crate::eft::{fast_two_sum, two_prod, two_sum};
use std::fmt::Write as _;

/// Quiet and signaling NaNs of both signs, the infinities, overflowing and
/// underflowing magnitudes, zeros and ordinary numbers.
const SPECIAL: [u64; 14] = [
    0xffff_0101_0292_4925,
    0x7fff_7fef_ffff_ffff,
    0x7ff8_0000_0000_0000,
    0x7ff0_0000_0000_0042,
    0xfff0_0000_0000_0001,
    0x7ff0_0000_0000_0000,
    0xfff0_0000_0000_0000,
    0x7fef_ffff_ffff_ffff,
    0xffef_ffff_ffff_ffff,
    0,
    0x8000_0000_0000_0000,
    1,
    0x3ff8_0000_0000_0000,
    0xbc90_0000_0000_0000,
];

fn emit(out: &mut String, op: u8, words: [u64; 4]) {
    let w = words.map(f64::from_bits);
    let [a, b, ..] = w;
    let (h, l) = match op {
        0 => two_sum(a, b),
        1 => fast_two_sum(a, b),
        2 => two_prod(a, b),
        _ => Public::crosscheck_public(op, w).into(),
    };
    write!(out, "eft_public {op:016x}").unwrap();
    for w in words {
        write!(out, " {w:016x}").unwrap();
    }
    writeln!(out, " : {:016x} {:016x}", h.to_bits(), l.to_bits()).unwrap();
}

pub(super) fn write(out: &mut String) {
    let mut rng = SplitMix64::new(0x7163_726f_7373_0028);
    for op in 0..12_u8 {
        // Every ordered pair of special words, in the first two places and in
        // the first and third.
        for a in SPECIAL {
            for b in SPECIAL {
                emit(out, op, [a, b, SPECIAL[12], 0]);
                emit(out, op, [a, SPECIAL[13], b, 0]);
            }
        }
        // Special words in any places, among random ones.
        for _ in 0..2_000 {
            let words = core::array::from_fn(|_| {
                let pick = rng.next_u64();
                if pick.is_multiple_of(3) {
                    rng.next_u64()
                } else {
                    SPECIAL[(pick >> 8) as usize % SPECIAL.len()]
                }
            });
            emit(out, op, words);
        }
    }
}
