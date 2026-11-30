//! Compare `ulp`, `ordered_bits` and `ulps_between` with Coq
//! (`formal/binary64/UlpOps.v`).
use super::{SplitMix64, String};
use crate::ulp::{ordered_bits, ulp, ulps_between};
use std::fmt::Write as _;

fn emit(out: &mut String, a: u64, b: u64) {
    let (x, y) = (f64::from_bits(a), f64::from_bits(b));
    let between = ulps_between(x, y);
    writeln!(
        out,
        "ulp {a:016x} {b:016x} : {:016x} {:016x} {:016x} {:016x}",
        ulp(x).to_bits(),
        ordered_bits(x).cast_unsigned(),
        u64::from(between.is_some()),
        between.unwrap_or(0)
    )
    .unwrap();
}

pub(super) fn write(out: &mut String) {
    let mut rng = SplitMix64::new(0x7163_726f_7373_0027);
    // Both ends of every binade of both signs, infinities and NaNs included.
    for biased in 0..2048_u64 {
        for fraction in [0, 1, (1 << 52) - 1] {
            for sign in [0, 1_u64 << 63] {
                let a = sign | (biased << 52) | fraction;
                emit(out, a, rng.next_u64());
            }
        }
    }
    // Any words, and neighbours across both signed zeros.
    for _ in 0..20_000 {
        let a = rng.next_u64();
        emit(out, a, rng.next_u64());
        let near = rng.next_u64() % 5;
        emit(out, a, a.wrapping_add(near).wrapping_sub(2));
        emit(out, near, (1 << 63) | (rng.next_u64() % 5));
    }
}
