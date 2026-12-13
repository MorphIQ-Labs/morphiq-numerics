//! Compare the integer streams, jumps and unit uniforms with Coq
//! (`formal/binary64/RandomStreams.v`).
use super::{SplitMix64, String};
use crate::random::{Xoshiro256PlusPlus, normal_pair, unit_closed_open, unit_open};
use std::fmt::Write as _;
use std::vec::Vec;

fn hex(words: &[u64]) -> String {
    words
        .iter()
        .map(|w| std::format!("{w:016x}"))
        .collect::<Vec<_>>()
        .join(" ")
}

/// One stream seeded at `x`: its next state and output, both uniforms of that
/// output, and the xoshiro state `x` seeds.
fn splitmix(out: &mut String, x: u64) {
    let mut stream = SplitMix64::new(x);
    let word = stream.next_u64();
    // The state after one step is the seed advanced by the Weyl increment.
    let next = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    assert_eq!(stream, SplitMix64::new(next));
    let mut line = std::vec![
        next,
        word,
        unit_closed_open(word).to_bits(),
        unit_open(word).to_bits()
    ];
    line.extend(Xoshiro256PlusPlus::new(x).state());
    writeln!(out, "splitmix {x:016x} : {}", hex(&line)).unwrap();
}

/// Whether `state` is admitted, one step from it, and both jumps. The zero
/// state is refused; its steps and jumps are the zero state.
fn xoshiro(out: &mut String, state: [u64; 4]) {
    let mut line = Vec::new();
    match Xoshiro256PlusPlus::from_state(state) {
        Some(start) => {
            line.push(1);
            let mut next = start.clone();
            line.push(next.next_u64());
            line.extend(next.state());
            let mut jumped = start.clone();
            jumped.jump();
            line.extend(jumped.state());
            let mut far = start;
            far.long_jump();
            line.extend(far.state());
        }
        None => line.extend([0; 14]),
    }
    writeln!(out, "xoshiro {} : {}", hex(&state), hex(&line)).unwrap();
}

fn pair(out: &mut String, w1: u64, w2: u64) {
    let (c, s) = normal_pair(w1, w2);
    let line = [c.to_bits(), s.to_bits()];
    writeln!(out, "normal_pair {w1:016x} {w2:016x} : {}", hex(&line)).unwrap();
    let (c, s) = crate::fast::random::normal_pair(w1, w2);
    let line = [c.to_bits(), s.to_bits()];
    writeln!(out, "fast_normal_pair {w1:016x} {w2:016x} : {}", hex(&line)).unwrap();
}

pub(super) fn write(out: &mut String) {
    let mut rng = SplitMix64::new(0x7163_726f_7373_0029);
    for x in [0, 1, u64::MAX, 1 << 63, 0x9e37_79b9_7f4a_7c15] {
        splitmix(out, x);
        // States whose next step lands on an edge of the word.
        splitmix(out, x.wrapping_sub(0x9e37_79b9_7f4a_7c15));
    }
    for _ in 0..20_000 {
        splitmix(out, rng.next_u64());
    }
    xoshiro(out, [0; 4]);
    for bit in 0..256 {
        let mut state = [0; 4];
        state[bit / 64] = 1 << (bit % 64);
        xoshiro(out, state);
    }
    for _ in 0..1_000 {
        xoshiro(out, core::array::from_fn(|_| rng.next_u64()));
    }
    // The radius's extremes and one half; every octant boundary, its
    // neighbours and the smallest angles inside it.
    for w1 in [0, 1 << 12, 1 << 63, u64::MAX - (1 << 12), u64::MAX] {
        for octant in 0..8_u64 {
            let edge = octant << 61;
            for step in [0, 1, 2, 1 << 20, 1 << 27] {
                pair(out, w1, edge.wrapping_add(step << 11));
                pair(out, w1, edge.wrapping_sub((step + 1) << 11));
            }
        }
    }
    for _ in 0..3_000 {
        let w1 = rng.next_u64();
        pair(out, w1, rng.next_u64());
        // Angles where sine's rounding relies on the exhaustive check.
        let m = 30_000_000 + rng.next_u64() % 50_000_000;
        let octant = rng.next_u64() % 8;
        let k = (octant << 50) + if octant & 1 == 0 { m } else { (1 << 50) - m };
        pair(out, w1, k << 11);
    }
}
