//! Compare the integer streams, jumps and unit uniforms with Coq
//! (`formal/binary64/RandomStreams.v`).
use super::{SplitMix64, String};
use crate::random::{Xoshiro256PlusPlus, unit_closed_open, unit_open};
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
}
