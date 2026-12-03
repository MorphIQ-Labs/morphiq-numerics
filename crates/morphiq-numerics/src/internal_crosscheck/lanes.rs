//! Compare the lane kernels with Coq's lane model (`formal/binary64/LaneModel.v`,
//! `formal/exp/LaneExp.v`): each line is one chunk of a backend's width, the
//! arguments of its lanes and the words the kernel returns for them. The Coq
//! model runs the same chunk and must return the same words.
//!
//! Every backend this host has is run, so the widths present in the corpus
//! are the widths of the host's backends (2 on SSE2, 4 on AVX2, 8 on AVX-512F).
use super::{SplitMix64, String, stage_argument, unit};
use crate::lanes::{Kernel, chunks};
use core::fmt::Write as _;
use morphiq_numerics_arch::Simd;
use std::vec;
use std::vec::Vec;

/// One line: the kernel's name, the chunk's arguments, then the words
/// `chunks` returns for them on backend `k`.
fn line<G: Kernel, K: Simd>(out: &mut String, name: &str, k: K, xs: &[f64]) {
    let mut ys = vec![0.0; xs.len()];
    assert_eq!(chunks::<G, K>(k, xs, &mut ys), xs.len());
    out.push_str(name);
    for x in xs {
        write!(out, " {:016x}", x.to_bits()).unwrap();
    }
    out.push_str(" :");
    for y in &ys {
        write!(out, " {:016x}", y.to_bits()).unwrap();
    }
    out.push('\n');
}

/// Every chunk of `pool` on every backend of this host, widest last.
fn backends<G: Kernel>(out: &mut String, name: &str, pool: &[f64]) {
    fn run<G: Kernel, K: Simd>(out: &mut String, name: &str, k: K, pool: &[f64]) {
        for chunk in pool.chunks_exact(K::LANES) {
            line::<G, K>(out, name, k, chunk);
        }
    }
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    {
        use morphiq_numerics_arch::{Avx2, Avx512, Sse2};
        run::<G, _>(out, name, Sse2::new(), pool);
        if let Some(k) = Avx2::try_new() {
            run::<G, _>(out, name, k, pool);
        }
        if let Some(k) = Avx512::try_new() {
            run::<G, _>(out, name, k, pool);
        }
    }
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    {
        use morphiq_numerics_arch::Neon;
        run::<G, _>(out, name, Neon::new(), pool);
    }
}

/// Arguments for `exp`: the stages' arguments, ones the first stage does not
/// decide (so stage B runs beside lanes that stage A decided), the screens'
/// edges, every exceptional encoding, the fallback's region and arbitrary
/// encodings, in a random order.
fn exp_pool(rng: &mut SplitMix64) -> Vec<f64> {
    let mut undecided = Vec::new();
    for _ in 0..400_000 {
        let x = stage_argument(rng);
        if crate::exp::Stages::of(x).a().is_none() {
            undecided.push(x);
            if undecided.len() == 256 {
                break;
            }
        }
    }
    assert!(!undecided.is_empty());
    let mut pool = Vec::new();
    for bits in [
        0x4086_2e42_fefa_39f0_u64,
        0xc087_4910_d52d_3052,
        0x4086_0000_0000_0000,
        0xc086_0000_0000_0000,
        0xbc90_0000_0000_0000,
        0x3ca0_0000_0000_0000,
        0x3e10_0000_0000_0000,
        0xbe10_0000_0000_0000,
    ] {
        for b in [bits - 1, bits, bits + 1] {
            pool.push(f64::from_bits(b));
        }
    }
    for bits in [
        0,
        0x8000_0000_0000_0000,
        0x7ff0_0000_0000_0000,
        0xfff0_0000_0000_0000,
        0x7ff0_0000_0000_0001,
        0xfff8_0000_0000_0042,
    ] {
        pool.push(f64::from_bits(bits));
    }
    for i in 0..6000_usize {
        let x = match rng.next_u64() % 20 {
            0..=10 => stage_argument(rng),
            11..=13 => undecided[i % undecided.len()],
            14..=15 => (unit(rng) - 0.5) * 1500.0,
            16 => -745.0 + 41.0 * unit(rng),
            17 => 704.0 + 5.7 * unit(rng),
            18 => f64::from_bits(rng.next_u64()),
            _ => (unit(rng) - 0.5) * f64::from_bits((1023 - 29) << 52),
        };
        pool.push(x);
    }
    // Make the length a multiple of every backend's width.
    while pool.len() % 8 != 0 {
        pool.push(0.5);
    }
    // Shuffle, so that the special arguments are spread through the chunks.
    for i in (1..pool.len()).rev() {
        #[allow(clippy::cast_possible_truncation)] // below the length
        let j = (rng.next_u64() % (i as u64 + 1)) as usize;
        pool.swap(i, j);
    }
    pool
}

pub(super) fn write(out: &mut String) {
    let mut rng = SplitMix64::new(0x6c61_6e65_7300_0001);
    backends::<crate::exp::lanes::Exp>(out, "lanes_exp", &exp_pool(&mut rng));
}
