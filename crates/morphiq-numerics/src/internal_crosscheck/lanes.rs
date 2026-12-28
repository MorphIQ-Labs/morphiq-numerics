//! Compare the lane kernels with Coq's lane model (`formal/binary64/LaneModel.v`,
//! `formal/exp/LaneExp.v`): each line is one chunk of a backend's width, the
//! arguments of its lanes and the words the kernel returns for them. The Coq
//! model runs the same chunk and must return the same words.
//!
//! Every backend this host has is run, so the widths present in the corpus
//! are the widths of the host's backends (2 on SSE2, 4 on AVX2, 8 on AVX-512F).
use super::{SplitMix64, String, stage_argument, unit};
use crate::lanes::{Kernel, Kernel2, chunks, chunks2};
use core::fmt::Write as _;
use morphiq_numerics_arch::{Simd, WithSimd};
use std::vec;
use std::vec::Vec;

/// One line: the kernel's name, whether the backend forms an error-free
/// product by a fused operation (`fma`, for the kernels that form one), the
/// chunk's arguments, then the words `chunks` returns for them on backend `k`.
fn line<G: Kernel, K: Simd>(out: &mut String, name: &str, fma: bool, k: K, xs: &[f64]) {
    let mut ys = vec![0.0; xs.len()];
    assert_eq!(chunks::<G, K>(k, xs, &mut ys), xs.len());
    out.push_str(name);
    if fma {
        let fused = k
            .mul_add(k.splat(1.0), k.splat(1.0), k.splat(1.0))
            .is_some();
        write!(out, " {}", u8::from(fused)).unwrap();
    }
    for x in xs {
        write!(out, " {:016x}", x.to_bits()).unwrap();
    }
    out.push_str(" :");
    for y in &ys {
        write!(out, " {:016x}", y.to_bits()).unwrap();
    }
    out.push('\n');
}

/// Every fourth argument of `pool` on the scalar backend, one lane at a time:
/// its `mul_add` is `None`, so this is the lane kernels' path on a CPU without
/// a fused multiply-add, on every host.
fn scalar_lines<G: Kernel>(out: &mut String, name: &str, fma: bool, pool: &[f64]) {
    use morphiq_numerics_arch::Scalar;
    let k = Scalar::new();
    for &x in pool.iter().step_by(4) {
        let mut a = <Scalar as Simd>::Array::default();
        a.as_mut()[0] = x;
        let y = G::lanes(k, a);
        out.push_str(name);
        if fma {
            out.push_str(" 0");
        }
        writeln!(
            out,
            " {:016x} : {:016x}",
            x.to_bits(),
            y.as_ref()[0].to_bits()
        )
        .unwrap();
    }
}

/// Every chunk of `pool` on every backend of this host, widest last.
fn backends<G: Kernel>(out: &mut String, name: &str, fma: bool, pool: &[f64]) {
    scalar_lines::<G>(out, name, fma, pool);
    fn run<G: Kernel, K: Simd>(out: &mut String, name: &str, fma: bool, k: K, pool: &[f64]) {
        for chunk in pool.chunks_exact(K::LANES) {
            line::<G, K>(out, name, fma, k, chunk);
        }
    }
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    {
        use morphiq_numerics_arch::{Avx2, Avx512, Sse2};
        run::<G, _>(out, name, fma, Sse2::new(), pool);
        if let Some(k) = Avx2::try_new() {
            run::<G, _>(out, name, fma, k, pool);
        }
        if let Some(k) = Avx512::try_new() {
            run::<G, _>(out, name, fma, k, pool);
        }
    }
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    {
        use morphiq_numerics_arch::Neon;
        run::<G, _>(out, name, fma, Neon::new(), pool);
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

/// Arguments for `exp2`: the stages' region (every scale of `|x|` from `2^-55`
/// to 1016), ones stage A does not decide, the screens' edges, the
/// exceptional encodings and arbitrary encodings, in a random order.
fn exp2_pool(rng: &mut SplitMix64) -> Vec<f64> {
    let mut undecided = Vec::new();
    for _ in 0..600_000 {
        let x = (unit(rng) - 0.5) * 2040.0;
        if !crate::exp2::crosscheck_stage_a(x) && crate::exp2::stages::stages(x).is_some() {
            undecided.push(x);
            if undecided.len() == 256 {
                break;
            }
        }
    }
    assert!(!undecided.is_empty());
    let mut pool = Vec::new();
    for bits in [
        (1023_u64 - 55) << 52,
        1016.0_f64.to_bits(),
        0x4090_0000_0000_0000,
        0xc090_c800_0000_0000,
        0x3c90_0000_0000_0000,
        0x3ca0_0000_0000_0000,
    ] {
        for b in [bits - 1, bits, bits + 1] {
            pool.push(f64::from_bits(b));
            pool.push(-f64::from_bits(b));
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
            0..=7 => (unit(rng) - 0.5) * 2040.0,
            8..=10 => undecided[i % undecided.len()],
            11..=13 => {
                let x = unit(rng) * f64::from_bits((1023 - rng.next_u64() % 56) << 52);
                if rng.next_u64() & 1 == 1 { -x } else { x }
            }
            // The grid k + j/512, where the reduction is exact, and its neighbours.
            14..=16 => {
                let n = (rng.next_u64() % 1_040_000) as f64 - 520_000.0;
                n / 512.0 + (unit(rng) - 0.5) * f64::from_bits(0x3d60_0000_0000_0000)
            }
            17 => -1075.0 + 60.0 * unit(rng),
            18 => f64::from_bits(rng.next_u64()),
            _ => 1000.0 + 40.0 * unit(rng),
        };
        pool.push(x);
    }
    while pool.len() % 8 != 0 {
        pool.push(0.75);
    }
    for i in (1..pool.len()).rev() {
        #[allow(clippy::cast_possible_truncation)] // below the length
        let j = (rng.next_u64() % (i as u64 + 1)) as usize;
        pool.swap(i, j);
    }
    pool
}

/// Arguments for `expm1`: the tiny, small and general regions with their edges,
/// ones stage A does not decide, the exceptional encodings and arbitrary
/// encodings, in a random order.
fn expm1_pool(rng: &mut SplitMix64) -> Vec<f64> {
    let mut undecided = Vec::new();
    for _ in 0..600_000 {
        let x = (unit(rng) - 0.3) * 60.0;
        if x.abs() >= 1.0 / 32.0
            && !crate::expm1::crosscheck_stage_a(x)
            && crate::expm1::stages::stages(x).is_some()
        {
            undecided.push(x);
            if undecided.len() == 256 {
                break;
            }
        }
    }
    assert!(!undecided.is_empty());
    let mut pool = Vec::new();
    for bits in [
        0x3c90_0000_0000_0000_u64,
        0x3fa0_0000_0000_0000,
        37.0_f64.to_bits(),
        704.0_f64.to_bits(),
        0x4086_2e42_fefa_39f0,
        0x3e10_0000_0000_0000,
    ] {
        for b in [bits - 1, bits, bits + 1] {
            pool.push(f64::from_bits(b));
            pool.push(-f64::from_bits(b));
        }
    }
    pool.push(-37.0);
    pool.push(-37.43);
    pool.push(f64::from_bits(0xc042_b708_8723_20e2));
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
            0..=4 => {
                // The small region, on every scale.
                let x = unit(rng) * f64::from_bits((1023 - 5 - rng.next_u64() % 50) << 52);
                if rng.next_u64() & 1 == 1 { -x } else { x }
            }
            5..=6 => {
                // The tiny region and just above it.
                let x = unit(rng) * f64::from_bits((1023 - 54 - rng.next_u64() % 4) << 52);
                if rng.next_u64() & 1 == 1 { -x } else { x }
            }
            7..=11 => (unit(rng) - 0.3) * 60.0,
            12..=13 => undecided[i % undecided.len()],
            14 => (unit(rng) - 0.5) * 1500.0,
            15 => -40.0 + 5.0 * unit(rng),
            16 => 700.0 + 15.0 * unit(rng),
            17 => (unit(rng) - 0.5) * 0.07,
            18 => f64::from_bits(rng.next_u64()),
            _ => (unit(rng) - 0.5) * 4.0,
        };
        pool.push(x);
    }
    while pool.len() % 8 != 0 {
        pool.push(0.75);
    }
    for i in (1..pool.len()).rev() {
        #[allow(clippy::cast_possible_truncation)] // below the length
        let j = (rng.next_u64() % (i as u64 + 1)) as usize;
        pool.swap(i, j);
    }
    pool
}

/// Arguments for `ln_1p`: the ones neither stage decides (the reference
/// fixture's hard cases and arguments from `2^1020`, where stage B's screen
/// ends), each screen's edge, near `-1`, the exceptional encodings and
/// arbitrary encodings, in a random order.
fn ln1p_pool(rng: &mut SplitMix64) -> Vec<f64> {
    let mut undecided: Vec<f64> = crate::lanes::tests::ln_1p_corpus()
        .into_iter()
        .filter(|&x| crate::ln::crosscheck_ln1p_open(x))
        .take(256)
        .collect();
    for k in 0..64_u64 {
        undecided.push(f64::from_bits(0x7fb0_0000_0000_0000 + (k << 40)));
    }
    assert!(!undecided.is_empty());
    let mut pool = Vec::new();
    for bits in [
        0x3c90_0000_0000_0000_u64,
        0x3d10_0000_0000_0000,
        0x3f60_0000_0000_0000,
        0x3f80_0000_0000_0000,
        0x4340_0000_0000_0000,
        0x7fb0_0000_0000_0000,
    ] {
        for b in [bits - 1, bits, bits + 1] {
            pool.push(f64::from_bits(b));
            pool.push(-f64::from_bits(b));
        }
    }
    for bits in [
        0,
        0x8000_0000_0000_0000,
        0x7ff0_0000_0000_0000,
        0xfff0_0000_0000_0000,
        0x7ff0_0000_0000_0001,
        0xfff8_0000_0000_0042,
        0xbff0_0000_0000_0000,
        0xbfe0_0000_0000_0000,
        0xbfef_ffff_ffff_ffff,
        0xbff0_0000_0000_0001,
    ] {
        pool.push(f64::from_bits(bits));
    }
    for i in 0..6000_usize {
        let x = match rng.next_u64() % 20 {
            0..=2 => f64::from_bits(rng.next_u64()),
            3..=7 => {
                let m = f64::from_bits((1023 - rng.next_u64() % 60) << 52);
                (unit(rng) * 2.0 - 1.0) * m
            }
            8..=10 => -1.0 + unit(rng) * f64::from_bits((1023 - 1 - rng.next_u64() % 52) << 52),
            11..=14 => undecided[i % undecided.len()],
            15..=16 => f64::from_bits(
                ((1023 + rng.next_u64() % 1000) << 52) | (rng.next_u64() & ((1 << 52) - 1)),
            ),
            17 => unit(rng) * 64.0,
            _ => (unit(rng) - 0.5) * 4.0,
        };
        pool.push(x);
    }
    while pool.len() % 8 != 0 {
        pool.push(1.0);
    }
    for i in (1..pool.len()).rev() {
        #[allow(clippy::cast_possible_truncation)] // below the length
        let j = (rng.next_u64() % (i as u64 + 1)) as usize;
        pool.swap(i, j);
    }
    pool
}

/// Arguments for `ln`: every scale, the neighbourhood of 1, ones the stage
/// does not decide (so the shared fallback runs beside decided lanes), the
/// subnormals, the exceptional encodings and arbitrary encodings, in a random
/// order.
fn ln_pool(rng: &mut SplitMix64) -> Vec<f64> {
    // The stage decides all but a handful of arguments; the reference
    // fixture's hard cases and the lane tests' corpus hold them.
    let undecided: Vec<f64> = crate::lanes::tests::ln_corpus()
        .into_iter()
        .filter(|&x| {
            x > 0.0 && x < f64::INFINITY && x != 1.0 && !crate::ln::crosscheck_stage_decided(x)
        })
        .take(256)
        .collect();
    assert!(!undecided.is_empty());
    let mut pool = Vec::new();
    for bits in [
        0x3ff0_0000_0000_0000_u64,
        0x3fe6_a09e_667f_3bcd,
        0x3ff6_a09e_667f_3bcd,
        0x0010_0000_0000_0000,
        0x7fef_ffff_ffff_ffff,
        0x0000_0000_0000_0001,
        0x000f_ffff_ffff_ffff,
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
        0xbff0_0000_0000_0000,
    ] {
        pool.push(f64::from_bits(bits));
    }
    for i in 0..6000_usize {
        let x = match rng.next_u64() % 20 {
            0..=5 => f64::from_bits((rng.next_u64() % (0x7fe0_u64 << 48)) | 0x0010_0000_0000_0000),
            6..=8 => {
                1.0 + (unit(rng) - 0.5) * f64::from_bits((1023 - 1 - rng.next_u64() % 40) << 52)
            }
            9..=12 => undecided[i % undecided.len()],
            13..=14 => unit(rng) * 32.0,
            15 => f64::from_bits(rng.next_u64() % (1 << 52)),
            16 => -unit(rng) * 8.0,
            17 => f64::from_bits(rng.next_u64()),
            _ => 0.5 + unit(rng),
        };
        pool.push(x);
    }
    while pool.len() % 8 != 0 {
        pool.push(2.0);
    }
    for i in (1..pool.len()).rev() {
        #[allow(clippy::cast_possible_truncation)] // below the length
        let j = (rng.next_u64() % (i as u64 + 1)) as usize;
        pool.swap(i, j);
    }
    pool
}

/// Arguments for `log2` or `log10`: `ln`'s pool, every power of two and of ten
/// with its neighbours (where the logarithm is exact or an integer), and
/// arguments the fast value's rounding test does not decide, so the scalar
/// function finishes beside accepted lanes.
fn radix_pool(rng: &mut SplitMix64, base10: bool) -> Vec<f64> {
    let mut pool = ln_pool(rng);
    pool.retain(|&x| x != 2.0);
    for k in -1074..=1023_i32 {
        let bits = if k < -1022 {
            1_u64 << (k + 1074)
        } else {
            (u64::try_from(k + 1023).unwrap()) << 52
        };
        for b in [bits - u64::from(bits > 1), bits, bits + 1] {
            pool.push(f64::from_bits(b));
        }
    }
    let mut ten = 1.0_f64;
    for _ in 0..=22 {
        for b in [ten.to_bits() - 1, ten.to_bits(), ten.to_bits() + 1] {
            pool.push(f64::from_bits(b));
        }
        ten *= 10.0;
    }
    let undecided: Vec<f64> = crate::lanes::tests::ln_corpus()
        .into_iter()
        .filter(|&x| {
            x > 0.0
                && x < f64::INFINITY
                && x != 1.0
                && crate::log2::crosscheck_fast(x)[usize::from(base10)]
                    .1
                    .is_none()
        })
        .take(256)
        .collect();
    pool.extend(undecided);
    while !pool.len().is_multiple_of(8) {
        pool.push(2.0);
    }
    for i in (1..pool.len()).rev() {
        #[allow(clippy::cast_possible_truncation)] // below the length
        let j = (rng.next_u64() % (i as u64 + 1)) as usize;
        pool.swap(i, j);
    }
    pool
}

/// Arguments for `asinh`: the lane tests' corpus (the reference fixture's cases and
/// every threshold and region edge with neighbours), the ones the rounding test
/// does not decide, the exceptional encodings and arbitrary encodings, in a
/// random order.
fn asinh_pool(rng: &mut SplitMix64) -> Vec<f64> {
    let corpus = crate::lanes::tests::asinh_corpus();
    let threshold = f64::from_bits(0x3e57_1374_4912_3ef6);
    let mut pool: Vec<f64> = corpus
        .iter()
        .copied()
        .filter(|&x| {
            let a = x.abs();
            a > threshold && a < f64::INFINITY && crate::asinh::crosscheck_fast(a).1.is_none()
        })
        .take(256)
        .collect();
    assert!(!pool.is_empty());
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
    for _ in 0..6000_usize {
        let i = usize::try_from(rng.next_u64() % corpus.len() as u64).unwrap();
        pool.push(corpus[i]);
        pool.push(f64::from_bits(rng.next_u64()));
    }
    while !pool.len().is_multiple_of(8) {
        pool.push(1.0);
    }
    for i in (1..pool.len()).rev() {
        #[allow(clippy::cast_possible_truncation)] // below the length
        let j = (rng.next_u64() % (i as u64 + 1)) as usize;
        pool.swap(i, j);
    }
    pool
}

/// Arguments for the trigonometric kernels: the screens' edges, the multiples
/// of `π/2` (where the quotient's divisor is smallest and the rounding test
/// refuses most often), every exceptional encoding, magnitudes through both
/// reduction regimes and arbitrary encodings, in a random order.
fn trig_pool(rng: &mut SplitMix64) -> Vec<f64> {
    let mut pool = Vec::new();
    // `sin`'s and `tan`'s identity thresholds and `cos`'s small-argument limit.
    for bits in [
        0x3e57_1374_4912_3ef6_u64,
        0x3e4d_12ed_0af1_a27e,
        0x3e60_0000_0000_0000,
        0x3ff0_0000_0000_0000,
    ] {
        for d in [-2_i64, -1, 0, 1, 2] {
            let x = f64::from_bits(bits.wrapping_add_signed(d));
            pool.push(x);
            pool.push(-x);
        }
    }
    for bits in [
        0,
        0x8000_0000_0000_0000,
        1,
        0x000f_ffff_ffff_ffff,
        0x0010_0000_0000_0000,
        0x7fef_ffff_ffff_ffff,
        0x7ff0_0000_0000_0000,
        0xfff0_0000_0000_0000,
        0x7ff0_0000_0000_0001,
        0xfff8_0000_0000_0042,
    ] {
        pool.push(f64::from_bits(bits));
    }
    // The nearest doubles to the multiples of `π/2`, and their neighbours.
    for k in 1..=400_u32 {
        let x = f64::from(k) * core::f64::consts::FRAC_PI_2;
        for d in [-1_i64, 0, 1] {
            pool.push(f64::from_bits(x.to_bits().wrapping_add_signed(d)));
        }
    }
    // Magnitudes through both reduction regimes.
    for _ in 0..600_usize {
        let e = i64::try_from(rng.next_u64() % 2098).unwrap() - 1074;
        let m = rng.next_u64() & ((1 << 52) - 1);
        let biased = u64::try_from((e + 1023).max(0)).unwrap();
        let x = f64::from_bits(biased << 52 | m);
        pool.push(if rng.next_u64() & 1 == 0 { x } else { -x });
    }
    // The fast path's bulk.
    for _ in 0..900_usize {
        let x = (unit(rng) * 2.0 - 1.0) * 8.0;
        pool.push(x);
    }
    for _ in 0..300_usize {
        pool.push(f64::from_bits(rng.next_u64()));
    }
    while !pool.len().is_multiple_of(8) {
        pool.push(1.0);
    }
    for i in (1..pool.len()).rev() {
        #[allow(clippy::cast_possible_truncation)] // below the length
        let j = (rng.next_u64() % (i as u64 + 1)) as usize;
        pool.swap(i, j);
    }
    pool
}

/// Chunks of the paired kernel: one line per chunk, its arguments, then the
/// sines and the cosines the cascade returns for them.
fn sincos_lines(out: &mut String, pool: &[f64]) {
    for width in [2_usize, 4, 8] {
        for chunk in pool.chunks_exact(width) {
            let mut sine = vec![0.0; width];
            let mut cosine = vec![0.0; width];
            crate::trig::lanes::sincos(chunk, &mut sine, &mut cosine);
            out.push_str("lanes_sincos 1");
            for x in chunk {
                write!(out, " {:016x}", x.to_bits()).unwrap();
            }
            out.push_str(" :");
            for y in sine.iter().chain(&cosine) {
                write!(out, " {:016x}", y.to_bits()).unwrap();
            }
            out.push('\n');
        }
    }
}

/// Chunks of the tridiagonal lane kernel on every backend of this host: factors
/// of random order, scale and (sometimes) overflowing size, and the columns
/// of a right-hand side, with the words the kernel returns or `err`.
fn tridiagonal_lines(out: &mut String, rng: &mut SplitMix64) {
    fn value(rng: &mut SplitMix64) -> f64 {
        let m = unit(rng) * 2.0 - 1.0;
        match rng.next_u64() % 12 {
            0 => m * f64::from_bits((1023 + 1000) << 52),
            1 => m * f64::from_bits((1023 - 1000) << 52),
            2 => 0.0,
            3..=5 => m * 64.0,
            _ => m,
        }
    }
    fn pivot(rng: &mut SplitMix64) -> f64 {
        let v = value(rng);
        if v == 0.0 { 1.0 } else { v }
    }
    fn run<K: Simd>(out: &mut String, rng: &mut SplitMix64, k: K) {
        let w = K::LANES;
        for round in 0..400_usize {
            let n = 1 + round % 6;
            let lower: Vec<f64> = (1..n).map(|_| value(rng)).collect();
            let pivots: Vec<f64> = (0..n).map(|_| pivot(rng)).collect();
            let upper: Vec<f64> = (1..n).map(|_| value(rng)).collect();
            let rhs: Vec<f64> = (0..n * w).map(|_| value(rng)).collect();
            let result =
                crate::linalg::tridiagonal::crosscheck_lane_chunk(k, &lower, &pivots, &upper, &rhs);
            write!(out, "lanes_tridiag {w} {n}").unwrap();
            for x in lower.iter().chain(&pivots).chain(&upper).chain(&rhs) {
                write!(out, " {:016x}", x.to_bits()).unwrap();
            }
            out.push_str(" :");
            match result {
                Some(ys) => {
                    for y in &ys {
                        write!(out, " {:016x}", y.to_bits()).unwrap();
                    }
                }
                None => out.push_str(" err"),
            }
            out.push('\n');
        }
    }
    run(out, rng, morphiq_numerics_arch::Scalar::new());
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    {
        use morphiq_numerics_arch::{Avx2, Avx512, Sse2};
        run(out, rng, Sse2::new());
        if let Some(k) = Avx2::try_new() {
            run(out, rng, k);
        }
        if let Some(k) = Avx512::try_new() {
            run(out, rng, k);
        }
    }
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    run(out, rng, morphiq_numerics_arch::Neon::new());
}

/// Arguments for `asin`: the lane tests' corpus (the reference fixture's cases and
/// every threshold, segment and region edge with neighbours), the ones the
/// rounding test does not decide, the exceptional encodings and arbitrary
/// encodings, in a random order.
fn asin_pool(rng: &mut SplitMix64) -> Vec<f64> {
    let corpus = crate::lanes::tests::asin_corpus();
    let threshold = f64::from_bits(0x3e57_1374_4912_3ef6);
    let mut pool: Vec<f64> = corpus
        .iter()
        .copied()
        .filter(|&x| {
            let a = x.abs();
            a >= threshold && a < 1.0 && crate::asin::crosscheck_fast(a).2.is_none()
        })
        .take(256)
        .collect();
    assert!(!pool.is_empty());
    for bits in [
        0,
        0x8000_0000_0000_0000,
        0x7ff0_0000_0000_0000,
        0xfff0_0000_0000_0000,
        0x7ff0_0000_0000_0001,
        0xfff8_0000_0000_0042,
        0x3ff0_0000_0000_0000,
        0xbff0_0000_0000_0000,
    ] {
        pool.push(f64::from_bits(bits));
    }
    for _ in 0..6000_usize {
        let i = usize::try_from(rng.next_u64() % corpus.len() as u64).unwrap();
        pool.push(corpus[i]);
        pool.push(f64::from_bits(rng.next_u64()));
    }
    while !pool.len().is_multiple_of(8) {
        pool.push(0.5);
    }
    for i in (1..pool.len()).rev() {
        #[allow(clippy::cast_possible_truncation)] // below the length
        let j = (rng.next_u64() % (i as u64 + 1)) as usize;
        pool.swap(i, j);
    }
    pool
}

/// One line of a two-argument kernel: the chunk's `y` words then its `x` words,
/// then the words `chunks2` returns for the pairs on backend `k`.
fn line2<G: Kernel2, K: Simd>(out: &mut String, name: &str, k: K, ys: &[f64], xs: &[f64]) {
    let mut zs = vec![0.0; ys.len()];
    assert_eq!(chunks2::<G, K>(k, ys, xs, &mut zs), ys.len());
    let fused = k
        .mul_add(k.splat(1.0), k.splat(1.0), k.splat(1.0))
        .is_some();
    write!(out, "{name} {}", u8::from(fused)).unwrap();
    for v in ys.iter().chain(xs) {
        write!(out, " {:016x}", v.to_bits()).unwrap();
    }
    out.push_str(" :");
    for z in &zs {
        write!(out, " {:016x}", z.to_bits()).unwrap();
    }
    out.push('\n');
}

/// Every chunk of the pairs on every backend of this host, and every fourth pair
/// on the scalar backend.
fn backends2<G: Kernel2>(out: &mut String, name: &str, ys: &[f64], xs: &[f64]) {
    use morphiq_numerics_arch::Scalar;
    let k = Scalar::new();
    for (&y, &x) in ys.iter().zip(xs).step_by(4) {
        let (mut ya, mut xa) = (
            <Scalar as Simd>::Array::default(),
            <Scalar as Simd>::Array::default(),
        );
        ya.as_mut()[0] = y;
        xa.as_mut()[0] = x;
        let z = G::lanes(k, ya, xa);
        writeln!(
            out,
            "{name} 0 {:016x} {:016x} : {:016x}",
            y.to_bits(),
            x.to_bits(),
            z.as_ref()[0].to_bits()
        )
        .unwrap();
    }
    fn run<G: Kernel2, K: Simd>(out: &mut String, name: &str, k: K, ys: &[f64], xs: &[f64]) {
        for (cy, cx) in ys.chunks_exact(K::LANES).zip(xs.chunks_exact(K::LANES)) {
            line2::<G, K>(out, name, k, cy, cx);
        }
    }
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    {
        use morphiq_numerics_arch::{Avx2, Avx512, Sse2};
        run::<G, _>(out, name, Sse2::new(), ys, xs);
        if let Some(k) = Avx2::try_new() {
            run::<G, _>(out, name, k, ys, xs);
        }
        if let Some(k) = Avx512::try_new() {
            run::<G, _>(out, name, k, ys, xs);
        }
    }
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    {
        use morphiq_numerics_arch::Neon;
        run::<G, _>(out, name, Neon::new(), ys, xs);
    }
}

/// Pairs for `atan2`: the lane tests' corpus (the reference fixture's cases,
/// every pair of special values and random pairs over every scale), the pairs the
/// rounding test does not decide, and more random encodings, in a random order.
fn atan2_pool(rng: &mut SplitMix64) -> (Vec<f64>, Vec<f64>) {
    let (cy, cx) = crate::lanes::tests::atan2_corpus();
    let mut pairs: Vec<(f64, f64)> = Vec::new();
    for (&y, &x) in cy.iter().zip(&cx) {
        let (a, b) = (y.abs(), x.abs());
        let (n, d) = if b < a { (b, a) } else { (a, b) };
        if n > 0.0
            && d < f64::INFINITY
            && n >= d * f64::from_bits(0x07d0_0000_0000_0000)
            && d >= f64::from_bits(0x39b0_0000_0000_0000)
        {
            let form = usize::from(b < a) + 2 * usize::from(x.is_sign_negative());
            if crate::atan2::crosscheck_fast(n, d, form).2.is_none() && pairs.len() < 256 {
                pairs.push((y, x));
            }
        }
    }
    assert!(!pairs.is_empty());
    for _ in 0..6000_usize {
        let i = usize::try_from(rng.next_u64() % cy.len() as u64).unwrap();
        pairs.push((cy[i], cx[i]));
        pairs.push((
            f64::from_bits(rng.next_u64()),
            f64::from_bits(rng.next_u64()),
        ));
    }
    while !pairs.len().is_multiple_of(8) {
        pairs.push((1.0, 1.0));
    }
    for i in (1..pairs.len()).rev() {
        #[allow(clippy::cast_possible_truncation)] // below the length
        let j = (rng.next_u64() % (i as u64 + 1)) as usize;
        pairs.swap(i, j);
    }
    pairs.into_iter().unzip()
}

/// Arguments for `erfcx`: the lane tests' corpus sorted into its regions and laid
/// out in runs of eight, so a chunk of every width is homogeneous and takes its
/// region's kernel; the edges of every region and of the subnormal boundary,
/// the scaling limit and the reflection's exponent split; every exceptional
/// encoding; and chunks that mix them.
fn erfcx_pool(rng: &mut SplitMix64) -> Vec<f64> {
    let corpus = crate::erfcx::tests::corpus();
    let mut regions: [Vec<f64>; 4] = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
    for &x in &corpus {
        let r = if x.is_nan() || x.abs() < 1e-15 || x.is_infinite() || x < -26.6 {
            continue;
        } else if x < -0.5 {
            0
        } else if x < 16.0 {
            1
        } else if x < 512.0 {
            2
        } else {
            3
        };
        regions[r].push(x);
    }
    let mut edges = vec![
        f64::NAN,
        f64::INFINITY,
        f64::NEG_INFINITY,
        0.0,
        -0.0,
        f64::MAX,
        f64::MIN,
        f64::MIN_POSITIVE,
        5e-324,
        -5e-324,
        -0.5,
        16.0,
        512.0,
        1e270,
        -8.49,
        -8.5,
        -8.51,
        -26.6,
        -26.63,
    ];
    for bits in [
        0x3c8c_5bf8_91b4_ef6b_u64,
        0xbc9c_5bf8_91b4_ef69,
        0xc03a_a0f4_d2e0_63cf,
        0x7fc2_0dd7_5042_9b6e,
        0xbfe0_0000_0000_0000,
        0x4030_0000_0000_0000,
        0x4080_0000_0000_0000,
        1e270_f64.to_bits(),
    ] {
        for b in [bits - 1, bits, bits + 1] {
            edges.push(f64::from_bits(b));
        }
    }
    let mut pool = Vec::new();
    for region in &regions {
        let take = region.len().min(1536) / 8 * 8;
        pool.extend_from_slice(&region[..take]);
    }
    // The finite edges of each region in runs of eight, then every edge once.
    let finite_edges: Vec<f64> = edges.iter().copied().filter(|x| x.is_finite()).collect();
    for run in finite_edges.chunks(8) {
        if run.len() == 8 {
            pool.extend_from_slice(run);
        }
    }
    pool.extend_from_slice(&edges);
    let mut mixed: Vec<f64> = pool.clone();
    for &x in &corpus {
        if x.is_finite() {
            mixed.push(x);
        }
    }
    for _ in 0..2048 {
        #[allow(clippy::cast_possible_truncation)] // below the length
        let j = (rng.next_u64() % mixed.len() as u64) as usize;
        pool.push(mixed[j]);
    }
    while !pool.len().is_multiple_of(8) {
        pool.push(1.0);
    }
    pool
}

/// Inputs for the cdf family's lane kernels: the tiny, central, outer, saturated
/// and finite-tail bands, runs mixing them, the special values, thresholds with
/// their neighbours, and arbitrary encodings. Runs of eight keep a chunk of any
/// backend width inside one region where the pool says so.
fn normal_cdf_pool(rng: &mut SplitMix64) -> Vec<f64> {
    let tail_zero = f64::from_bits(0x4043_4a42_9ac2_a6bc);
    let small = f64::from_bits(0x3de0_0000_0000_0000);
    let tiny = f64::from_bits(0x23d0_0000_0000_0000);
    let mut edges = vec![
        f64::NAN,
        f64::INFINITY,
        f64::NEG_INFINITY,
        0.0,
        -0.0,
        f64::MIN_POSITIVE,
        5e-324,
        0.25,
        0.5,
        1.0,
        -1.0,
        8.0,
        9.0,
        36.0,
        37.0,
        -37.0,
        38.0,
        39.0,
        -39.0,
        100.0,
        1e300,
        f64::MAX,
    ];
    for bits in [
        tiny.to_bits(),
        small.to_bits(),
        0.5_f64.to_bits(),
        8.0_f64.to_bits(),
        36.0_f64.to_bits(),
        37.0_f64.to_bits(),
        tail_zero.to_bits(),
        39.0_f64.to_bits(),
        0x7ff8_0000_0000_0001,
    ] {
        for b in [bits - 1, bits, bits + 1] {
            edges.push(f64::from_bits(b));
            edges.push(-f64::from_bits(b));
        }
    }
    let mut pool: Vec<f64> = Vec::new();
    let signed = |rng: &mut SplitMix64, magnitude: f64| {
        if rng.next_u64() & 1 == 0 {
            magnitude
        } else {
            -magnitude
        }
    };
    // Tiny and saturated runs.
    for _ in 0..4 {
        for _ in 0..8 {
            let m = tiny * unit(rng);
            pool.push(signed(rng, m));
        }
        for _ in 0..8 {
            let m = tail_zero + 30.0 * unit(rng);
            pool.push(signed(rng, m));
        }
        for _ in 0..8 {
            let m = 8.0 + 30.0 * unit(rng);
            pool.push(signed(rng, m));
        }
    }
    // The central band, whole runs and log-uniform magnitudes.
    for _ in 0..12 {
        for _ in 0..8 {
            let scale = f64::from_bits((990 + rng.next_u64() % 38) << 52);
            let m = (scale * (1.0 + unit(rng))).min(0.5);
            pool.push(signed(rng, m));
        }
        for _ in 0..8 {
            let m = 0.5 * unit(rng);
            pool.push(signed(rng, m));
        }
    }
    // The outer band up to the thresholds, then the deep tail up to 37.
    for _ in 0..12 {
        for _ in 0..8 {
            let m = 0.5 + 8.0 * unit(rng);
            pool.push(signed(rng, m));
        }
        for _ in 0..8 {
            let m = 8.0 + 29.0 * unit(rng);
            pool.push(signed(rng, m));
        }
    }
    // The finite tail between 37 and the zero threshold, alone and among the band.
    for _ in 0..14 {
        for _ in 0..8 {
            let m = 37.0 + (tail_zero - 37.0) * unit(rng);
            pool.push(signed(rng, m));
        }
        for i in 0..8 {
            let m = if i % 3 == 0 {
                37.0 + (tail_zero - 37.0) * unit(rng)
            } else {
                37.0 * unit(rng)
            };
            pool.push(signed(rng, m));
        }
    }
    // Mixed runs: one lane of a region among the others.
    for _ in 0..10 {
        for _ in 0..8 {
            let m = match rng.next_u64() % 5 {
                0 => tiny * unit(rng),
                1 => 0.5 * unit(rng),
                2 => 0.5 + 8.0 * unit(rng),
                3 => 37.0 + (tail_zero - 37.0) * unit(rng),
                _ => tail_zero + 5.0 * unit(rng),
            };
            pool.push(signed(rng, m));
        }
    }
    for _ in 0..8 {
        for _ in 0..8 {
            pool.push(edges[usize::try_from(rng.next_u64() % edges.len() as u64).unwrap()]);
        }
    }
    for _ in 0..4 {
        for _ in 0..8 {
            pool.push(f64::from_bits(rng.next_u64()));
        }
    }
    pool.extend_from_slice(&edges);
    while !pool.len().is_multiple_of(8) {
        pool.push(1.0);
    }
    pool
}

/// Arguments for the density: the saturated runs (every lane below `2^-33`, every
/// lane at or beyond the zero threshold), the regular band and its edges, the
/// finite tail between 37 and the zero threshold, runs mixing the regions, the
/// special values, and arbitrary encodings. Runs of eight keep a chunk of any
/// backend width inside one region where the pool says so.
fn normal_pdf_pool(rng: &mut SplitMix64) -> Vec<f64> {
    let zero = f64::from_bits(0x4043_4a42_9ac2_a6bc);
    let small = f64::from_bits(0x3de0_0000_0000_0000);
    let mut edges = vec![
        f64::NAN,
        f64::INFINITY,
        f64::NEG_INFINITY,
        0.0,
        -0.0,
        f64::MIN_POSITIVE,
        5e-324,
        1.0,
        -1.0,
        37.0,
        -37.0,
        38.0,
        39.0,
        -39.0,
        100.0,
        1e300,
        f64::MAX,
    ];
    for bits in [
        small.to_bits(),
        37.0_f64.to_bits(),
        zero.to_bits(),
        39.0_f64.to_bits(),
        0x7ff8_0000_0000_0001,
    ] {
        for b in [bits - 1, bits, bits + 1] {
            edges.push(f64::from_bits(b));
            edges.push(-f64::from_bits(b));
        }
    }
    let mut pool: Vec<f64> = Vec::new();
    let signed = |rng: &mut SplitMix64, magnitude: f64| {
        if rng.next_u64() & 1 == 0 {
            magnitude
        } else {
            -magnitude
        }
    };
    // Saturated runs: below 2^-33 and at or beyond the zero threshold.
    for _ in 0..6 {
        for _ in 0..8 {
            let m = small * unit(rng);
            pool.push(signed(rng, m));
        }
        for _ in 0..8 {
            let m = zero + 30.0 * unit(rng);
            pool.push(signed(rng, m));
        }
    }
    // The regular band: log-uniform magnitudes and uniform ones.
    for _ in 0..16 {
        for _ in 0..8 {
            let scale = f64::from_bits((990 + rng.next_u64() % 38) << 52);
            let m = scale * (1.0 + unit(rng));
            pool.push(signed(rng, m));
        }
        for _ in 0..8 {
            let m = 37.0 * unit(rng);
            pool.push(signed(rng, m));
        }
    }
    // The finite tail: between 37 and the zero threshold, whole runs and mixed with the band.
    for _ in 0..16 {
        for _ in 0..8 {
            let m = 37.0 + (zero - 37.0) * unit(rng);
            pool.push(signed(rng, m));
        }
        for i in 0..8 {
            let m = if i % 3 == 0 {
                37.0 + (zero - 37.0) * unit(rng)
            } else {
                37.0 * unit(rng)
            };
            pool.push(signed(rng, m));
        }
    }
    // Mixed runs: one lane of a region among the others.
    for _ in 0..10 {
        for _ in 0..8 {
            let m = match rng.next_u64() % 4 {
                0 => small * unit(rng),
                1 => 37.0 * unit(rng),
                2 => 37.0 + (zero - 37.0) * unit(rng),
                _ => zero + 5.0 * unit(rng),
            };
            pool.push(signed(rng, m));
        }
    }
    for _ in 0..8 {
        for _ in 0..8 {
            pool.push(edges[usize::try_from(rng.next_u64() % edges.len() as u64).unwrap()]);
        }
    }
    for _ in 0..4 {
        for _ in 0..8 {
            pool.push(f64::from_bits(rng.next_u64()));
        }
    }
    pool.extend_from_slice(&edges);
    while !pool.len().is_multiple_of(8) {
        pool.push(1.0);
    }
    pool
}

/// Inputs for the log-cdf lane kernel: the cdf family's pool, the thresholds of
/// its saturations and stages with their neighbours, and runs in the far
/// negative tail (the first stage below 64, the moderate stage below 2^45, the
/// huge stage up to the overflow threshold), alone and mixed with the finite
/// positive tail and the ordinary band.
fn normal_log_cdf_pool(rng: &mut SplitMix64) -> Vec<f64> {
    let tail_zero = f64::from_bits(0x4043_3e21_dc3f_3bd8);
    let overflow = f64::from_bits(0x5ff6_a09e_667f_3bcd);
    let mut pool = normal_cdf_pool(rng);
    for bits in [
        tail_zero.to_bits(),
        overflow.to_bits(),
        64.0_f64.to_bits(),
        0x42c0_0000_0000_0000,
    ] {
        for b in [bits - 1, bits, bits + 1] {
            pool.push(f64::from_bits(b));
            pool.push(-f64::from_bits(b));
        }
    }
    // A magnitude in [2^lo, 2^hi), log-uniform in the exponent.
    let magnitude = |rng: &mut SplitMix64, lo: u64, hi: u64| {
        f64::from_bits((1023 + lo + rng.next_u64() % (hi - lo)) << 52) * (1.0 + unit(rng))
    };
    for _ in 0..10 {
        for _ in 0..8 {
            let m = 37.0 + 27.0 * unit(rng);
            pool.push(-m);
        }
        for _ in 0..8 {
            let m = magnitude(rng, 6, 44);
            pool.push(-m);
        }
        for _ in 0..8 {
            let m = magnitude(rng, 45, 511).min(overflow * 0.999);
            pool.push(-m);
        }
    }
    for _ in 0..20 {
        for _ in 0..8 {
            let m = match rng.next_u64() % 6 {
                0 => 37.0 + 27.0 * unit(rng),
                1 => magnitude(rng, 6, 44),
                2 => magnitude(rng, 45, 511).min(overflow * 0.999),
                3 => 37.0 + (tail_zero - 37.0) * unit(rng),
                4 => 0.5 + 8.0 * unit(rng),
                _ => 0.5 * unit(rng),
            };
            let negative = !rng.next_u64().is_multiple_of(4);
            pool.push(if negative && m > 37.0 { -m } else { m });
        }
    }
    while !pool.len().is_multiple_of(8) {
        pool.push(1.0);
    }
    pool
}

/// The bounded exponentials' chunk: lanes when every lane passes the screen,
/// otherwise the scalar entry per element.
struct FastExp<E>(core::marker::PhantomData<E>);
impl<E: crate::exp::bounded::Kernel> Kernel for FastExp<E> {
    fn scalar(x: f64) -> f64 {
        crate::exp::bounded::entry::<E>(x)
    }
    #[inline(always)]
    fn lanes<K: Simd>(k: K, input: K::Array) -> K::Array {
        let mut out = K::Array::default();
        let x = k.load(input);
        crate::exp::bounded::evaluate::<K, E>(k, x, input.as_ref(), out.as_mut());
        out
    }
}

/// The bounded logarithm's chunk on the general path.
struct FastLn;
impl Kernel for FastLn {
    fn scalar(x: f64) -> f64 {
        crate::ln::bounded::ln(x)
    }
    #[inline(always)]
    fn lanes<K: Simd>(k: K, input: K::Array) -> K::Array {
        let mut out = K::Array::default();
        crate::ln::bounded::evaluate_general(k, input.as_ref(), out.as_mut());
        out
    }
}

fn normal_lane(x: f64) -> bool {
    (f64::MIN_POSITIVE..f64::INFINITY).contains(&x)
}

/// The bounded logarithm's normal path: `bounded_normal` when every lane is
/// positive and normal, otherwise the general path.
struct FastLnNormal;
impl Kernel for FastLnNormal {
    fn scalar(x: f64) -> f64 {
        crate::ln::bounded::ln(x)
    }
    #[inline(always)]
    fn lanes<K: Simd>(k: K, input: K::Array) -> K::Array {
        if input.as_ref().iter().all(|&x| normal_lane(x)) {
            k.store(crate::ln::lanes::bounded_normal(k, k.load(input)))
        } else {
            FastLn::lanes(k, input)
        }
    }
}

/// `bounded_normal_quad` on four chunks, one line: its lanes are independent,
/// so the model runs it as one chunk of four times the width.
struct QuadLines<'a> {
    out: &'a mut String,
    pool: &'a [f64],
}

impl WithSimd for QuadLines<'_> {
    type Output = ();
    #[inline(always)]
    fn with<K: Simd>(self, k: K) {
        quad_chunks(self.out, k, self.pool);
    }
}

/// [`quad_chunks`] compiled with the backend's features.
fn quad_lines<K: Simd>(out: &mut String, k: K, pool: &[f64]) {
    k.vectorize(QuadLines { out, pool });
}

#[inline(always)]
fn quad_chunks<K: Simd>(out: &mut String, k: K, pool: &[f64]) {
    let fused = k
        .mul_add(k.splat(1.0), k.splat(1.0), k.splat(1.0))
        .is_some();
    for xs in pool.chunks_exact(4 * K::LANES).step_by(4) {
        if !xs.iter().all(|&x| normal_lane(x)) {
            continue;
        }
        let values = core::array::from_fn(|i| {
            let mut a = K::Array::default();
            a.as_mut()
                .copy_from_slice(&xs[i * K::LANES..(i + 1) * K::LANES]);
            k.load(a)
        });
        let results = crate::ln::lanes::bounded_normal_quad(k, values);
        write!(out, "lanes_fast_ln_normal {}", u8::from(fused)).unwrap();
        for x in xs {
            write!(out, " {:016x}", x.to_bits()).unwrap();
        }
        out.push_str(" :");
        for y in results {
            for y in k.store(y).as_ref() {
                write!(out, " {:016x}", y.to_bits()).unwrap();
            }
        }
        out.push('\n');
    }
}

/// Every reduction index of the bounded exponentials, at three scales.
fn fast_exp_pool(rng: &mut SplitMix64) -> Vec<f64> {
    let step = core::f64::consts::LN_2 / 1024.0;
    let mut pool = exp_pool(rng);
    for j in 0..1024_i32 {
        for k in [-900, 0, 900] {
            pool.push(f64::from(k * 1024 + j) * step);
        }
    }
    while !pool.len().is_multiple_of(8) {
        pool.push(1.0);
    }
    pool
}

/// `normal_cdf_pool` with the bounded cdfs' screen, body, far-tail and
/// saturation edges, and arguments across their accelerated domains.
fn fast_cdf_pool(rng: &mut SplitMix64) -> Vec<f64> {
    let screen = f64::from_bits((1023 - 33) << 52);
    let body = 0.468_75 * core::f64::consts::SQRT_2;
    let mut pool = normal_cdf_pool(rng);
    for x in [screen, body, 8.0, 22.5, crate::normal_distribution::CDF_ONE] {
        let bits = x.to_bits();
        for b in [bits - 1, bits, bits + 1] {
            pool.push(f64::from_bits(b));
            pool.push(-f64::from_bits(b));
        }
    }
    // Whole chunks inside one region, then mixed ones.
    for (lo, hi) in [(0.0, 0.66), (0.66, 8.0), (8.0, 22.5)] {
        for i in 0..640 {
            let m = lo + (hi - lo) * unit(rng);
            pool.push(if (i / 8) % 2 == 0 { -m } else { m });
        }
    }
    for _ in 0..1600 {
        let m = 24.0 * unit(rng);
        pool.push(if rng.next_u64().is_multiple_of(2) {
            -m
        } else {
            m
        });
    }
    while !pool.len().is_multiple_of(8) {
        pool.push(1.0);
    }
    pool
}

fn fast_lines(out: &mut String, rng: &mut SplitMix64) {
    let exp = fast_exp_pool(rng);
    backends::<FastExp<crate::exp::bounded::Cubic>>(out, "lanes_fast_exp", false, &exp);
    backends::<FastExp<crate::exp::bounded::Coarse>>(out, "lanes_fast_exp_coarse", false, &exp);
    let ln = ln_pool(rng);
    backends::<FastLn>(out, "lanes_fast_ln", true, &ln);
    backends::<FastLnNormal>(out, "lanes_fast_ln_normal", true, &ln);
    // Positive normal arguments only, so whole packets reach the quad form.
    let normal: Vec<f64> = ln.iter().copied().filter(|&x| normal_lane(x)).collect();
    quad_lines(out, morphiq_numerics_arch::Scalar::new(), &normal);
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    quad_lines(out, morphiq_numerics_arch::Neon::new(), &normal);
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    {
        use morphiq_numerics_arch::{Avx2, Avx512, Sse2};
        quad_lines(out, Sse2::new(), &normal);
        if let Some(k) = Avx2::try_new() {
            quad_lines(out, k, &normal);
        }
        if let Some(k) = Avx512::try_new() {
            quad_lines(out, k, &normal);
        }
    }
    let cdf = fast_cdf_pool(rng);
    backends::<crate::fast::lanes::Cdf>(out, "lanes_fast_cdf", true, &cdf);
    backends::<crate::fast::lanes::LogCdf>(out, "lanes_fast_log_cdf", true, &cdf);
}

/// The bivariate normal's chunks on backend `k`: one line per chunk, the
/// correlation (one for the chunk, or one per lane), then `x`, `y` and the
/// words the kernel returns.
fn bvn_chunks<K: Simd>(out: &mut String, k: K, one: &[BvnRun], each: &[(f64, f64, f64)]) {
    use crate::bivariate_normal::BivariateNormal;
    use crate::bivariate_normal::lanes::{Correlations, chunks};
    let fused = u8::from(
        k.mul_add(k.splat(1.0), k.splat(1.0), k.splat(1.0))
            .is_some(),
    );
    let mut line = |head: &str, rho: &[f64], points: &[(f64, f64)], table: Correlations<'_>| {
        let x: Vec<f64> = points.iter().map(|p| p.0).collect();
        let y: Vec<f64> = points.iter().map(|p| p.1).collect();
        let mut z = vec![0.0; K::LANES];
        assert_eq!(chunks(k, &x, &y, table, &mut z), K::LANES);
        write!(out, "{head} {fused}").unwrap();
        for v in rho.iter().chain(&x).chain(&y) {
            write!(out, " {:016x}", v.to_bits()).unwrap();
        }
        out.push_str(" :");
        for v in &z {
            write!(out, " {:016x}", v.to_bits()).unwrap();
        }
        out.push('\n');
    };
    for (rho, points) in one {
        let table = BivariateNormal::new(*rho).unwrap();
        for chunk in points.chunks_exact(K::LANES) {
            line("lanes_bvn_one", &[*rho], chunk, Correlations::One(&table));
        }
    }
    for chunk in each.chunks_exact(K::LANES) {
        let rho: Vec<f64> = chunk.iter().map(|t| t.0).collect();
        let points: Vec<(f64, f64)> = chunk.iter().map(|t| (t.1, t.2)).collect();
        line("lanes_bvn_each", &rho, &points, Correlations::Each(&rho));
    }
}

/// A correlation and the points of its chunks.
type BvnRun = (f64, Vec<(f64, f64)>);

/// A threshold: mostly the quadrature's range, with the deep lower tail (where
/// the product of the two distribution functions crosses the exact product's
/// floor), the saturation thresholds and the exceptional values.
fn bvn_threshold(rng: &mut SplitMix64) -> f64 {
    let edges: [f64; 12] = [
        0.0,
        -0.0,
        39.0,
        -39.0,
        39.0_f64.next_down(),
        (-39.0_f64).next_up(),
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
        -24.8,
        -35.0,
        1e-300,
    ];
    match rng.next_u64() % 8 {
        0 => edges[(rng.next_u64() % edges.len() as u64) as usize],
        1 => -20.0 - 12.0 * unit(rng),
        2 => 80.0 * unit(rng) - 40.0,
        _ => 12.0 * unit(rng) - 6.0,
    }
}

fn bvn_point(rng: &mut SplitMix64) -> (f64, f64) {
    let x = bvn_threshold(rng);
    let y = if rng.next_u64().is_multiple_of(8) {
        x
    } else {
        bvn_threshold(rng)
    };
    (x, y)
}

fn bvn_lines(out: &mut String, rng: &mut SplitMix64) {
    // Every low rule with both signs, its limits, the Genz split and the
    // closed forms.
    const RHOS: [f64; 22] = [
        0.1,
        -0.1,
        0.2,
        0.25,
        -0.29,
        0.5,
        -0.66,
        0.7,
        0.75,
        -0.8,
        0.89,
        0.9,
        -0.924_999_999_999_999_9,
        0.925,
        -0.925,
        0.99,
        0.0,
        -0.0,
        1.0,
        -1.0,
        1e-17,
        0.999_999_999_999_999_9,
    ];
    let one: Vec<BvnRun> = RHOS
        .iter()
        .map(|&rho| (rho, (0..24).map(|_| bvn_point(rng)).collect()))
        .collect();
    let mut each = Vec::new();
    let mut rho = 0.5;
    for _ in 0..640 {
        rho = match rng.next_u64() % 16 {
            0..=4 => rho,
            5 => f64::NAN,
            6 => 1.5,
            7 => 2.0 * unit(rng) - 1.0,
            _ => RHOS[(rng.next_u64() % RHOS.len() as u64) as usize],
        };
        let (x, y) = bvn_point(rng);
        each.push((rho, x, y));
    }
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    bvn_chunks(out, morphiq_numerics_arch::Neon::new(), &one, &each);
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    {
        use morphiq_numerics_arch::{Avx2, Avx512, Sse2};
        bvn_chunks(out, Sse2::new(), &one, &each);
        if let Some(k) = Avx2::try_new() {
            bvn_chunks(out, k, &one, &each);
        }
        if let Some(k) = Avx512::try_new() {
            bvn_chunks(out, k, &one, &each);
        }
    }
}

pub(super) fn write(out: &mut String) {
    let mut rng = SplitMix64::new(0x6c61_6e65_7300_0001);
    backends::<crate::exp::lanes::Exp>(out, "lanes_exp", false, &exp_pool(&mut rng));
    backends::<crate::exp2::lanes::Exp2>(out, "lanes_exp2", true, &exp2_pool(&mut rng));
    backends::<crate::expm1::lanes::Expm1>(out, "lanes_expm1", true, &expm1_pool(&mut rng));
    backends::<crate::ln::lanes::Ln>(out, "lanes_ln", true, &ln_pool(&mut rng));
    backends::<crate::ln::lanes::Ln1p>(out, "lanes_ln1p", true, &ln1p_pool(&mut rng));
    tridiagonal_lines(out, &mut rng);
    let (ys, xs) = atan2_pool(&mut rng);
    backends2::<crate::atan2::lanes::Atan2>(out, "lanes_atan2", &ys, &xs);
    backends::<crate::asin::lanes::Asin>(out, "lanes_asin", true, &asin_pool(&mut rng));
    let trig = trig_pool(&mut rng);
    backends::<crate::trig::lanes::Trig<{ crate::trig::lanes::SIN }>>(
        out,
        "lanes_sin",
        true,
        &trig,
    );
    backends::<crate::trig::lanes::Trig<{ crate::trig::lanes::COS }>>(
        out,
        "lanes_cos",
        true,
        &trig,
    );
    backends::<crate::trig::lanes::Trig<{ crate::trig::lanes::TAN }>>(
        out,
        "lanes_tan",
        true,
        &trig,
    );
    sincos_lines(out, &trig);
    backends::<crate::asinh::lanes::Asinh>(out, "lanes_asinh", true, &asinh_pool(&mut rng));
    backends::<crate::erfcx::lanes::Erfcx>(out, "lanes_erfcx", true, &erfcx_pool(&mut rng));
    backends::<crate::normal_distribution::lanes::Normal<0>>(
        out,
        "lanes_normal_pdf",
        true,
        &normal_pdf_pool(&mut rng),
    );
    let cdf_pool = normal_cdf_pool(&mut rng);
    backends::<crate::normal_distribution::lanes::Normal<1>>(
        out,
        "lanes_normal_cdf",
        true,
        &cdf_pool,
    );
    backends::<crate::normal_distribution::lanes::Normal<2>>(
        out,
        "lanes_normal_ccdf",
        true,
        &cdf_pool,
    );
    backends::<crate::normal_distribution::lanes::Normal<3>>(
        out,
        "lanes_normal_centered",
        true,
        &cdf_pool,
    );
    backends::<crate::log2::lanes::Radix<false>>(
        out,
        "lanes_log2",
        true,
        &radix_pool(&mut rng, false),
    );
    backends::<crate::log2::lanes::Radix<true>>(
        out,
        "lanes_log10",
        true,
        &radix_pool(&mut rng, true),
    );
    backends::<crate::normal_distribution::lanes::Normal<4>>(
        out,
        "lanes_normal_log_cdf",
        true,
        &normal_log_cdf_pool(&mut rng),
    );
    fast_lines(out, &mut rng);
    bvn_lines(out, &mut rng);
    slice_lines(out);
}

/// The lengths a public slice function is run at: below, at and past every
/// backend's width, so chunks, narrower backends and a scalar remainder occur.
const SLICE_LENGTHS: [usize; 9] = [1, 2, 3, 5, 7, 8, 11, 17, 19];

/// One line per length: the public slice function's name, its arguments and the
/// words it wrote. `formal/extraction` compares them with the slice driver
/// model (`formal/binary64/LaneDriver.v`) over the extracted lane kernels.
fn slice_line(out: &mut String, name: &str, args: &[&[f64]], results: &[&[f64]]) {
    write!(out, "slice_{name}").unwrap();
    for x in args.iter().flat_map(|a| a.iter()) {
        write!(out, " {:016x}", x.to_bits()).unwrap();
    }
    out.push_str(" :");
    for y in results.iter().flat_map(|a| a.iter()) {
        write!(out, " {:016x}", y.to_bits()).unwrap();
    }
    out.push('\n');
}

/// The public slice functions of one argument, each on its kernel's pool.
fn unary_slices(out: &mut String, rng: &mut SplitMix64) {
    use crate::elementary as e;
    use crate::fast;
    use crate::normal as n;
    type Slice = fn(&[f64], &mut [f64]);
    let trig = trig_pool(rng);
    let cdf = normal_cdf_pool(rng);
    let functions: [(&str, Slice, Vec<f64>); 25] = [
        ("exp", e::exp_slice, exp_pool(rng)),
        ("exp2", e::exp2_slice, exp2_pool(rng)),
        ("expm1", e::expm1_slice, expm1_pool(rng)),
        ("ln", e::ln_slice, ln_pool(rng)),
        ("ln1p", e::ln_1p_slice, ln1p_pool(rng)),
        ("log2", e::log2_slice, radix_pool(rng, false)),
        ("log10", e::log10_slice, radix_pool(rng, true)),
        ("sin", e::sin_slice, trig.clone()),
        ("cos", e::cos_slice, trig.clone()),
        ("tan", e::tan_slice, trig),
        ("asin", e::asin_slice, asin_pool(rng)),
        ("asinh", e::asinh_slice, asinh_pool(rng)),
        ("erfcx", n::erfcx_slice, erfcx_pool(rng)),
        ("normal_pdf", n::norm_pdf_slice, normal_pdf_pool(rng)),
        ("normal_cdf", n::norm_cdf_slice, cdf.clone()),
        ("normal_ccdf", n::norm_ccdf_slice, cdf.clone()),
        ("normal_centered", n::norm_cdf_centered_slice, cdf),
        (
            "normal_log_cdf",
            n::log_norm_cdf_slice,
            normal_log_cdf_pool(rng),
        ),
        ("fast_exp", fast::elementary::exp_slice, fast_exp_pool(rng)),
        (
            "fast_exp_coarse",
            fast::elementary::exp_coarse_slice,
            fast_exp_pool(rng),
        ),
        ("fast_ln", fast::elementary::ln_slice, ln_pool(rng)),
        ("fast_cdf", fast::normal::norm_cdf_slice, fast_cdf_pool(rng)),
        (
            "fast_log_cdf",
            fast::normal::log_norm_cdf_slice,
            fast_cdf_pool(rng),
        ),
        ("exp_tail", e::exp_slice, exp_pool(rng)),
        (
            "fast_exp_tail",
            fast::elementary::exp_slice,
            fast_exp_pool(rng),
        ),
    ];
    // A long four-region slice forces full flushes and a partial buffer on
    // wide x86. Compare in original order with the ungrouped extracted map.
    let mixed: Vec<_> = (0..257).map(crate::erfcx::tests::interleaved).collect();
    let mut result = vec![0.; mixed.len()];
    n::erfcx_slice(&mixed, &mut result);
    slice_line(out, "erfcx", &[&mixed], &[&result]);
    for (name, function, pool) in functions {
        let mut start = 0;
        for len in SLICE_LENGTHS {
            let x = &pool[start..start + len];
            let mut y = vec![0.0; len];
            function(x, &mut y);
            slice_line(out, name.trim_end_matches("_tail"), &[x], &[&y]);
            start += len;
        }
    }
}

/// The public slice functions of more than one argument or result.
fn slice_lines(out: &mut String) {
    use crate::bivariate_normal::{BivariateNormal, bivariate_norm_cdf_slice};
    let mut rng = SplitMix64::new(0x6c61_6e65_7300_0002);
    unary_slices(out, &mut rng);
    let (ys, xs) = atan2_pool(&mut rng);
    let sincos = trig_pool(&mut rng);
    let mut start = 0;
    for len in SLICE_LENGTHS {
        let (y, x) = (&ys[start..start + len], &xs[start..start + len]);
        let mut r = vec![0.0; len];
        crate::elementary::atan2_slice(y, x, &mut r);
        slice_line(out, "atan2", &[y, x], &[&r]);
        let x = &sincos[start..start + len];
        let (mut s, mut c) = (vec![0.0; len], vec![0.0; len]);
        crate::elementary::sincos_slice(x, &mut s, &mut c);
        slice_line(out, "sincos", &[x], &[&s, &c]);
        start += len;
    }
    for (index, len) in SLICE_LENGTHS.into_iter().enumerate() {
        let points: Vec<(f64, f64, f64)> = (0..len)
            .map(|_| {
                let (x, y) = bvn_point(&mut rng);
                (x, y, 2.0 * unit(&mut rng) - 1.0)
            })
            .collect();
        let x: Vec<f64> = points.iter().map(|p| p.0).collect();
        let y: Vec<f64> = points.iter().map(|p| p.1).collect();
        let rho: Vec<f64> = points.iter().map(|p| p.2).collect();
        let mut r = vec![0.0; len];
        bivariate_norm_cdf_slice(&x, &y, &rho, &mut r);
        slice_line(out, "bvn_each", &[&rho, &x, &y], &[&r]);
        // One correlation in each regime, the table shared by the batch.
        let shared = [0.0, 1.0, -1.0, 0.1, -0.6, 0.8, 0.95, -0.95, 0.4][index];
        let table = BivariateNormal::new(shared).expect("a correlation in [-1, 1]");
        table.cdf_slice(&x, &y, &mut r);
        slice_line(out, "bvn_one", &[&[shared], &x, &y], &[&r]);
    }
}
