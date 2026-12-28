//! Black-box comparison with the pre-migration Risk APIs. See README.md.
use morphiq_numerics::{
    normal,
    random::{SplitMix64, unit_closed_open},
};
use morphiq_risk::numerics as risk;
use std::{hint::black_box, time::Instant};

const N: usize = 4096;
const PASSES: usize = 128;
type Kernel = fn(&[f64], &mut [f64]);

// Diagnostic for these finite banks only. Pay for classification, packing,
// each public slice call and scattering the results back to the caller.
fn packed(xs: &[f64], ys: &mut [f64]) {
    const BLOCK: usize = 64;
    let mut inputs = [[0.; BLOCK]; 3];
    let mut indices = [[0; BLOCK]; 3];
    let mut used = [0; 3];
    let mut values = [0.; BLOCK];
    let mut flush = |xs: &[f64], positions: &[usize]| {
        normal::erfcx_slice(xs, &mut values[..xs.len()]);
        for (&pos, &y) in positions.iter().zip(&values) {
            ys[pos] = y;
        }
    };
    for (i, &x) in xs.iter().enumerate() {
        let region = usize::from(x >= -0.5) + usize::from(x >= 16.);
        let n = &mut used[region];
        inputs[region][*n] = x;
        indices[region][*n] = i;
        *n += 1;
        if *n == BLOCK {
            flush(&inputs[region], &indices[region]);
            *n = 0;
        }
    }
    for (j, n) in used.into_iter().enumerate() {
        if n != 0 {
            flush(&inputs[j][..n], &indices[j][..n]);
        }
    }
}

fn main() {
    let kernels: [(&str, Kernel); 5] = [
        ("strong", |xs, out| {
            for (y, &x) in out.iter_mut().zip(xs) {
                *y = normal::erfcx(x);
            }
        }),
        ("risk", |xs, out| {
            for (y, &x) in out.iter_mut().zip(xs) {
                *y = risk::erfcx(x);
            }
        }),
        ("strong_slice", normal::erfcx_slice),
        ("packed", packed),
        ("risk_slice", |xs, out| risk::simd::erfcx_slice(out, xs)),
    ];
    for (bank, low, width) in [
        ("pricing", -5., 35.),
        ("table", -0.5, 16.5),
        ("asymptotic", 16., 496.),
        ("reflection", -5., 4.5),
    ] {
        // Match lanes::tests::bench::{seed,draw_one} exactly.
        let seed = format!("erfcx/{bank}")
            .bytes()
            .fold(0xcbf2_9ce4_8422_2325_u64, |h, b| {
                (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3)
            });
        let mut rng = SplitMix64::new(seed);
        let xs: Vec<_> = (0..N)
            .map(|_| low + width * unit_closed_open(rng.next_u64()))
            .collect();
        let answers = kernels.map(|(_, f)| {
            let mut ys = vec![f64::NAN; N];
            f(&xs, &mut ys);
            assert!(ys.iter().all(|y| y.is_finite() && *y > 0.));
            ys
        });
        for (i, x) in xs.iter().enumerate() {
            let [s, r, ss, grouped, rs] = answers.each_ref().map(|ys| ys[i].to_bits());
            assert_eq!(s, ss);
            assert_eq!(s, grouped);
            println!(
                "bits,{bank},{:016x},{s:016x},{r:016x},{ss:016x},{rs:016x}",
                x.to_bits()
            );
        }
        let mut ys = vec![0.; N];
        for round in 0..=11 {
            for j in 0..kernels.len() {
                let (mode, f) = kernels[(round + j) % kernels.len()];
                let start = Instant::now();
                for _ in 0..PASSES {
                    f(black_box(&xs), black_box(&mut ys));
                    black_box(&ys);
                }
                let ns = start.elapsed().as_nanos();
                println!("sample,{bank},{mode},{round},{ns},{PASSES},{N}");
            }
        }
    }
}
