//! Paired native measurements of the inverse-function rows. See the
//! asin-asinh-atan2-x86 measurement procedure for the separate path count.

use super::{N, atan2, atan2_slice, black_box};
use std::time::Instant;

// Hold placement constant across builds, away from 4 KiB aliasing.
#[repr(align(4096))]
struct Buffer([f64; N + 256]);

pub(super) fn unary(
    name: &str,
    x: &[f64],
    scalar: impl Fn(f64) -> f64,
    slice: impl Fn(&[f64], &mut [f64]),
    bits: bool,
) {
    run(name, x, None, bits, |batch, x, _, out| {
        if batch {
            slice(x, out);
        } else {
            for (o, &v) in out.iter_mut().zip(x) {
                *o = scalar(v);
            }
        }
    });
}

pub(super) fn paired(name: &str, y: &[f64], x: &[f64], bits: bool) {
    run(name, y, Some(x), bits, |batch, y, x, out| {
        if batch {
            atan2_slice(y, x, out);
        } else {
            for ((o, &a), &b) in out.iter_mut().zip(y).zip(x) {
                *o = atan2(a, b);
            }
        }
    });
}

fn run(
    name: &str,
    first: &[f64],
    second: Option<&[f64]>,
    bits: bool,
    call: impl Fn(bool, &[f64], &[f64], &mut [f64]),
) {
    let mut a = Buffer([0.0; N + 256]);
    let mut b = Buffer([0.0; N + 256]);
    let mut c = Buffer([0.0; N + 256]);
    let x = &mut a.0[..N];
    let y = &mut b.0[128..128 + N];
    let out = &mut c.0[256..];
    x.copy_from_slice(first);
    if let Some(second) = second {
        y.copy_from_slice(second);
    }
    if bits {
        println!("bank,{name},scalar");
    }
    call(false, x, y, out);
    let expected: Vec<_> = out.iter().map(|v| v.to_bits()).collect();
    if bits {
        println!("bank,{name},slice");
        out.fill(f64::NAN);
        call(true, x, y, out);
        for i in 0..N {
            assert_eq!(expected[i], out[i].to_bits());
            println!(
                "{:016x},{:016x},{:016x}",
                x[i].to_bits(),
                y[i].to_bits(),
                expected[i]
            );
        }
        return;
    }
    for n in (1..=17).chain([256, N]) {
        let len = N / n * n;
        out.fill(f64::NAN);
        for i in (0..len).step_by(n) {
            call(true, &x[i..i + n], &y[i..i + n], &mut out[i..i + n]);
        }
        assert!(
            out[..len]
                .iter()
                .map(|v| v.to_bits())
                .eq(expected[..len].iter().copied()),
            "{name} length {n}"
        );
        let mut sample = |batch, repetitions| {
            let start = Instant::now();
            for _ in 0..repetitions {
                for i in (0..len).step_by(n) {
                    call(
                        batch,
                        black_box(&x[i..i + n]),
                        if second.is_some() {
                            black_box(&y[i..i + n])
                        } else {
                            &[]
                        },
                        &mut out[i..i + n],
                    );
                }
                black_box(&mut *out);
            }
            start.elapsed().as_nanos()
        };
        // Warm both arms, then choose the same repeat count for both.
        sample(false, 1);
        sample(true, 1);
        let once = sample(false, 1).max(sample(true, 1));
        let reps = (1_000_000 / once.max(1)).max(1);
        for round in 1..=11 {
            for (position, batch) in [false, true, true, false].into_iter().enumerate() {
                let ns = sample(batch, reps);
                println!("{name},{n},{round},{position},{},{ns}", len as u128 * reps);
            }
        }
    }
}
