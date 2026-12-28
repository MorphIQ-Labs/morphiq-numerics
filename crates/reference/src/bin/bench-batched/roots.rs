//! Internal square-root routing experiment. Run the same caller with two
//! linked implementations as described in scripts/bench_sqrt/README.md.

use super::{N, atan2, atan2_slice, black_box};
use morphiq_numerics::{elementary, fast, interval::FiniteInterval, random};
use std::time::Instant;

pub(super) struct Probe(usize);

impl Probe {
    pub(super) fn from_args() -> Self {
        let passes = std::env::args()
            .nth(2)
            .expect("pass count")
            .parse()
            .unwrap();
        if passes == 0 {
            let mut buf = [0; 64];
            let digest = morphiq_numerics_digest::corpus_digest_hex(&mut buf);
            assert_eq!(digest, include_str!("../../../determinism.sha256").trim());
            println!("digest,{digest}");
        }
        Self(passes)
    }

    fn run<T: Default + Copy>(
        &self,
        name: &str,
        mut call: impl FnMut(&mut [T]),
        bits: impl Fn(T) -> (u64, u64),
    ) {
        let mut out = vec![T::default(); N];
        call(&mut out);
        if self.0 == 0 {
            println!("bank,{name}");
            for v in out {
                let (a, b) = bits(v);
                println!("{a:016x},{b:016x}");
            }
            return;
        }
        let start = Instant::now();
        for _ in 0..self.0 {
            call(black_box(&mut out));
            black_box(&out);
        }
        println!("{name},{}", start.elapsed().as_nanos());
    }

    pub(super) fn unary(
        &self,
        name: &str,
        x: &[f64],
        scalar: impl Fn(f64) -> f64,
        slice: impl Fn(&[f64], &mut [f64]),
    ) {
        self.run(
            &format!("{name}_scalar"),
            |out| {
                for (o, &v) in out.iter_mut().zip(black_box(x)) {
                    *o = scalar(v);
                }
            },
            single,
        );
        self.run(
            &format!("{name}_slice"),
            |out| slice(black_box(x), out),
            single,
        );
    }

    pub(super) fn paired(&self, name: &str, y: &[f64], x: &[f64]) {
        self.run(
            &format!("{name}_scalar"),
            |out| {
                for ((o, &a), &b) in out.iter_mut().zip(black_box(y)).zip(black_box(x)) {
                    *o = atan2(a, b);
                }
            },
            single,
        );
        self.run(
            &format!("{name}_slice"),
            |out| atan2_slice(black_box(y), black_box(x), out),
            single,
        );
    }

    pub(super) fn remaining(&self) {
        let mut rng = random::SplitMix64::new(217);
        let mut a: Vec<_> = (0..N).map(|_| rng.next_u64()).collect();
        let mut b: Vec<_> = (0..N).map(|_| rng.next_u64()).collect();
        a[..2].copy_from_slice(&[0, u64::MAX]);
        b[..2].copy_from_slice(&[u64::MAX, 0]);
        self.run(
            "normal_pair",
            |out| {
                for ((o, &u), &v) in out.iter_mut().zip(black_box(&a)).zip(black_box(&b)) {
                    *o = random::normal_pair(u, v);
                }
            },
            pair,
        );
        self.run(
            "fast_pair",
            |out| {
                for ((o, &u), &v) in out.iter_mut().zip(black_box(&a)).zip(black_box(&b)) {
                    *o = fast::random::normal_pair(u, v);
                }
            },
            pair,
        );
        self.run(
            "fast_pair_slice",
            |out| fast::random::normal_pair_slice(black_box(&a), black_box(&b), out),
            pair,
        );

        // Draw nonnegative finite encodings, including extreme endpoints.
        let value = |v: u64| f64::from_bits(v % (f64::MAX.to_bits() + 1));
        let mut intervals: Vec<_> = a
            .iter()
            .zip(&b)
            .map(|(&u, &v)| {
                let (x, y) = (value(u), value(v));
                FiniteInterval::new(x.min(y), x.max(y)).unwrap()
            })
            .collect();
        intervals[0] = FiniteInterval::new(-0.0, f64::from_bits(1)).unwrap();
        intervals[1] = FiniteInterval::new(f64::MIN_POSITIVE, f64::MAX).unwrap();
        self.run(
            "interval",
            |out| {
                for (o, &input) in out.iter_mut().zip(black_box(&intervals)) {
                    let v = input.checked_sqrt().unwrap();
                    *o = (v.lower(), v.upper());
                }
            },
            pair,
        );
        // This caller uses both interval endpoints and the integer public
        // root for the central estimate. Construct the states outside timing.
        let states: Vec<_> = a
            .iter()
            .zip(&b)
            .map(|(&u, &v)| {
                let mut state = morphiq_numerics::reduce::Moments2::new();
                state.push(random::unit_open(u)).unwrap();
                state.push(random::unit_open(v)).unwrap();
                state
            })
            .collect();
        self.run(
            "standard_error",
            |out| {
                for (o, state) in out.iter_mut().zip(black_box(&states)) {
                    let estimate = state.standard_error().unwrap();
                    *o = (estimate.value(), estimate.absolute_error());
                }
            },
            pair,
        );
        self.run(
            "public_sqrt",
            |out| {
                for (o, &input) in out.iter_mut().zip(black_box(&intervals)) {
                    *o = elementary::sqrt(input.upper());
                }
            },
            single,
        );
    }
}

fn pair((a, b): (f64, f64)) -> (u64, u64) {
    (a.to_bits(), b.to_bits())
}
fn single(v: f64) -> (u64, u64) {
    (v.to_bits(), 0)
}
