//! Raw words and decisions are checked before scalar fallback can mask them.
use super::*;
use crate::lanes::tests::bench::{self, Draw, Mode};
use crate::lanes::tests::{Backend, backends};
use crate::test_exact::{entries, word};
use crate::{elementary, trig};

fn corpus() -> std::vec::Vec<f64> {
    let mut xs = std::vec![
        f64::NAN,
        0.5,
        -0.0,
        f64::INFINITY,
        -1.0,
        1.0e-10,
        f64::MAX,
        -f64::MAX
    ];
    for e in 0..2047_u64 {
        for m in [0, 1, (1_u64 << 52) - 1] {
            let bits = (e << 52) | m;
            xs.extend([f64::from_bits(bits), f64::from_bits(bits | (1 << 63))]);
        }
    }
    for center in [
        SIN_IS_X.to_bits(),
        TAN_IS_X.to_bits(),
        COS_SMALL.to_bits(),
        super::super::QUARTER_PI.to_bits(),
    ] {
        for bits in center - 2..=center + 2 {
            xs.extend([f64::from_bits(bits), -f64::from_bits(bits)]);
        }
    }
    for fixture in [
        include_str!("../../../../reference/fixtures/sin_cos.json"),
        include_str!("../../../../reference/fixtures/tan.json"),
    ] {
        for section in ["precise", "cases"] {
            for case in entries(fixture, &[section]) {
                xs.push(word(case, "x"));
            }
        }
    }
    while xs.len() % 8 != 0 {
        xs.push(0.5);
    }
    xs
}

struct Values<'a, const KIND: u8>(&'a [f64]);
impl<const KIND: u8> WithSimd for Values<'_, KIND> {
    type Output = ();
    #[inline(always)]
    fn with<K: Simd>(self, k: K) {
        let (mut accepted, mut rejected, mut screened) = (0, 0, 0);
        for chunk in self.0.chunks_exact(K::LANES) {
            let mut input = K::Array::default();
            input.as_mut().copy_from_slice(chunk);
            let r = prepare::<K, KIND>(input);
            let (s, c) = fast_pair(k, &r);
            let raw = [k.store(s.0), k.store(s.1), k.store(c.0), k.store(c.1)];
            let (value, active) = if KIND == TAN {
                tangent(k, s, c, &r)
            } else {
                (select(k, s, c, &r, KIND == COS), r.active)
            };
            let (hi, lo) = (k.store(value.0), k.store(value.1));
            let decisions = decision(k, value, if KIND == TAN { EPS_TAN } else { EPS }) & active;
            let out = Trig::<KIND>::lanes(k, input);
            let (pair_s, pair_c) = pair(k, input);
            for (lane, &x) in chunk.iter().enumerate() {
                let context = (K::NAME, KIND, x.to_bits());
                assert_eq!(
                    out.as_ref()[lane].to_bits(),
                    Trig::<KIND>::scalar(x).to_bits(),
                    "{context:?}"
                );
                let pair = super::super::sincos(x);
                assert_eq!(
                    (
                        pair_s.as_ref()[lane].to_bits(),
                        pair_c.as_ref()[lane].to_bits()
                    ),
                    (pair.0.to_bits(), pair.1.to_bits()),
                    "{context:?}"
                );
                if r.active >> lane & 1 == 0 {
                    screened += 1;
                    continue;
                }
                let reduced = Reduced::of(x);
                let (s, c) = super::super::fast(&reduced.r);
                for (vector, scalar) in raw.iter().zip([s.hi(), s.lo(), c.hi(), c.lo()]) {
                    assert_eq!(
                        vector.as_ref()[lane].to_bits(),
                        scalar.to_bits(),
                        "{context:?}"
                    );
                }
                let scalar = if KIND == TAN {
                    super::super::tan_fast(&reduced)
                } else {
                    let (swap, negative) = reduced.select(if KIND == COS {
                        Function::Cos
                    } else {
                        Function::Sin
                    });
                    let value = if swap { c } else { s };
                    Some(if negative { value.neg() } else { value })
                };
                assert_eq!(active >> lane & 1 != 0, scalar.is_some(), "{context:?}");
                if let Some(scalar) = scalar {
                    assert_eq!(
                        (hi.as_ref()[lane].to_bits(), lo.as_ref()[lane].to_bits()),
                        (scalar.hi().to_bits(), scalar.lo().to_bits()),
                        "{context:?}"
                    );
                    let d = crate::ln::decide_with(scalar, if KIND == TAN { EPS_TAN } else { EPS });
                    assert_eq!(decisions >> lane & 1 != 0, d.is_some(), "{context:?}");
                    if d.is_some() {
                        accepted += 1;
                    } else {
                        rejected += 1;
                    }
                }
            }
        }
        assert!(accepted > 0 && rejected > 0 && screened > 0);
        std::eprintln!(
            "{} kind={KIND}: {accepted} accepted, {rejected} rejected, {screened} screened",
            K::NAME
        );
    }
}

#[test]
fn trig_lanes_match_scalar_words_and_decisions() {
    let xs = corpus();
    for backend in backends() {
        backend.vectorize(Values::<SIN>(&xs));
        backend.vectorize(Values::<COS>(&xs));
        backend.vectorize(Values::<TAN>(&xs));
    }
}

#[test]
fn trig_slices_preserve_bits_for_short_slices_and_remainders() {
    let xs = corpus();
    for offset in 0..8 {
        for len in 0..35 {
            let x = &xs[offset..offset + len];
            for (batch, scalar) in [
                (
                    crate::elementary::sin_slice as fn(&[f64], &mut [f64]),
                    super::super::sin as fn(f64) -> f64,
                ),
                (crate::elementary::cos_slice, super::super::cos),
                (crate::elementary::tan_slice, super::super::tan),
            ] {
                let mut out = std::vec![0.0; len];
                batch(x, &mut out);
                for (&x, out) in x.iter().zip(out) {
                    assert_eq!(out.to_bits(), scalar(x).to_bits());
                }
            }
            let (mut s, mut c) = (std::vec![0.0; len], std::vec![0.0; len]);
            crate::elementary::sincos_slice(x, &mut s, &mut c);
            for ((&x, s), c) in x.iter().zip(s).zip(c) {
                let expected = super::super::sincos(x);
                assert_eq!(
                    (s.to_bits(), c.to_bits()),
                    (expected.0.to_bits(), expected.1.to_bits())
                );
            }
        }
    }
}

struct Quotients;
impl WithSimd for Quotients {
    type Output = ();
    #[inline(always)]
    fn with<K: Simd>(self, k: K) {
        let cases = [
            [1.0, 0.0, 1.0, 0.0],
            [-1.0, 0.0, 3.0, 0.0],
            [0.0, -0.0, 1.0, 0.0],
            [-0.0, 0.0, -1.0, 0.0],
            [1.0, 0.0, 0.0, 0.0],
            [1.0, 1.0, 1.0, 0.0],
            [f64::NAN, 0.0, 1.0, 0.0],
            [1.0, 0.0, f64::INFINITY, 0.0],
            [f64::from_bits(1), 0.0, 1.0, 0.0],
            [f64::from_bits((1023 + 457) << 52), 0.0, 1.0, 0.0],
            [f64::from_bits((1023 + 458) << 52), 0.0, 1.0, 0.0],
            [f64::from_bits((1023 - 457) << 52), 0.0, 1.0, 0.0],
            [f64::from_bits((1023 - 458) << 52), 0.0, 1.0, 0.0],
        ];
        let mut accepts = 0;
        let mut rejects = 0;
        for start in 0..cases.len() {
            let mut words = [K::Array::default(); 4];
            for lane in 0..K::LANES {
                for (out, value) in words.iter_mut().zip(cases[(start + lane) % cases.len()]) {
                    out.as_mut()[lane] = value;
                }
            }
            let r = Reduction::<K> {
                hi: K::Array::default(),
                lo: K::Array::default(),
                odd: 0,
                sin_negative: 0,
                cos_negative: 0,
                tan_negative: 0,
                active: crate::lanes::lanes_mask::<K>(),
            };
            let (q, admitted) = tangent(
                k,
                (k.load(words[0]), k.load(words[1])),
                (k.load(words[2]), k.load(words[3])),
                &r,
            );
            let (hi, lo) = (k.store(q.0), k.store(q.1));
            for lane in 0..K::LANES {
                let [xh, xl, yh, yl] = cases[(start + lane) % cases.len()];
                let expected = DoubleWord::from_parts(xh, xl)
                    .zip(DoubleWord::from_parts(yh, yl))
                    .and_then(|(x, y)| x.checked_div(y).ok());
                assert_eq!(
                    admitted >> lane & 1 != 0,
                    expected.is_some(),
                    "{} {start} {lane}",
                    K::NAME
                );
                if let Some(expected) = expected {
                    accepts += 1;
                    assert_eq!(
                        (hi.as_ref()[lane].to_bits(), lo.as_ref()[lane].to_bits()),
                        (expected.hi().to_bits(), expected.lo().to_bits()),
                        "{} {start} {lane}",
                        K::NAME
                    );
                } else {
                    rejects += 1;
                }
            }
        }
        assert!(accepts > 0 && rejects > 0);
    }
}

#[test]
fn tangent_division_preserves_admission_boundaries_and_zero_words() {
    for backend in backends() {
        backend.vectorize(Quotients);
    }
}

// The raw-word test above checks these scalar decisions against the vector
// masks. Count paths outside timing, before a rejected lane reruns the owner.
fn decided_by<const KIND: u8>(x: f64) -> (&'static str, f64) {
    let screened = match KIND {
        SIN => x.abs() <= SIN_IS_X,
        COS => x.abs() < COS_SMALL,
        TAN => x.abs() <= TAN_IS_X,
        _ => unreachable!(),
    };
    if !x.is_finite() || screened {
        return ("screen", Trig::<KIND>::scalar(x));
    }
    if KIND == TAN {
        return match trig::tan_fast_crosscheck(x) {
            (_, Some(y)) => ("fast", y),
            (None, _) => ("division_accurate", trig::tan(x)),
            _ => ("accurate", trig::tan(x)),
        };
    }
    let (_, decision, y) = trig::finish_crosscheck(x, KIND == COS);
    (
        if decision.is_some() {
            "fast"
        } else {
            "accurate"
        },
        y,
    )
}

fn pair_path(x: f64) -> (&'static str, [f64; 2]) {
    let (s, sine) = decided_by::<SIN>(x);
    let (c, cosine) = decided_by::<COS>(x);
    let label = match (s, c) {
        ("screen", _) | (_, "screen") => "screen",
        ("fast", "fast") => "fast",
        ("fast", _) => "cos_accurate",
        (_, "fast") => "sin_accurate",
        _ => "both_accurate",
    };
    (label, [sine, cosine])
}

fn evaluate_pairs(
    mode: Mode,
    lanes: &[Backend],
    length: usize,
    xs: &[f64],
    [sine, cosine]: [&mut [f64]; 2],
) {
    for ((x, s), c) in xs
        .chunks(length)
        .zip(sine.chunks_mut(length))
        .zip(cosine.chunks_mut(length))
    {
        let done = match mode {
            Mode::Scalar => 0,
            Mode::Dispatch => {
                elementary::sincos_slice(x, s, c);
                continue;
            }
            Mode::Forced(b) => lanes[b].vectorize(Pairs {
                x,
                sine: s,
                cosine: c,
            }),
            Mode::Chain | Mode::ChainIdentity => unreachable!(),
        };
        for ((&x, s), c) in x[done..].iter().zip(&mut s[done..]).zip(&mut c[done..]) {
            (*s, *c) = elementary::sincos(x);
        }
    }
}

#[test]
fn paired_benchmark_checks_both_outputs_and_remainders() {
    let xs = [0.5, -1.0, 1e100, -0.0, 1.5, -3.0, 0.25, f64::MAX, 2.0];
    let lanes = backends();
    for mode in [Mode::Scalar, Mode::Dispatch]
        .into_iter()
        .chain((0..lanes.len()).map(Mode::Forced))
    {
        let mut sine = [f64::NAN; 9];
        let mut cosine = [f64::NAN; 9];
        evaluate_pairs(mode, &lanes, xs.len(), &xs, [&mut sine, &mut cosine]);
        for (i, &x) in xs.iter().enumerate() {
            let expected = [elementary::sin(x), elementary::cos(x)].map(f64::to_bits);
            assert_eq!([sine[i], cosine[i]].map(f64::to_bits), expected);
            assert_eq!(pair_path(x).1.map(f64::to_bits), expected);
        }
    }
}

#[test]
#[ignore = "same-host release-mode measurement; no timing assertions"]
fn native_performance_trig() {
    use core::f64::consts::{FRAC_PI_2, FRAC_PI_4, PI, TAU};

    static COMMON: Draw = Draw::Uniform(-FRAC_PI_4, FRAC_PI_2);
    static TURN: Draw = Draw::Uniform(-PI, TAU);
    // Every finite binade starting at 2^53, alternating signs.
    static LARGE: Draw = Draw::Mixed(&[
        Draw::Bits(0x4340_0000_0000_0000, 0x3cb0_0000_0000_0000),
        Draw::Bits(0xc340_0000_0000_0000, 0x3cb0_0000_0000_0000),
    ]);
    static BOUNDARY: Draw = Draw::Values(&[
        FRAC_PI_4.next_down(),
        FRAC_PI_4,
        FRAC_PI_4.next_up(),
        FRAC_PI_2.next_down(),
        FRAC_PI_2,
        FRAC_PI_2.next_up(),
        PI.next_down(),
        PI,
        PI.next_up(),
        -FRAC_PI_4.next_down(),
        -FRAC_PI_4,
        -FRAC_PI_4.next_up(),
        -FRAC_PI_2.next_down(),
        -FRAC_PI_2,
        -FRAC_PI_2.next_up(),
        -PI.next_down(),
        -PI,
        -PI.next_up(),
    ]);
    static SCREENED: Draw = Draw::Values(&[
        0.0,
        -0.0,
        f64::from_bits(1),
        -f64::MIN_POSITIVE,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::from_bits(0x7ff8_0000_0000_1234),
    ]);
    static MIXED: [Draw; 4] = [TURN, SCREENED, LARGE, BOUNDARY];
    let workloads = [
        ("common", COMMON),
        ("turn", TURN),
        ("large", LARGE),
        ("boundary", BOUNDARY),
        ("screened", SCREENED),
        ("mixed", Draw::Mixed(&MIXED)),
        ("fallback", Draw::Fallback(&TURN)),
    ];
    bench::unary::<Trig<SIN>>("sin", decided_by::<SIN>, &workloads, elementary::sin_slice);
    bench::unary::<Trig<COS>>("cos", decided_by::<COS>, &workloads, elementary::cos_slice);
    bench::unary::<Trig<TAN>>("tan", decided_by::<TAN>, &workloads, elementary::tan_slice);
    bench::measure(
        "sincos",
        &workloads,
        |x| elementary::sincos(x).into(),
        pair_path,
        evaluate_pairs,
    );
}
