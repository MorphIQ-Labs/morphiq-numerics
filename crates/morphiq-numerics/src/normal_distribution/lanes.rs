//! Scalar composition sequences on all supported SIMD backends.
use morphiq_numerics_arch::Simd;

use super::{Operation, SMALL, TINY, tables};
use crate::lanes::{
    Dw, Kernel, add_dw, add_f64, fast_two_sum, lanes_mask, mask_from, two_prod, two_sum,
};

pub(crate) struct Normal<const OP: u8>;

fn operation<const OP: u8>() -> Operation {
    match OP {
        0 => Operation::Pdf,
        1 | 2 => Operation::Cdf,
        3 => Operation::Centered,
        4 => Operation::LogCdf,
        _ => unreachable!(),
    }
}

#[inline(always)]
fn constant<K: Simd>(k: K, x: (f64, f64)) -> Dw<K> {
    two_sum(k, k.splat(x.0), k.splat(x.1))
}

#[inline(always)]
pub(super) fn mul<K: Simd>(k: K, a: Dw<K>, b: Dw<K>) -> Dw<K> {
    crate::lanes::mul_dw(k, a, b)
}

#[inline(always)]
fn mul_f64<K: Simd>(k: K, a: Dw<K>, b: K::F) -> Dw<K> {
    let (p, e) = two_prod(k, a.0, b);
    let (h, l) = fast_two_sum(k, p, k.mul(a.1, b));
    fast_two_sum(k, h, k.add(l, e))
}

#[inline(always)]
fn neg<K: Simd>(k: K, a: Dw<K>) -> Dw<K> {
    (k.neg(a.0), k.neg(a.1))
}

#[inline(always)]
fn select<K: Simd>(k: K, mask: K::M, a: Dw<K>, b: Dw<K>) -> Dw<K> {
    (k.select(mask, a.0, b.0), k.select(mask, a.1, b.1))
}

#[cfg_attr(not(debug_assertions), inline(always))]
fn center<K: Simd>(k: K, x: K::F) -> Dw<K> {
    let density = constant(k, tables::DENSITY);
    let leading = mul_f64(k, density, x);
    let small = k.lt(k.abs(x), k.splat(SMALL));
    if k.mask_bits(small) == lanes_mask::<K>() {
        return leading;
    }
    let regular = k.select(small, k.splat(0.25), x);
    let z = two_prod(k, regular, regular);
    let mut tail = k.splat(tables::CENTER[12].0);
    for n in (4..12).rev() {
        tail = k.add(k.splat(tables::CENTER[n].0), k.mul(z.0, tail));
    }
    let mut p = add_dw(k, constant(k, tables::CENTER[3]), mul_f64(k, z, tail));
    for n in (0..3).rev() {
        p = add_dw(k, constant(k, tables::CENTER[n]), mul(k, z, p));
    }
    select(k, small, leading, mul(k, leading, p))
}

/// `center_first_parts`, with the scalar operation sequence in every lane.
/// Inputs are restricted to SMALL <= |x| <= 1/2 by the caller.
#[inline(always)]
fn center_first_parts<K: Simd>(k: K, x: K::F) -> Dw<K> {
    let (zh, zl) = two_prod(k, x, x);
    let c1 = tables::CENTER[1];
    let (e1h, e1p) = two_prod(k, k.splat(c1.0), zh);
    let e1l = k.add(
        e1p,
        k.add(k.mul(k.splat(c1.0), zl), k.mul(k.splat(c1.1), zh)),
    );
    let mut tail = k.splat(tables::CENTER[12].0);
    for n in (4..12).rev() {
        tail = k.add(k.splat(tables::CENTER[n].0), k.mul(zh, tail));
    }
    let t3 = k.add(k.splat(tables::CENTER[3].0), k.mul(zh, tail));
    let e2 = k.mul(
        k.mul(zh, zh),
        k.add(k.splat(tables::CENTER[2].0), k.mul(zh, t3)),
    );
    let (dh, dp) = two_prod(k, k.splat(tables::DENSITY.0), x);
    let dl = k.add(dp, k.mul(k.splat(tables::DENSITY.1), x));
    let (ph, pp) = two_prod(k, dh, e1h);
    let rest = k.add(
        dl,
        k.add(
            pp,
            k.add(k.add(k.mul(dh, e1l), k.mul(dl, e1h)), k.mul(dh, e2)),
        ),
    );
    let (s, t) = fast_two_sum(k, dh, ph);
    fast_two_sum(k, s, k.add(t, rest))
}

#[cfg_attr(not(debug_assertions), inline(always))]
fn center_first<K: Simd>(k: K, op: Operation, x: K::F) -> (K::F, u64) {
    let (ch, cl) = center_first_parts(k, x);
    let e = k.mul(k.abs(ch), k.splat(super::E_CENTER_FIRST));
    let (y, w) = match op {
        Operation::Centered => (ch, cl),
        Operation::Cdf => {
            let (u, v) = fast_two_sum(k, k.splat(0.5), ch);
            (u, k.add(v, cl))
        }
        _ => return (k.splat(0.0), 0),
    };
    let low = k.add(y, k.sub(w, e));
    let high = k.add(y, k.add(w, e));
    (low, k.mask_bits(k.eq_u(k.to_bits(low), k.to_bits(high))))
}

/// `fast_decide` for `TINY <= |x| < SMALL`, with the scalar operation sequence
/// in every lane: the series is its leading term. The low endpoint, and the
/// lanes whose rounding test decides.
#[cfg_attr(not(debug_assertions), inline(always))]
fn small<K: Simd>(k: K, op: Operation, x: K::F) -> (K::F, u64) {
    let c = mul_f64(k, constant(k, tables::DENSITY), x);
    let y = if matches!(op, Operation::Cdf) {
        add_f64(k, c, k.splat(0.5))
    } else {
        c
    };
    let e = k.mul(k.abs(y.0), k.splat(super::guard(op)));
    let low = k.add(y.0, k.sub(y.1, e));
    let high = k.add(y.0, k.add(y.1, e));
    (low, k.mask_bits(k.eq_u(k.to_bits(low), k.to_bits(high))))
}

/// `density_first`, with the scalar operation sequence in every lane: the
/// scaled low endpoint, and the lanes whose rounding test decides.
/// Inputs are restricted to SMALL <= |x| <= 37 by the caller.
#[inline(always)]
fn density_first<K: Simd>(k: K, x: K::F) -> (K::F, u64) {
    let a = k.abs(x);
    let (h, l) = two_prod(k, a, k.mul(k.splat(-0.5), a));
    let (s, e) = two_sum(k, h, k.splat(-tables::LN_SQRT_2PI.0));
    let se = k.add(e, k.sub(l, k.splat(tables::LN_SQRT_2PI.1)));
    let (y, scale) = crate::exp::lanes::stage_a_double_word(k, s, se);
    let (low, decided) = crate::exp::lanes::decide(k, y, super::E_DENSITY_FIRST);
    (k.mul(low, scale), decided)
}

#[cfg_attr(not(debug_assertions), inline(always))]
fn gaussian<K: Simd>(k: K, x: K::F) -> (Dw<K>, K::F) {
    gaussian_scaled::<K, 0>(k, x)
}

#[inline(always)]
pub(super) fn gaussian_scaled<K: Simd, const SHIFT: i32>(k: K, x: K::F) -> (Dw<K>, K::F) {
    let x = k.select(k.lt(x, k.splat(SMALL)), k.splat(0.0), x);
    let (h, l) = two_prod(k, x, k.mul(k.splat(-0.5), x));
    let (y, n) = crate::exp::lanes::stage_b_double_word(k, h, l);
    let mut scale = K::Array::default();
    for (i, &n) in k.store(n).as_ref().iter().enumerate() {
        scale.as_mut()[i] = super::pow2((n as i32).div_euclid(512) + SHIFT);
    }
    (two_sum(k, y.0, y.1), k.load(scale))
}

#[inline(always)]
fn scaled<K: Simd>(k: K, y: Dw<K>, scale: K::F) -> Dw<K> {
    two_sum(k, k.mul(y.0, scale), k.mul(y.1, scale))
}

#[cfg_attr(not(debug_assertions), inline(always))]
pub(super) fn scaled_erfcx<K: Simd>(k: K, x: K::F) -> Dw<K> {
    let z = mul_f64(k, constant(k, tables::INV_SQRT2), x);
    let table = k.lt(z.0, k.splat(16.0));
    let table_bits = k.mask_bits(table);
    let mut f = (k.splat(0.0), k.splat(0.0));
    if table_bits != 0 {
        f = crate::erfcx::lanes::table(k, k.select(table, z.0, k.splat(1.0)));
    }
    if table_bits != lanes_mask::<K>() {
        let a = crate::erfcx::lanes::asymptotic(k, k.select(table, k.splat(16.0), z.0));
        f = select(k, table, f, a);
    }
    let derivative = k.sub(
        k.mul(k.mul(k.splat(2.0), z.0), f.0),
        k.splat(tables::TWO_INV_SQRT_PI.0),
    );
    // |f.0| dominates the corrected low word, as in the scalar `Dw::fast_sum`.
    fast_two_sum(k, f.0, k.add(f.1, k.mul(z.1, derivative)))
}

#[cfg_attr(not(debug_assertions), inline(always))]
fn tail<K: Simd>(k: K, x: K::F) -> Dw<K> {
    let (g, scale) = gaussian(k, x);
    scaled(k, mul(k, g, scaled_erfcx(k, x)), k.mul(scale, k.splat(0.5)))
}

/// `tail_first_parts`, with the scalar operation sequence in every lane.
/// Inputs are restricted to 1/2 < a <= 36 by the caller.
#[cfg_attr(not(debug_assertions), inline(always))]
fn tail_first_parts<K: Simd>(k: K, a: K::F) -> Dw<K> {
    let (h, l) = two_prod(k, a, k.mul(k.splat(-0.5), a));
    let (y, scale) = crate::exp::lanes::stage_a_double_word(k, h, l);
    let f = scaled_erfcx(k, a);
    let (p, pe) = two_prod(k, y.0, f.0);
    let pl = k.add(pe, k.add(k.mul(y.0, f.1), k.mul(y.1, f.0)));
    let scale = k.mul(scale, k.splat(0.5));
    (k.mul(p, scale), k.mul(pl, scale))
}

/// `tail_first`: the low endpoint, and the lanes whose rounding test decides.
#[cfg_attr(not(debug_assertions), inline(always))]
fn tail_first<K: Simd>(k: K, op: Operation, x: K::F, a: K::F) -> (K::F, u64) {
    let (qh, ql) = tail_first_parts(k, a);
    let negative = k.lt(x, k.splat(0.0));
    let e = k.mul(qh, k.splat(super::E_TAIL_FIRST));
    let one = k.add(e, k.splat(super::E_TAIL_FIRST_ONE));
    let c = k.splat(if matches!(op, Operation::Cdf) {
        1.0
    } else {
        0.5
    });
    let (s, t) = fast_two_sum(k, c, k.neg(qh));
    let complement = (s, k.sub(t, ql));
    let (y, e) = if matches!(op, Operation::Cdf) {
        (
            select(k, negative, (qh, ql), complement),
            k.select(negative, e, one),
        )
    } else {
        (select(k, negative, neg(k, complement), complement), one)
    };
    let low = k.add(y.0, k.sub(y.1, e));
    let high = k.add(y.0, k.add(y.1, e));
    (low, k.mask_bits(k.eq_u(k.to_bits(low), k.to_bits(high))))
}

/// The CDF family's first stages, each lane by its own region. Inputs are
/// restricted to SMALL <= |x| <= 36 by the caller.
#[cfg_attr(not(debug_assertions), inline(always))]
fn cdf_first<K: Simd>(k: K, op: Operation, x: K::F) -> (K::F, u64) {
    let a = k.abs(x);
    let central = k.le(a, k.splat(0.5));
    let bits = k.mask_bits(central);
    if bits == lanes_mask::<K>() {
        return center_first(k, op, x);
    }
    if bits == 0 {
        return tail_first(k, op, x, a);
    }
    let (c, dc) = center_first(k, op, k.select(central, x, k.splat(0.25)));
    let (t, dt) = tail_first(k, op, x, k.select(central, k.splat(1.0), a));
    (k.select(central, c, t), dc & bits | dt & !bits)
}

#[cfg_attr(not(debug_assertions), inline(always))]
fn log_dw<K: Simd>(k: K, x: Dw<K>) -> Dw<K> {
    let (h, l, _) = crate::ln::lanes::normal_parts(k, x.0);
    add_f64(k, two_sum(k, h, l), k.div(x.1, x.0))
}

#[cfg_attr(not(debug_assertions), inline(always))]
fn log_complement<K: Simd>(k: K, q: Dw<K>) -> Dw<K> {
    let tiny = k.lt(q.0, k.splat(f64::from_bits(0x3c90_0000_0000_0000)));
    let bits = k.mask_bits(tiny);
    let mut y = (k.splat(0.0), k.splat(0.0));
    if bits != 0 {
        y = two_sum(
            k,
            k.neg(q.0),
            k.sub(k.neg(q.1), k.mul(k.mul(k.splat(0.5), q.0), q.0)),
        );
    }
    if bits != lanes_mask::<K>() {
        let active = k.select(tiny, k.splat(0.25), q.0);
        let b = crate::ln::lanes::stage_b::value(k, k.neg(active));
        let regular = two_sum(k, b.0, k.sub(b.1, k.div(q.1, k.sub(k.splat(1.0), active))));
        y = select(k, tiny, y, regular);
    }
    y
}

/// Log-CDF candidates for TINY <= |x| <= 37. The caller screens special
/// values and replaces inactive lanes before entering here.
// In debug builds, keep a call boundary so composing several kernels does
// not accumulate every intrinsic temporary in one multi-megabyte frame.
// Optimized builds inline into the backend's target-feature context.
#[cfg_attr(not(debug_assertions), inline(always))]
fn log_candidate<K: Simd>(k: K, x: K::F) -> Dw<K> {
    let a = k.abs(x);
    let central = k.le(a, k.splat(0.5));
    let central_bits = k.mask_bits(central);
    let mut y = (k.splat(0.0), k.splat(0.0));
    if central_bits != 0 {
        let c = center(k, k.select(central, x, k.splat(0.25)));
        y = log_dw(k, add_f64(k, c, k.splat(0.5)));
    }
    if central_bits == lanes_mask::<K>() {
        return y;
    }
    let a = k.select(central, k.splat(1.0), a);
    let negative = k.lt(x, k.splat(0.0));
    let negative_bits = k.mask_bits(negative) & !central_bits;
    let positive_bits = !k.mask_bits(negative) & !central_bits & lanes_mask::<K>();
    let mut z = (k.splat(0.0), k.splat(0.0));
    if negative_bits != 0 {
        let input = k.select(mask_from(k, negative_bits), a, k.splat(1.0));
        let square = two_prod(k, input, k.mul(k.splat(-0.5), input));
        let ln = add_dw(
            k,
            log_dw(k, scaled_erfcx(k, input)),
            neg(k, constant(k, tables::LN2)),
        );
        z = add_dw(k, two_sum(k, square.0, square.1), ln);
    }
    if positive_bits != 0 {
        let input = k.select(mask_from(k, positive_bits), a, k.splat(1.0));
        z = select(k, negative, z, log_complement(k, tail(k, input)));
    }
    select(k, central, y, z)
}

impl<const OP: u8> Kernel for Normal<OP> {
    // Every scalar completion loop calls this. Inlined into them, the scalar
    // function's stages multiply the log-CDF kernel's code size.
    #[inline(never)]
    fn scalar(x: f64) -> f64 {
        if OP == 2 && !x.is_nan() {
            super::evaluate(Operation::Cdf, -x)
        } else {
            super::evaluate(operation::<OP>(), x)
        }
    }

    #[inline(always)]
    fn lanes<K: Simd>(k: K, input: K::Array) -> K::Array {
        let op = operation::<OP>();
        let xv = if OP == 2 {
            k.neg(k.load(input))
        } else {
            k.load(input)
        };
        let all = lanes_mask::<K>();
        // The domain screen establishes every lane's eligibility without
        // scalar screening or far-tail routing.
        if matches!(op, Operation::Cdf | Operation::Centered)
            && k.mask_bits(k.le(k.abs(xv), k.splat(0.5))) == all
            && k.mask_bits(k.le(k.splat(SMALL), k.abs(xv))) == all
        {
            let (value, accepted) = center_first(k, op, xv);
            let mut out = k.store(value);
            if accepted != all {
                Self::cdf_rest(
                    &mut out,
                    input.as_ref(),
                    k.store(xv).as_ref(),
                    all,
                    accepted,
                );
            }
            return out;
        }
        // Saturation is itself a vector operation. Ordered comparisons keep
        // NaN payloads on the scalar special-value path.
        match op {
            Operation::Pdf if k.mask_bits(k.lt(k.abs(xv), k.splat(SMALL))) == all => {
                return k.store(k.splat(tables::DENSITY.0));
            }
            Operation::Pdf if k.mask_bits(k.le(k.splat(tables::PDF_ZERO), k.abs(xv))) == all => {
                return k.store(k.splat(0.0));
            }
            Operation::Cdf if k.mask_bits(k.le(k.splat(tables::CDF_ONE), xv)) == all => {
                return k.store(k.splat(1.0));
            }
            Operation::Cdf if k.mask_bits(k.le(xv, k.splat(-tables::TAIL_ZERO))) == all => {
                return k.store(k.splat(0.0));
            }
            Operation::Centered
                if k.mask_bits(k.le(k.splat(tables::CENTERED_HALF), k.abs(xv))) == all =>
            {
                return k.store(k.to_float(k.or_u(
                    k.splat_bits(0.5_f64.to_bits()),
                    k.and_u(k.to_bits(xv), k.splat_bits(1 << 63)),
                )));
            }
            Operation::LogCdf if k.mask_bits(k.le(k.splat(tables::TAIL_ZERO), xv)) == all => {
                return k.store(k.splat(-0.0));
            }
            Operation::LogCdf if k.mask_bits(k.le(xv, k.splat(-tables::LOG_OVERFLOW))) == all => {
                return k.store(k.splat(f64::NEG_INFINITY));
            }
            _ => {}
        }
        if OP == 3 {
            return Self::cdf_regular(k, input, xv);
        }
        let a = k.abs(xv);
        let far = k.lt(k.splat(37.0), a);
        // Most chunks need neither finite-tail nor far-log routing. NaNs
        // also take regular's scalar special-value path.
        if k.mask_bits(far) == 0 {
            return Self::near(k, input);
        }
        let range = k.and_m(
            far,
            k.lt(
                a,
                k.splat(if OP == 0 {
                    tables::PDF_ZERO
                } else {
                    tables::TAIL_ZERO
                }),
            ),
        );
        let eligible = match operation::<OP>() {
            Operation::Pdf => range,
            Operation::Cdf => k.and_m(range, k.lt(xv, k.splat(0.0))),
            Operation::LogCdf => k.and_m(range, k.lt(k.splat(0.0), xv)),
            Operation::Centered => unreachable!(),
        };
        let active = k.mask_bits(eligible);
        if active.count_ones() < 2 {
            return Self::near(k, input);
        }
        let argument = k.select(eligible, a, k.splat(38.0));
        let (value, accepted) = super::finite_tail::lanes::decide(k, operation::<OP>(), argument);
        let mut out = if active == lanes_mask::<K>() {
            k.store(value)
        } else {
            let ordinary = Self::near(k, k.store(k.select(eligible, k.splat(0.0), k.load(input))));
            k.store(k.select(eligible, value, k.load(ordinary)))
        };
        let pending = active & !accepted;
        if pending != 0 {
            for (i, value) in out.as_mut().iter_mut().enumerate() {
                if pending >> i & 1 != 0 {
                    let argument = if OP == 2 {
                        -input.as_ref()[i]
                    } else {
                        input.as_ref()[i]
                    };
                    *value = super::accurate::evaluate(operation::<OP>(), argument);
                }
            }
        }
        out
    }
}

impl<const OP: u8> Normal<OP> {
    /// Every operation's lanes outside its finite tail.
    #[inline(always)]
    fn near<K: Simd>(k: K, input: K::Array) -> K::Array {
        match OP {
            1 => Self::cdf_regular(k, input, k.load(input)),
            2 => Self::cdf_regular(k, input, k.neg(k.load(input))),
            4 => Self::log_lanes(k, input),
            _ => Self::regular(k, input),
        }
    }

    /// The CDF family's first stages on the lanes in their domain; `x` is
    /// the argument of `operation::<OP>()`. A lane its rounding test leaves
    /// undecided goes on to the scalar later stages, and a lane outside the
    /// domain, NaNs included, to the scalar function. A chunk wholly below the
    /// domain runs `small`.
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn cdf_regular<K: Simd>(k: K, input: K::Array, x: K::F) -> K::Array {
        let op = operation::<OP>();
        let a = k.abs(x);
        // No argument in this domain is a special value.
        let below = if matches!(op, Operation::Cdf) {
            k.lt(x, k.splat(tables::CDF_ONE))
        } else {
            k.lt(a, k.splat(tables::CENTERED_HALF))
        };
        let inside = k.and_m(k.le(k.splat(SMALL), a), k.le(a, k.splat(36.0)));
        let inside = k.and_m(inside, below);
        let active = k.mask_bits(inside);
        let central = k.mask_bits(k.le(a, k.splat(0.5))) & active;
        // Two lanes in different regions, or a single active lane, do not
        // repay the vector setup.
        let split = K::LANES == 2 && central != 0 && central != active;
        if active.count_ones() <= 1 || split {
            let all = lanes_mask::<K>();
            if k.mask_bits(k.lt(a, k.splat(SMALL))) == all
                && k.mask_bits(k.le(k.splat(TINY), a)) == all
            {
                let (value, accepted) = small(k, op, x);
                let mut out = k.store(value);
                if accepted != all {
                    Self::cdf_rest(&mut out, input.as_ref(), k.store(x).as_ref(), all, accepted);
                }
                return out;
            }
            let mut out = input;
            for v in out.as_mut() {
                *v = Self::scalar(*v);
            }
            return out;
        }
        let x = k.select(inside, x, k.splat(0.25));
        let (value, accepted) = cdf_first(k, op, x);
        let mut out = k.store(value);
        if accepted & active != lanes_mask::<K>() {
            Self::cdf_rest(
                &mut out,
                input.as_ref(),
                k.store(x).as_ref(),
                active,
                accepted,
            );
        }
        out
    }

    /// The lanes `cdf_regular`'s first stages do not decide.
    #[cold]
    #[inline(never)]
    fn cdf_rest(out: &mut impl AsMut<[f64]>, input: &[f64], x: &[f64], active: u64, accepted: u64) {
        let op = operation::<OP>();
        for (i, o) in out.as_mut().iter_mut().enumerate() {
            if active >> i & 1 == 0 {
                *o = Self::scalar(input[i]);
            } else if accepted >> i & 1 == 0 {
                *o = super::later_stages(op, x[i]);
            }
        }
    }

    #[cfg_attr(not(debug_assertions), inline(always))]
    fn log_lanes<K: Simd>(k: K, input: K::Array) -> K::Array {
        let x = k.load(input);
        let far = k.and_m(
            k.lt(x, k.splat(-37.0)),
            k.lt(k.splat(-tables::LOG_OVERFLOW), x),
        );
        let active = k.mask_bits(far);
        if active.count_ones() < 2 {
            return Self::regular(k, input);
        }
        let a = k.neg(k.select(far, x, k.splat(-38.0)));
        let (tail, accepted) = super::log_tail::lanes::decide(k, a);
        let mut out = if active == lanes_mask::<K>() {
            k.store(tail)
        } else {
            // Zero is a special value. It excludes far-tail lanes from the
            // ordinary polynomial while retaining SIMD for the other lanes.
            let regular = Self::regular(k, k.store(k.select(far, k.splat(0.0), x)));
            k.store(k.select(far, tail, k.load(regular)))
        };
        let pending = active & !accepted;
        if pending != 0 {
            for (i, value) in out.as_mut().iter_mut().enumerate() {
                if pending >> i & 1 != 0 {
                    *value = super::accurate::evaluate(Operation::LogCdf, input.as_ref()[i]);
                }
            }
        }
        out
    }

    /// The density and the log-CDF for finite |x| <= 37.
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn regular<K: Simd>(k: K, input: K::Array) -> K::Array {
        let op = operation::<OP>();
        let xv = k.load(input);
        let mut x = input;
        let mut active = 0_u64;
        for (i, v) in x.as_mut().iter_mut().enumerate() {
            if super::special(op, *v).is_none() && (TINY..=37.0).contains(&v.abs()) {
                active |= 1 << i;
            } else {
                *v = 0.25;
            }
        }
        // A saturated batch has no polynomial work. A single active lane
        // cannot amortize vector setup or region masking; evaluate it once.
        let central = k.mask_bits(k.le(k.abs(xv), k.splat(0.5))) & active;
        let negative = k.mask_bits(k.lt(xv, k.splat(0.0))) & active;
        let split_regions = K::LANES == 2
            && matches!(op, Operation::LogCdf)
            && ((central != 0 && central != active)
                || (central == 0 && negative != 0 && negative != active));
        if active.count_ones() <= 1 || split_regions {
            let mut out = input;
            for v in out.as_mut() {
                *v = Self::scalar(*v);
            }
            return out;
        }
        let (low, accepted) = if matches!(op, Operation::Pdf) {
            density_first(k, k.load(x))
        } else {
            let y = log_candidate(k, k.load(x));
            let eps = k.mul(k.abs(y.0), k.splat(super::guard(op)));
            let low = k.add(y.0, k.sub(y.1, eps));
            let high = k.add(y.0, k.add(y.1, eps));
            (low, k.mask_bits(k.eq_u(k.to_bits(low), k.to_bits(high))))
        };
        let decided = accepted & active;
        let mut out = k.store(low);
        if decided != lanes_mask::<K>() {
            for (i, o) in out.as_mut().iter_mut().enumerate() {
                if decided >> i & 1 == 0 {
                    *o = Self::scalar(input.as_ref()[i]);
                }
            }
        }
        out
    }
}

#[cfg(test)]
mod tests;
