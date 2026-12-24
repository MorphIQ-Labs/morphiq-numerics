//! Bounded approximations assembled from Numerics' generated table kernels.
//!
//! IEEE/Coq entry proofs and source-bound certificates cover the forward
//! functions. The inverse has separate evidence in `docs/norm_inv.md`.

/// Exact `2^-33`, the lower magnitude screen of these approximation domains.
pub(super) const MIN_MAGNITUDE: f64 = f64::from_bits((1023_u64 - 33) << 52);

/// Standard-normal quantile with [`crate::normal::norm_inv`]'s special values.
///
/// Uses a shorter binary64 polynomial and a bounded logarithm. The error
/// targets are four representable steps from the rounded root in the center
/// (`|p - 0.5| <= 0.425`), eight elsewhere. See `docs/norm_inv.md` for
/// the scope of the evidence. Not a correct-rounding claim.
#[must_use]
#[inline]
pub fn norm_inv(p: f64) -> f64 {
    crate::quantile::evaluate::<true>(p)
}

/// Apply [`norm_inv`] to a slice, preserving scalar result bits.
///
/// # Panics
/// If the input and output lengths differ.
pub fn norm_inv_slice(p: &[f64], out: &mut [f64]) {
    crate::quantile::slice::<true>(p, out);
}

/// Scaled complementary error function, `exp(x²) erfc(x)`.
///
/// Relative error is at most `2^-51` on
/// `-0.5 <= x < 16`, excluding `|x| < 2^-33`. On that domain it evaluates
/// the high words of the generated table polynomial in adjacent pairs. All other inputs
/// use [`crate::normal::erfcx`], retaining its special-value semantics.
#[must_use]
// Keep the table evaluator in the scalar wrapper and unrolled short slices.
#[inline(always)]
pub fn erfcx(x: f64) -> f64 {
    if erfcx_uses_table(x) {
        crate::erfcx::bounded::table(x)
    } else {
        crate::normal::erfcx(x)
    }
}

#[inline(always)]
pub(super) fn erfcx_uses_table(x: f64) -> bool {
    if cfg!(target_arch = "aarch64") {
        // Positive encodings are ordered. Smaller words wrap above the
        // interval. Sign-set words, infinities and NaNs also miss it.
        let positive = x.to_bits().wrapping_sub(MIN_MAGNITUDE.to_bits())
            < 16.0_f64.to_bits() - MIN_MAGNITUDE.to_bits();
        positive || (-0.5..=-MIN_MAGNITUDE).contains(&x)
    } else {
        // Avoid the extra sign-dependent branch on x86.
        (-0.5..16.0).contains(&x) && x.abs() >= MIN_MAGNITUDE
    }
}

/// Standard-normal cumulative distribution, `P(Z <= x)`.
///
/// Absolute error is at most `2^-49` on `2^-33 <= |x| <= 8` and on
/// `-22.5 <= x <= -8`. Positive inputs beyond 8 retain the strong result,
/// including its exact saturation to one at the generated threshold. For
/// `x < 0` there also relative error at most `2^-48`. With
/// `y = RN(|x|/sqrt(2))`, `y <= 15/32` evaluates a generated erf polynomial;
/// larger `y` evaluates `Phi(-a) = 0.5 * exp(-a²/2) * erfcx(a/sqrt(2))` with
/// the exponent split exactly and, up to `|x| = 8`, one generated erfcx
/// rational, beyond it a fixed polynomial in `1/a²`
/// (`FastCdfFar.fast_cdf_far_entry_ok`). Other inputs use [`crate::normal::norm_cdf`],
/// retaining its special values.
#[must_use]
#[inline]
pub fn norm_cdf(x: f64) -> f64 {
    let magnitude = x.abs().to_bits();
    // Keep the established near-domain screen independent of the far tail.
    if magnitude.wrapping_sub(MIN_MAGNITUDE.to_bits())
        > super::cdf::RATIONAL_LIMIT.to_bits() - MIN_MAGNITUDE.to_bits()
    {
        // Complete the strong owner's exact endpoint before the cold boundary,
        // as the SIMD entry does. No far-tail or strong evaluation is needed.
        if x >= crate::normal_distribution::CDF_ONE {
            return 1.0;
        }
        return norm_cdf_fallback(x);
    }
    super::cdf::in_domain(x)
}

/// The lower tail `Phi(-a) = 0.5 * exp(-a²/2) * erfcx(a/sqrt(2))` for
/// `2^-33 <= a <= 8`, established by the caller: `fast_normal_exponent_ok`
/// proves the rounded exponent is in `[-32, 0]`, inside exp's kernel domain,
/// and the table kernel is entered below erfcx's public magnitude screen
/// (`FastNormal.fast_normal_lower_ok`).
#[inline]
pub(super) fn lower(a: f64) -> f64 {
    let exponential = crate::exp::bounded::in_domain((-0.5 * a) * a);
    let scaled = a * crate::normal_distribution::INV_SQRT2_HIGH;
    (0.5 * exponential) * crate::erfcx::bounded::table(scaled)
}

// Keep the far-tail composition and strong entry out of the near-domain frame.
#[cold]
#[inline(never)]
fn norm_cdf_fallback(x: f64) -> f64 {
    if (-super::cdf::FAR_LIMIT..-super::cdf::RATIONAL_LIMIT).contains(&x) {
        return super::cdf::far(x);
    }
    crate::normal::norm_cdf(x)
}

/// Largest negative magnitude the bounded log-CDF accelerates: its scaled
/// argument `RN(a / sqrt(2))` stays below the erfcx table's upper limit 16.
pub(super) const NEG_LIMIT: f64 = 22.5;

/// Natural logarithm of the standard-normal CDF, `ln(Phi(x))`.
///
/// On `-22.5 <= x <= -2^-33` it evaluates
/// `-a²/2 + ln(erfcx(a/sqrt(2))) - ln(2)` for `a = -x`, with the table
/// polynomial and the bounded logarithm. On `2^-33 <= x <= 8` it forms the
/// lower tail `q = Phi(-x)` as [`norm_cdf`] does and returns `ln(1 - q)`
/// through the logarithm of the rounded complement, corrected by the ratio
/// of the exact to the rounded difference. The absolute error in natural-log
/// units is bounded as stated in `docs/fast.md`. Every other input,
/// including tiny magnitudes, the far negative tail, saturation, overflow,
/// infinities and NaNs, uses [`crate::normal::log_norm_cdf`].
#[must_use]
#[inline]
pub fn log_norm_cdf(x: f64) -> f64 {
    let a = x.abs();
    if x < 0.0 {
        if !(MIN_MAGNITUDE..=NEG_LIMIT).contains(&a) {
            return log_norm_cdf_fallback(x);
        }
        // t = RN(-a²/2) in [-253.125, 0]; z = RN(a/sqrt 2) < 16 (table domain).
        let t = (-0.5 * a) * a;
        let scaled = a * crate::normal_distribution::INV_SQRT2_HIGH;
        let g = crate::ln::bounded::regular(crate::erfcx::bounded::table(scaled));
        (t + g) - crate::normal_distribution::LN2_HIGH
    } else {
        // A NaN magnitude fails the screen and keeps its strong-owner result.
        if !(MIN_MAGNITUDE..=8.0).contains(&a) {
            return log_norm_cdf_fallback(x);
        }
        let q = lower(a);
        // q >= Phi(-8)(1 - 2^-47) > 2^-51, so w < 1 and 1 - w = q + delta is
        // exact (Sterbenz) with |delta| <= 2^-54: ln(1 - q) = ln(w) * q/(q + delta)
        // up to the correction's second-order term.
        let w = 1.0 - q;
        crate::ln::bounded::regular(w) * (q / (1.0 - w))
    }
}

#[cold]
#[inline(never)]
fn log_norm_cdf_fallback(x: f64) -> f64 {
    crate::normal::log_norm_cdf(x)
}

/// Apply [`erfcx`] to a slice, preserving its scalar result bits.
///
/// # Panics
/// If the input and output lengths differ.
#[inline]
pub fn erfcx_slice(x: &[f64], out: &mut [f64]) {
    assert_eq!(
        x.len(),
        out.len(),
        "erfcx_slice: slices of different lengths"
    );
    if x.len() <= 8 {
        if !x.is_empty() {
            out[0] = erfcx(x[0]);
        }
        if x.len() >= 2 {
            out[1] = erfcx(x[1]);
        }
        if x.len() >= 3 {
            out[2] = erfcx(x[2]);
        }
        if x.len() >= 4 {
            out[3] = erfcx(x[3]);
        }
        if x.len() >= 5 {
            out[4] = erfcx(x[4]);
        }
        if x.len() >= 6 {
            out[5] = erfcx(x[5]);
        }
        if x.len() >= 7 {
            out[6] = erfcx(x[6]);
        }
        if x.len() == 8 {
            out[7] = erfcx(x[7]);
        }
        return;
    }
    erfcx_slice_loop(x, out);
}

// Keep the long loop's saved registers out of the short-slice caller.
#[inline(never)]
fn erfcx_slice_loop(x: &[f64], out: &mut [f64]) {
    for (o, &x) in out.iter_mut().zip(x) {
        *o = erfcx(x);
    }
}

/// Apply [`norm_cdf`] to a slice, preserving its scalar result bits.
///
/// # Panics
/// If the input and output lengths differ.
#[inline]
pub fn norm_cdf_slice(x: &[f64], out: &mut [f64]) {
    assert_eq!(
        x.len(),
        out.len(),
        "norm_cdf_slice: slices of different lengths"
    );
    // A single native-width packet does not need the general loop/remainder
    // frame. Keep native-width packet lengths across backend dispatch while
    // retaining each target's selected backend.
    match x.len() {
        0 => {}
        1 => norm_cdf_packet::<1>(x.try_into().unwrap(), out.try_into().unwrap()),
        2 => norm_cdf_packet::<2>(x.try_into().unwrap(), out.try_into().unwrap()),
        #[cfg(all(target_arch = "x86_64", any(feature = "std", target_feature = "avx2")))]
        4 => norm_cdf_packet::<4>(x.try_into().unwrap(), out.try_into().unwrap()),
        #[cfg(all(
            target_arch = "x86_64",
            any(feature = "std", target_feature = "avx512f")
        ))]
        8 => norm_cdf_packet::<8>(x.try_into().unwrap(), out.try_into().unwrap()),
        _ => norm_cdf_slice_loop(x, out),
    }
}

#[inline(never)]
fn norm_cdf_packet<const N: usize>(x: &[f64; N], out: &mut [f64; N]) {
    #[cfg(all(feature = "simd", target_arch = "x86_64"))]
    {
        use morphiq_numerics_arch::Simd;
        if N == 8
            && let Some(k) = morphiq_numerics_arch::Avx512::try_new()
        {
            return k.vectorize(CdfPacket { x, out });
        }
        if N == 4
            && let Some(k) = morphiq_numerics_arch::Avx2::try_new()
        {
            return k.vectorize(CdfPacket { x, out });
        }
    }
    #[cfg(feature = "simd")]
    crate::lanes::map::<super::lanes::Cdf>(x, out);
    #[cfg(not(feature = "simd"))]
    for (o, &x) in out.iter_mut().zip(x) {
        *o = norm_cdf(x);
    }
}

// Keep the packet length in the operation's type across the runtime ISA boundary.
#[cfg(all(feature = "simd", target_arch = "x86_64"))]
struct CdfPacket<'a, const N: usize> {
    x: &'a [f64; N],
    out: &'a mut [f64; N],
}

#[cfg(all(feature = "simd", target_arch = "x86_64"))]
impl<const N: usize> morphiq_numerics_arch::WithSimd for CdfPacket<'_, N> {
    type Output = ();
    #[inline(always)]
    fn with<K: morphiq_numerics_arch::Simd>(self, k: K) {
        use crate::lanes::Kernel;
        // The caller selects exactly one complete packet on this backend.
        assert_eq!(N, K::LANES);
        let mut input = K::Array::default();
        input.as_mut().copy_from_slice(self.x);
        self.out
            .copy_from_slice(super::lanes::Cdf::lanes(k, input).as_ref());
    }
}

#[inline(never)]
fn norm_cdf_slice_loop(x: &[f64], out: &mut [f64]) {
    #[cfg(feature = "simd")]
    crate::lanes::map::<super::lanes::Cdf>(x, out);
    #[cfg(not(feature = "simd"))]
    for (o, &x) in out.iter_mut().zip(x) {
        *o = norm_cdf(x);
    }
}

/// Apply [`log_norm_cdf`] to a slice, preserving its scalar result bits.
///
/// # Panics
/// If the input and output lengths differ.
pub fn log_norm_cdf_slice(x: &[f64], out: &mut [f64]) {
    assert_eq!(
        x.len(),
        out.len(),
        "log_norm_cdf_slice: slices of different lengths"
    );
    #[cfg(feature = "simd")]
    crate::lanes::map::<super::lanes::LogCdf>(x, out);
    #[cfg(not(feature = "simd"))]
    for (o, &x) in out.iter_mut().zip(x) {
        *o = log_norm_cdf(x);
    }
}
