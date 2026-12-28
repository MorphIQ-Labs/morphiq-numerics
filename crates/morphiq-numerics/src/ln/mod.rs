//! Natural logarithms: `ln` is correctly rounded; `ln_1p` is correctly rounded
//! wherever its rounding tests decide, and within a proved bound otherwise.
//!
//! The derivation, every bound and the certificates are in
//! [`docs/ln.md`](https://github.com/MorphIQ-Labs/morphiq-numerics/blob/main/docs/ln.md);
//! section numbers below refer to it.

pub(crate) mod bounded;
#[cfg(feature = "simd")]
pub(crate) mod lanes;
pub(crate) mod stage;
mod stage_tables;
pub(crate) mod stages;
mod tables;

use crate::double_word::kernel::DoubleWord;
use crate::eft::{two_prod_kernel as two_prod, two_sum_kernel as two_sum};
use crate::q128::Q128;
use crate::ulp::ulp;
use tables::{LN2_HI, LN2_LO, LN2_Q128, NEG_LN_R_BITS, NEG_LN_R_Q128, POLY, R_BITS, RECIPROCALS};

/// The rounding test's `EPS = ε₁·(1 + 2^−50)`, `ε₁ = 2^−63` (§5).
pub(crate) const EPS: f64 = f64::from_bits(0x3c00_0000_0000_0004);
/// The binary64 fraction field.
const FRACTION: u64 = (1 << 52) - 1;
/// `2^54`, which scales a subnormal argument to a normal one (§3).
const TWO_54: f64 = f64::from_bits(0x4350_0000_0000_0000);
/// `2^−54`, below which `ln_1p(x)` is `x` (§7).
const TWO_M54: f64 = f64::from_bits(0x3c90_0000_0000_0000);
/// `2^−7`, below which `ln_1p` takes `z = x` (§7).
const TWO_M7: f64 = f64::from_bits(0x3f80_0000_0000_0000);
/// `2^53`, from which `ln_1p` splits `1 + x` as `(x, 1)` (§7).
const TWO_53: f64 = f64::from_bits(0x4340_0000_0000_0000);
/// The accurate path's series degree, `DEGREE` of `generators/ln_constants.py`.
const DEGREE: usize = RECIPROCALS.len();

/// `ln x`, correctly rounded: the binary64 number nearest to the natural
/// logarithm of `x`, ties to even, for every binary64 `x`.
///
/// `ln(±0) = −∞`, `ln(+∞) = +∞` and `ln(1) = +0`; a NaN, a negative `x` and
/// `−∞` give NaN.
///
/// Correct rounding is proved assuming the published worst-case distance for `ln`,
/// which is cited, not proved (`docs/ln.md`, Assurance).
#[must_use]
// Keep single-lane retries from duplicating the scalar stage in SIMD loops.
#[inline(never)]
pub fn ln(x: f64) -> f64 {
    let bits = x.to_bits();
    // Positive finite normals form one interval of unsigned encodings.
    // Isolate subnormal scaling so the normal stage needs no shared buffer.
    if !(f64::MIN_POSITIVE.to_bits()..f64::INFINITY.to_bits()).contains(&bits) {
        return ln_unusual(x);
    }
    let first = if stage::unit_cell(bits) {
        if x == 1.0 {
            return 0.0;
        }
        stage::unit_parts(x).3
    } else {
        stage::normalized_parts(&Reduced::normal_bits(bits, 0)).3
    };
    first.unwrap_or_else(|| ln_after_stage(x))
}

// Materialize the full reduction and fallback reciprocal only on rejection.
#[cold]
#[inline(never)]
fn ln_after_stage(x: f64) -> f64 {
    Reduced::of(x).finish()
}

#[cold]
#[inline(never)]
fn ln_unusual(x: f64) -> f64 {
    if x.is_nan() {
        return x;
    }
    if x < 0.0 {
        return f64::NAN;
    }
    if x == 0.0 {
        return f64::NEG_INFINITY;
    }
    if x == f64::INFINITY {
        return x;
    }
    // Only positive subnormals remain. Keep their scaled reduction for
    // both the first decision and any further refinement.
    let reduced = Reduced::subnormal(x);
    stage::normalized_parts(&reduced)
        .3
        .unwrap_or_else(|| reduced.finish())
}

/// `ln(1 + x)`, without rounding `1 + x`: correctly rounded whenever a
/// rounding test decides it, and otherwise within `(1/2 + 2^−70)` ulp (§7).
///
/// `ln_1p(−1) = −∞`, `ln_1p(+∞) = +∞` and `ln_1p(±0) = ±0`; a NaN, `x < −1`
/// and `−∞` give NaN.
#[must_use]
pub fn ln_1p(x: f64) -> f64 {
    if stages::stage_h_screen(x)
        && let Some(y) = stages::stage_h(x)
    {
        return y;
    }
    ln_1p_after_h(x)
}

/// `ln_1p` past stage H: stage B, then [`ln_1p_reference`] (§7).
#[inline(never)]
pub(crate) fn ln_1p_after_h(x: f64) -> f64 {
    if stages::stage_b_screen(x)
        && let Some(y) = stages::stage_b(x)
    {
        return y;
    }
    ln_1p_reference(x)
}

/// `ln_1p`'s fallback (§7): the double-word fast path and its rounding test,
/// then the `Q128` accurate path, for every argument stages H and B don't
/// decide, specials included.
#[cold]
#[inline(never)]
pub(crate) fn ln_1p_reference(x: f64) -> f64 {
    if x.is_nan() {
        return x;
    }
    if x < -1.0 {
        return f64::NAN;
    }
    if x == -1.0 {
        return f64::NEG_INFINITY;
    }
    if x == f64::INFINITY {
        return x;
    }
    let magnitude = x.abs();
    if magnitude < TWO_M54 {
        return x;
    }
    if magnitude < TWO_M7 {
        // z = x exactly: case A, with no E or table term.
        if let Some(y) = decide(ln_1p_double_word(DoubleWord::from_f64(x))) {
            return y;
        }
        return ln_1p_accurate(x);
    }
    let (h, l) = split(x);
    let reduced = Reduced::of(h);
    if let Some(y) = decide(reduced.fast_value().add_f64(l / h)) {
        return y;
    }
    ln_1p_accurate(x)
}

/// `ln_1p`'s accurate path (§7) for `x > -1` with `|x| >= 2^−54`: the `Q128`
/// value, shared by the scalar function and the lane kernel so that both run
/// the same code once their rounding tests fail.
pub(crate) fn ln_1p_accurate(x: f64) -> f64 {
    if x.abs() < TWO_M7 {
        return small_accurate(x).to_f64();
    }
    let (h, l) = split(x);
    let reduced = Reduced::of(h);
    reduced.accurate_value(reduced.z_prime(l)).to_f64()
}

/// `ln_1p`'s accurate value for `|x| < 2^−7`: `z = x` exactly, then `z·G_1`
/// (§6, §7).
pub(crate) fn small_accurate(x: f64) -> Q128 {
    let z = Q128::from_f64(x);
    z.mul(series(z))
}

/// `1 + x = h + l` exactly, `|l| ≤ 2^−53·(1 + 2u)·|h|`, for `x ≥ −1` (§7).
pub(crate) fn split(x: f64) -> (f64, f64) {
    if x < TWO_53 {
        two_sum(1.0, x)
    } else {
        (x, 1.0)
    }
}

/// The reduction of §3: `x = 2^E·y`, `y ∈ [0.70703125, 1.4140625)`, and
/// `R[i] ≈ 1/y`, so `ln x = E·ln 2 − ln R[i] + ln(1 + z)` with
/// `z = y·R[i] − 1`.
pub(crate) struct Reduced {
    pub(crate) e: i32,
    i: usize,
    y_bits: u64,
    stage_index: usize,
    r: f64,
}

impl Reduced {
    #[inline(always)]
    fn y(&self) -> f64 {
        f64::from_bits(self.y_bits)
    }
    /// Past the reciprocal stage: the double-word decision, then Q128.
    fn finish(&self) -> f64 {
        if let Some(y) = decide(self.fast_value()) {
            return y;
        }
        self.accurate_value(self.z_exact()).to_f64()
    }

    /// `(i, y, R[i])`, for the internal cross-check.
    #[cfg(test)]
    pub(crate) fn parts(&self) -> (usize, f64, f64) {
        (self.i, self.y(), self.r)
    }

    /// §3, steps 1–3, for finite `x > 0`.
    pub(crate) fn of(x: f64) -> Self {
        let input_bits = x.to_bits();
        if input_bits < f64::MIN_POSITIVE.to_bits() {
            return Self::subnormal(x);
        }
        Self::normal_bits(input_bits, 0)
    }

    // Keep scaling off the normal input's dependency chain. An expression
    // selecting scaled/unscaled bits lets LLVM speculate the multiplication.
    #[cold]
    #[inline(never)]
    fn subnormal(x: f64) -> Self {
        Self::normal_bits((x * TWO_54).to_bits(), 54)
    }

    #[inline(always)]
    fn normal_bits(bits: u64, scaled: i32) -> Self {
        let u = bits.wrapping_sub(stage_tables::OFF);
        // The signed high part of bits-OFF is the normalization exponent;
        // removing it leaves the same interval representative. See
        // LnNormalized.fused_normalization and fused_signed_exponent.
        #[allow(clippy::cast_possible_wrap, clippy::cast_possible_truncation)]
        // The signed exponent is in [-1022,1024] before subnormal correction.
        let e = ((u as i64) >> 52) as i32 - scaled;
        let y_bits = bits.wrapping_sub(u & !FRACTION);
        #[allow(clippy::cast_possible_truncation)] // nine-bit reciprocal-stage cell
        let stage_index = ((u >> 43) & 511) as usize;
        #[allow(clippy::cast_possible_truncation)] // seven fraction bits
        let i = ((bits & FRACTION) >> 45) as usize;
        Self {
            e,
            i,
            y_bits,
            stage_index,
            r: f64::from_bits(R_BITS[i]),
        }
    }

    /// §4: `Y ≈ ln x` as a double-word, within `2^−64` (certified:
    /// `formal/ln/fast_a.g`, `fast_b.g`, `fast_c.g`).
    pub(crate) fn fast_value(&self) -> DoubleWord {
        let e = f64::from(self.e);
        DoubleWord::sum(e * LN2_HI, e * LN2_LO).add(self.ln_y_fast())
    }

    /// §4, steps 1–5: `S = (−ln R[i]) + ln(1 + z) ≈ ln y` as a double-word,
    /// within `2^−64` of `ln y` (`formal/ln/fast_a.g` and `fast_b.g` with
    /// `E = 0`). Shared with `log2`.
    pub(crate) fn ln_y_fast(&self) -> DoubleWord {
        let ln_1p_z = ln_1p_double_word(self.z());
        let (n_hi, n_lo) = NEG_LN_R_BITS[self.i];
        DoubleWord::sum(f64::from_bits(n_hi), f64::from_bits(n_lo)).add(ln_1p_z)
    }

    /// §6 for `ln y`: `(−ln R[i]) + z·G_1` in `Q128`, the table term skipped
    /// where `R[i] = 1`, within `2^−123` of `ln y` (`formal/ln/accurate_sum_a.g`
    /// and `_b.g`). Shared with `log2`.
    pub(crate) fn ln_y_accurate(&self, z: Q128) -> Q128 {
        let ln_1p_z = z.mul(series(z));
        if self.r == 1.0 {
            return ln_1p_z;
        }
        let (negative, m, e) = NEG_LN_R_Q128[self.i];
        Q128::new(negative, m, e).add(ln_1p_z)
    }

    /// `z = y·R[i] − 1` exactly, as a double-word (§3): the product by
    /// `two_prod`, `p − 1` by Sterbenz's lemma.
    pub(crate) fn z(&self) -> DoubleWord {
        let (p, q) = two_prod(self.y(), self.r);
        DoubleWord::sum(p - 1.0, q)
    }

    /// `z = y·R[i] − 1` exactly, from the significands in integer arithmetic
    /// (§6, step 1).
    pub(crate) fn z_exact(&self) -> Q128 {
        let (m_y, e_y) = significand(self.y());
        let (m_r, e_r) = significand(self.r);
        let product = u128::from(m_y) * u128::from(m_r);
        let scale = e_y + e_r;
        // 1 on the product's grid: scale is between −106 and −104.
        #[allow(clippy::cast_sign_loss)]
        let one = 1u128 << (-scale) as u32;
        if product >= one {
            Q128::new(false, product - one, scale)
        } else {
            Q128::new(true, one - product, scale)
        }
    }

    /// `ln_1p`'s `z' = (y·R[i] − 1) + R[i]·l·2^−E` (§7): the second term an
    /// exact `Q128` product, the sum one `Q128` addition.
    pub(crate) fn z_prime(&self, l: f64) -> Q128 {
        let low = Q128::from_f64(self.r)
            .mul(Q128::from_f64(l))
            .mul_pow2(-self.e);
        self.z_exact().add(low)
    }

    /// §6: `(E·ln 2 + (−ln R[i])) + z·G_1` in `Q128`, a zero term skipped,
    /// within `2^−123` of `ln x` (certified: `formal/ln/accurate_sum_*.g`).
    pub(crate) fn accurate_value(&self, z: Q128) -> Q128 {
        let ln_1p_z = z.mul(series(z));
        let e_ln2 = (self.e != 0)
            .then(|| Q128::from_f64(f64::from(self.e)).mul(Q128::new(false, LN2_Q128, -128)));
        let neg_ln_r = (self.r != 1.0).then(|| {
            let (negative, m, e) = NEG_LN_R_Q128[self.i];
            Q128::new(negative, m, e)
        });
        match (e_ln2, neg_ln_r) {
            (Some(a), Some(b)) => a.add(b).add(ln_1p_z),
            (Some(t), None) | (None, Some(t)) => t.add(ln_1p_z),
            (None, None) => ln_1p_z,
        }
    }
}

/// `(m, e)` with `v = m·2^e`, for a positive normal `v`.
fn significand(v: f64) -> (u64, i32) {
    let bits = v.to_bits();
    #[allow(clippy::cast_possible_truncation)] // the 11-bit exponent field
    let biased = (bits >> 52) as i32;
    ((bits & FRACTION) | (1 << 52), biased - 1075)
}

/// §4, steps 1–4: `P ≈ ln(1 + z)` for the double-word `z = z_hi + z_lo`,
/// `|z| ≤ 0.0078126`, within `3·2^−66` (certified: `formal/ln/tail.g`,
/// `formal/ln/p.g`).
fn ln_1p_double_word(z: DoubleWord) -> DoubleWord {
    let (z_hi, z_lo) = (z.hi(), z.lo());
    let [c3, c4, c5, c6, c7, c8, c9] = POLY;
    let w8 = c8 + z_hi * c9;
    let w7 = c7 + z_hi * w8;
    let w6 = c6 + z_hi * w7;
    let w5 = c5 + z_hi * w6;
    let w4 = c4 + z_hi * w5;
    let w = c3 + z_hi * w4;
    // z_hi² = s_hi + s_lo exactly; s_hi = RN(z_hi²).
    let (s_hi, s_lo) = two_prod(z_hi, z_hi);
    let t = (z_hi * s_hi) * w;
    // −z_hi²/2: halving is exact, and the pair stays a double-word.
    let b = DoubleWord::sum(-0.5 * s_hi, -0.5 * s_lo);
    let v = t - z_hi * z_lo;
    z.add(b).add_f64(v)
}

/// `G_1 = 1 − z·(1/2 − z·(1/3 − …))` to degree `DEGREE` in `Q128`, so that
/// `ln(1 + z) ≈ z·G_1` (§6, step 2; the levels certified in
/// `formal/ln/accurate_level_*.g`).
fn series(z: Q128) -> Q128 {
    let mut g = reciprocal(DEGREE);
    for k in (1..DEGREE).rev() {
        g = reciprocal(k).add(z.mul(g).neg());
    }
    g
}

/// `1/k` as a `Q128` constant (generated), `1 ≤ k ≤ DEGREE`.
fn reciprocal(k: usize) -> Q128 {
    let (m, e) = RECIPROCALS[k - 1];
    Q128::new(false, m, e)
}

/// §5: `y_hi` when the rounding test proves it is `RN` of the value `Y`
/// approximates within `ε₁ = 2^−63`.
pub(crate) fn decide(y: DoubleWord) -> Option<f64> {
    decide_with(y, EPS)
}

/// §5's rounding test with `eps = ε₁·(1 + 2^−50)` for any certified `ε₁`:
/// `y_hi` when it is provably `RN` of the value `Y` approximates within `ε₁`.
/// Shared with `expm1`.
pub(crate) fn decide_with(y: DoubleWord, eps: f64) -> Option<f64> {
    let (y_hi, y_lo) = (y.hi(), y.lo());
    let magnitude = y_hi.abs();
    // The smaller of the gaps on either side of y_hi: toward zero at a power
    // of two.
    let g = if magnitude.to_bits() & FRACTION == 0 {
        ulp(magnitude) * 0.5
    } else {
        ulp(magnitude)
    };
    (y_lo.abs() + eps * magnitude < g * 0.5).then_some(y_hi)
}

#[cfg(test)]
pub(crate) fn crosscheck_ln1p_fast(x: f64) -> (DoubleWord, Option<f64>) {
    let y = if x.abs() < TWO_M7 {
        ln_1p_double_word(DoubleWord::from_f64(x))
    } else {
        let (h, l) = split(x);
        Reduced::of(h).fast_value().add_f64(l / h)
    };
    (y, decide(y))
}

/// Whether neither stage H nor stage B decides `x` and the fallback runs on
/// it: the lane cross-check's undecided arguments.
#[cfg(test)]
pub(crate) fn crosscheck_ln1p_open(x: f64) -> bool {
    !(stages::stage_h_screen(x) && stages::stage_h(x).is_some())
        && !(stages::stage_b_screen(x) && stages::stage_b(x).is_some())
        && x > -1.0
        && x < f64::INFINITY
        && x.abs() >= TWO_M54
}

#[cfg(test)]
mod tests;

/// Whether the reciprocal stage decides `x`, a positive finite number other
/// than 1: the lanes' stage, for the lane cross-check's choice of arguments.
#[cfg(test)]
pub(crate) fn crosscheck_stage_decided(x: f64) -> bool {
    stage::normalized_parts(&Reduced::of(x)).3.is_some()
}
