//! x86-64: two SSE2 lanes (with FMA's fused multiply-add only in builds that
//! target FMA), four AVX2 lanes with FMA, and eight AVX-512F lanes.
//!
//! This module is compiled only when the target enables SSE2, which every
//! hosted x86-64 target does, so the SSE2 backend needs no detection and its
//! intrinsics (those without a pointer) are safe to call. AVX2, FMA and
//! AVX-512F are detected (`Avx2::try_new`, `Avx512::try_new`). Their
//! instructions live in `#[target_feature]` helper functions below, which are
//! `unsafe` to call from code compiled without those features; each backend
//! method calls exactly one helper, in an `unsafe` block whose proof is the
//! token it receives.

use core::arch::x86_64::{__m128d, __m128i, __m256d, __m256i, __m512d, __m512i, __mmask8};

use crate::{Simd, WithSimd, sealed::Sealed};
use helpers::{avx2, avx512, sse2};

// ---------------------------------------------------------------------------
// SSE2: two lanes; a fused multiply-add only where the build targets FMA.

/// Two SSE2 lanes. Every hosted x86-64 target enables SSE2, so the token is
/// always available where the type exists. SSE2 has no fused multiply-add;
/// a build that targets FMA (`x86-64-v3` or later) has the 128-bit VFMADD on
/// every CPU it runs on, and the backend uses it.
#[derive(Clone, Copy, Debug)]
pub struct Sse2(());

impl Sse2 {
    /// The SSE2 backend: the target enables SSE2, so it is always present.
    #[must_use]
    pub const fn new() -> Self {
        Self(())
    }

    /// The SSE2 backend; always `Some`, for symmetry with the other backends.
    #[must_use]
    pub const fn try_new() -> Option<Self> {
        Some(Self::new())
    }
}

/// Two lane booleans, each lane all ones (true) or all zeros (false). Only
/// the backend's comparisons and mask operations construct one.
#[derive(Clone, Copy, Debug)]
pub struct Sse2Mask(__m128d);

impl Default for Sse2 {
    fn default() -> Self {
        Self::new()
    }
}

impl Sealed for Sse2 {}

impl Simd for Sse2 {
    const LANES: usize = 2;
    const NAME: &'static str = "sse2";
    const FMA: bool = cfg!(target_feature = "fma");
    type F = __m128d;
    type U = __m128i;
    type M = Sse2Mask;
    type Array = [f64; 2];
    type Words = [u64; 2];

    #[inline(always)]
    fn vectorize<W: WithSimd>(self, op: W) -> W::Output {
        // SSE2 is enabled for the whole target: no feature-enabled wrapper is
        // needed.
        op.with(self)
    }

    #[inline(always)]
    fn mul_add(self, a: __m128d, b: __m128d, c: __m128d) -> Option<__m128d> {
        #[cfg(target_feature = "fma")]
        {
            // SAFETY: the helper requires SSE2 and FMA; the target enables
            // both for the whole build, so every CPU running it has them.
            Some(unsafe { sse2::mul_add(a, b, c) })
        }
        #[cfg(not(target_feature = "fma"))]
        {
            // SSE2 alone has no fused multiply-add.
            let _ = (a, b, c);
            None
        }
    }

    forward! { sse2;
        fn splat(x: f64) -> __m128d;
        fn splat_bits(x: u64) -> __m128i;
        fn load(a: [f64; 2]) -> __m128d;
        fn load_bits(a: [u64; 2]) -> __m128i;
        fn store(v: __m128d) -> [f64; 2];
        fn add(a: __m128d, b: __m128d) -> __m128d;
        fn pairwise_add(a: __m128d, b: __m128d) -> __m128d;
        fn even_lanes(a: __m128d, b: __m128d) -> __m128d;
        fn horizontal_adjacent(value: __m128d) -> f64;
        fn sub(a: __m128d, b: __m128d) -> __m128d;
        fn mul(a: __m128d, b: __m128d) -> __m128d;
        fn div(a: __m128d, b: __m128d) -> __m128d;
        fn abs(a: __m128d) -> __m128d;
        fn neg(a: __m128d) -> __m128d;
        fn lt(a: __m128d, b: __m128d) -> Sse2Mask;
        fn le(a: __m128d, b: __m128d) -> Sse2Mask;
        fn and_m(a: Sse2Mask, b: Sse2Mask) -> Sse2Mask;
        fn or_m(a: Sse2Mask, b: Sse2Mask) -> Sse2Mask;
        fn not_m(a: Sse2Mask) -> Sse2Mask;
        fn mask_bits(m: Sse2Mask) -> u64;
        fn select(m: Sse2Mask, a: __m128d, b: __m128d) -> __m128d;
        fn keep(m: Sse2Mask, a: __m128d) -> __m128d;
        fn min_ordered(a: __m128d, b: __m128d) -> __m128d;
        fn to_bits(a: __m128d) -> __m128i;
        fn to_float(a: __m128i) -> __m128d;
        fn and_u(a: __m128i, b: __m128i) -> __m128i;
        fn or_u(a: __m128i, b: __m128i) -> __m128i;
        fn sub_u(a: __m128i, b: __m128i) -> __m128i;
        fn add_u(a: __m128i, b: __m128i) -> __m128i;
        fn shl_u(a: __m128i, n: u32) -> __m128i;
        fn shr_u(a: __m128i, n: u32) -> __m128i;
        fn eq_u(a: __m128i, b: __m128i) -> Sse2Mask;
    }
}

// ---------------------------------------------------------------------------
// AVX2 with FMA: four lanes.

/// Four AVX2 lanes, with FMA's fused multiply-add. Obtained only from
/// [`Avx2::try_new`], which checks that the CPU has both AVX2 and FMA.
#[derive(Clone, Copy, Debug)]
pub struct Avx2(());

impl Avx2 {
    /// The AVX2 backend, if this CPU has AVX2 and FMA: detected at run time
    /// with the `std` feature, else enabled at compile time.
    #[must_use]
    pub fn try_new() -> Option<Self> {
        #[cfg(feature = "std")]
        let present = std::arch::is_x86_feature_detected!("avx2")
            && std::arch::is_x86_feature_detected!("fma");
        #[cfg(not(feature = "std"))]
        let present = cfg!(all(target_feature = "avx2", target_feature = "fma"));
        present.then_some(Self(()))
    }
}

/// Four lane booleans, each lane all ones (true) or all zeros (false). Only
/// the backend's comparisons and mask operations construct one.
#[derive(Clone, Copy, Debug)]
pub struct Avx2Mask(__m256d);

impl Sealed for Avx2 {}

#[target_feature(enable = "avx2,fma")]
#[inline]
fn avx2_run<W: WithSimd>(simd: Avx2, op: W) -> W::Output {
    op.with(simd)
}

impl Simd for Avx2 {
    const LANES: usize = 4;
    const NAME: &'static str = "avx2";
    const FMA: bool = true;
    type F = __m256d;
    type U = __m256i;
    type M = Avx2Mask;
    type Array = [f64; 4];
    type Words = [u64; 4];

    #[inline(always)]
    fn vectorize<W: WithSimd>(self, op: W) -> W::Output {
        // SAFETY: avx2_run only requires AVX2 and FMA, which `self` proves.
        unsafe { avx2_run(self, op) }
    }

    #[inline(always)]
    fn mul_add(self, a: __m256d, b: __m256d, c: __m256d) -> Option<__m256d> {
        // SAFETY: the helper's only precondition is that the CPU has the
        // features it is compiled with, and `self` is a token that exists
        // only when it does.
        Some(unsafe { avx2::mul_add(a, b, c) })
    }

    #[inline(always)]
    fn load_halves(self, low: &[f64], high: &[f64]) -> __m256d {
        if let (Ok(low), Ok(high)) = (<&[f64; 2]>::try_from(low), <&[f64; 2]>::try_from(high)) {
            // SAFETY: this token establishes AVX2; the helper reads exactly the
            // two borrowed pairs.
            return unsafe { avx2::load_halves(low, high) };
        }
        let mut a = [0.0; 4];
        assert!(
            low.len() <= 2 && high.len() <= 2,
            "half load exceeds half width"
        );
        a[..low.len()].copy_from_slice(low);
        a[2..2 + high.len()].copy_from_slice(high);
        self.load(a)
    }
    #[inline(always)]
    fn pairwise_add_halves(self, a: __m256d, b: __m256d) -> __m256d {
        // SAFETY: the helper's only precondition is the CPU features this
        // token proves.
        unsafe { avx2::pairwise_add_halves(a, b) }
    }
    #[inline(always)]
    fn load_partial(self, values: &[f64]) -> __m256d {
        // A full slice is a plain vector load; keeping that case here keeps
        // the masked helper small enough to inline into every kernel.
        if let Ok(full) = <&[f64; 4]>::try_from(values) {
            return self.load(*full);
        }
        // SAFETY: this token establishes AVX2; the helper checks the length
        // and enables memory accesses only for the supplied slice elements.
        unsafe { avx2::load_partial(values) }
    }
    #[inline(always)]
    fn load_strided(self, values: &[f64], stride: usize) -> __m256d {
        let fits = stride
            .checked_mul(3)
            .is_some_and(|last| last < values.len());
        assert!(fits, "strided load exceeds the slice");
        let p = values.as_ptr();
        // SAFETY: each index i*stride, i <= 3, is at most 3*stride, which was
        // just checked to be in bounds without overflow, so the pointer stays
        // inside the slice. Volatile keeps four scalar loads: the vectorizer
        // would otherwise form a gather, which is microcoded and several
        // times slower on current Intel cores.
        let at = |i: usize| unsafe { p.wrapping_add(i * stride).read_volatile() };
        // SAFETY: this token establishes AVX2.
        unsafe { avx2::from_lanes([at(0), at(1), at(2), at(3)]) }
    }
    #[inline(always)]
    fn store_partial(self, value: __m256d, out: &mut [f64]) {
        if let Ok(full) = <&mut [f64; 4]>::try_from(&mut *out) {
            *full = self.store(value);
            return;
        }
        // SAFETY: this token establishes AVX2; the helper checks the length
        // and stores only to the supplied slice elements.
        unsafe { avx2::store_partial(value, out) }
    }

    forward! { avx2;
        fn splat(x: f64) -> __m256d;
        fn splat_bits(x: u64) -> __m256i;
        fn load(a: [f64; 4]) -> __m256d;
        fn load_bits(a: [u64; 4]) -> __m256i;
        fn store(v: __m256d) -> [f64; 4];
        fn add(a: __m256d, b: __m256d) -> __m256d;
        fn pairwise_add(a: __m256d, b: __m256d) -> __m256d;
        fn even_lanes(a: __m256d, b: __m256d) -> __m256d;
        fn horizontal_adjacent(value: __m256d) -> f64;
        fn sub(a: __m256d, b: __m256d) -> __m256d;
        fn mul(a: __m256d, b: __m256d) -> __m256d;
        fn div(a: __m256d, b: __m256d) -> __m256d;
        fn abs(a: __m256d) -> __m256d;
        fn neg(a: __m256d) -> __m256d;
        fn lt(a: __m256d, b: __m256d) -> Avx2Mask;
        fn le(a: __m256d, b: __m256d) -> Avx2Mask;
        fn and_m(a: Avx2Mask, b: Avx2Mask) -> Avx2Mask;
        fn or_m(a: Avx2Mask, b: Avx2Mask) -> Avx2Mask;
        fn not_m(a: Avx2Mask) -> Avx2Mask;
        fn mask_bits(m: Avx2Mask) -> u64;
        fn select(m: Avx2Mask, a: __m256d, b: __m256d) -> __m256d;
        fn keep(m: Avx2Mask, a: __m256d) -> __m256d;
        fn min_ordered(a: __m256d, b: __m256d) -> __m256d;
        fn to_bits(a: __m256d) -> __m256i;
        fn to_float(a: __m256i) -> __m256d;
        fn and_u(a: __m256i, b: __m256i) -> __m256i;
        fn or_u(a: __m256i, b: __m256i) -> __m256i;
        fn sub_u(a: __m256i, b: __m256i) -> __m256i;
        fn add_u(a: __m256i, b: __m256i) -> __m256i;
        fn shl_u(a: __m256i, n: u32) -> __m256i;
        fn shr_u(a: __m256i, n: u32) -> __m256i;
        fn eq_u(a: __m256i, b: __m256i) -> Avx2Mask;
    }
}

// ---------------------------------------------------------------------------
// AVX-512F: eight lanes.

/// Eight AVX-512F lanes, with its fused multiply-add. Obtained only from
/// [`Avx512::try_new`], which checks that the CPU (and, with `std`, the
/// operating system) supports AVX-512F.
#[derive(Clone, Copy, Debug)]
pub struct Avx512(());

impl Avx512 {
    /// The AVX-512F backend, if this CPU has AVX-512F: detected at run time
    /// with the `std` feature, else enabled at compile time.
    #[must_use]
    pub fn try_new() -> Option<Self> {
        #[cfg(feature = "std")]
        let present = std::arch::is_x86_feature_detected!("avx512f");
        #[cfg(not(feature = "std"))]
        let present = cfg!(target_feature = "avx512f");
        present.then_some(Self(()))
    }
}

/// Eight lane booleans, one bit each: an AVX-512 mask register.
#[derive(Clone, Copy, Debug)]
pub struct Avx512Mask(__mmask8);

impl Sealed for Avx512 {}

#[target_feature(enable = "avx512f")]
#[inline]
fn avx512_run<W: WithSimd>(simd: Avx512, op: W) -> W::Output {
    op.with(simd)
}

impl Simd for Avx512 {
    const LANES: usize = 8;
    const NAME: &'static str = "avx512";
    const FMA: bool = true;
    type F = __m512d;
    type U = __m512i;
    type M = Avx512Mask;
    type Array = [f64; 8];
    type Words = [u64; 8];

    #[inline(always)]
    fn vectorize<W: WithSimd>(self, op: W) -> W::Output {
        // SAFETY: avx512_run only requires AVX-512F, which `self` proves.
        unsafe { avx512_run(self, op) }
    }

    #[inline(always)]
    fn mul_add(self, a: __m512d, b: __m512d, c: __m512d) -> Option<__m512d> {
        // SAFETY: the helper's only precondition is that the CPU has the
        // features it is compiled with, and `self` is a token that exists
        // only when it does.
        Some(unsafe { avx512::mul_add(a, b, c) })
    }

    #[inline(always)]
    fn load_partial(self, values: &[f64]) -> __m512d {
        // SAFETY: this token establishes AVX-512F; the helper checks the length
        // and enables memory accesses only for the supplied slice elements.
        unsafe { avx512::load_partial(values) }
    }
    #[inline(always)]
    fn load_strided(self, values: &[f64], stride: usize) -> __m512d {
        let fits = stride
            .checked_mul(7)
            .is_some_and(|last| last < values.len());
        assert!(fits, "strided load exceeds the slice");
        let p = values.as_ptr();
        // SAFETY: each index i*stride, i <= 7, is at most 7*stride, which
        // was just checked to be in bounds without overflow, so the pointer
        // stays inside the slice. Volatile keeps eight scalar loads: the
        // vectorizer would otherwise form a gather, which is microcoded and
        // several times slower on current Intel cores.
        let at = |i: usize| unsafe { p.wrapping_add(i * stride).read_volatile() };
        let (low, high) = ([at(0), at(1), at(2), at(3)], [at(4), at(5), at(6), at(7)]);
        // SAFETY: this token establishes AVX-512F.
        unsafe { avx512::from_quarters(low, high) }
    }
    #[inline(always)]
    fn store_partial(self, value: __m512d, out: &mut [f64]) {
        // SAFETY: this token establishes AVX-512F; the helper checks the length
        // and stores only to the supplied slice elements.
        unsafe { avx512::store_partial(value, out) }
    }
    #[inline(always)]
    fn gather_wrapped<const N: usize>(self, table: &[u64; N], index: __m512i) -> __m512d {
        // SAFETY: this token establishes AVX-512F. The helper masks every
        // index by N-1 before its table access.
        unsafe { avx512::gather_wrapped(table, index) }
    }
    #[inline(always)]
    fn gather_pair_wrapped<const N: usize>(
        self,
        table: &[u64; N],
        index: __m512i,
    ) -> (__m512d, __m512d) {
        // SAFETY: this token establishes AVX-512F. The helper bounds both
        // table words itself before issuing each unaligned 128-bit load.
        unsafe { avx512::gather_pair_wrapped(table, index) }
    }
    forward! { avx512;
        fn splat(x: f64) -> __m512d;
        fn splat_bits(x: u64) -> __m512i;
        fn load(a: [f64; 8]) -> __m512d;
        fn load_bits(a: [u64; 8]) -> __m512i;
        fn store(v: __m512d) -> [f64; 8];
        fn add(a: __m512d, b: __m512d) -> __m512d;
        fn pairwise_add(a: __m512d, b: __m512d) -> __m512d;
        fn even_lanes(a: __m512d, b: __m512d) -> __m512d;
        fn horizontal_adjacent(value: __m512d) -> f64;
        fn sub(a: __m512d, b: __m512d) -> __m512d;
        fn mul(a: __m512d, b: __m512d) -> __m512d;
        fn div(a: __m512d, b: __m512d) -> __m512d;
        fn abs(a: __m512d) -> __m512d;
        fn neg(a: __m512d) -> __m512d;
        fn lt(a: __m512d, b: __m512d) -> Avx512Mask;
        fn le(a: __m512d, b: __m512d) -> Avx512Mask;
        fn select(m: Avx512Mask, a: __m512d, b: __m512d) -> __m512d;
        fn keep(m: Avx512Mask, a: __m512d) -> __m512d;
        fn min_ordered(a: __m512d, b: __m512d) -> __m512d;
        fn to_bits(a: __m512d) -> __m512i;
        fn to_float(a: __m512i) -> __m512d;
        fn and_u(a: __m512i, b: __m512i) -> __m512i;
        fn or_u(a: __m512i, b: __m512i) -> __m512i;
        fn sub_u(a: __m512i, b: __m512i) -> __m512i;
        fn add_u(a: __m512i, b: __m512i) -> __m512i;
        fn shl_u(a: __m512i, n: u32) -> __m512i;
        fn shr_u(a: __m512i, n: u32) -> __m512i;
        fn eq_u(a: __m512i, b: __m512i) -> Avx512Mask;
    }

    // Mask registers are plain bytes: no instruction set is involved.
    #[inline(always)]
    fn and_m(self, a: Avx512Mask, b: Avx512Mask) -> Avx512Mask {
        Avx512Mask(a.0 & b.0)
    }
    #[inline(always)]
    fn or_m(self, a: Avx512Mask, b: Avx512Mask) -> Avx512Mask {
        Avx512Mask(a.0 | b.0)
    }
    #[inline(always)]
    fn not_m(self, a: Avx512Mask) -> Avx512Mask {
        Avx512Mask(!a.0)
    }
    #[inline(always)]
    fn mask_bits(self, m: Avx512Mask) -> u64 {
        u64::from(m.0)
    }
    #[inline(always)]
    fn mask_from_bits(self, bits: u64) -> Avx512Mask {
        #[allow(clippy::cast_possible_truncation)] // exactly eight mask lanes
        Avx512Mask(bits as u8)
    }
}

/// The AVX2 and AVX-512F instructions, one helper per backend method. Each
/// is compiled with its backend's features, so the intrinsics inside are safe
/// to call; calling a helper is `unsafe` from code without those features.
mod helpers {
    pub(super) mod sse2 {
        use core::arch::x86_64::{
            __m128d, __m128i, _mm_add_pd, _mm_and_pd, _mm_and_si128, _mm_andnot_pd,
            _mm_castpd_si128, _mm_castsi128_pd, _mm_cmpeq_epi32, _mm_cmple_pd, _mm_cmplt_pd,
            _mm_cvtsi64_si128, _mm_div_pd, _mm_loadu_pd, _mm_loadu_si128, _mm_min_pd,
            _mm_movemask_pd, _mm_mul_pd, _mm_or_pd, _mm_or_si128, _mm_set1_epi64x, _mm_set1_pd,
            _mm_shuffle_epi32, _mm_srl_epi64, _mm_storeu_pd, _mm_sub_epi64, _mm_sub_pd, _mm_xor_pd,
        };
        use core::arch::x86_64::{_mm_add_epi64, _mm_sll_epi64};
        use core::arch::x86_64::{_mm_add_sd, _mm_cvtsd_f64, _mm_unpackhi_pd, _mm_unpacklo_pd};

        use super::super::Sse2Mask;

        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn splat(x: f64) -> __m128d {
            _mm_set1_pd(x)
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn splat_bits(x: u64) -> __m128i {
            _mm_set1_epi64x(x.cast_signed())
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn load(a: [f64; 2]) -> __m128d {
            // SAFETY: `a` is the two f64 _mm_loadu_pd reads; it needs no alignment.
            unsafe { _mm_loadu_pd(a.as_ptr()) }
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn load_bits(a: [u64; 2]) -> __m128i {
            // SAFETY: `a` is the 16 bytes _mm_loadu_si128 reads, unaligned.
            unsafe { _mm_loadu_si128(a.as_ptr().cast()) }
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn store(v: __m128d) -> [f64; 2] {
            let mut out = [0.0; 2];
            // SAFETY: `out` is the two f64 _mm_storeu_pd writes, unaligned.
            unsafe { _mm_storeu_pd(out.as_mut_ptr(), v) };
            out
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn add(a: __m128d, b: __m128d) -> __m128d {
            _mm_add_pd(a, b)
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn pairwise_add(a: __m128d, b: __m128d) -> __m128d {
            // SSE2 only: HADD would incorrectly require SSE3.
            _mm_add_pd(_mm_unpacklo_pd(a, b), _mm_unpackhi_pd(a, b))
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn even_lanes(a: __m128d, b: __m128d) -> __m128d {
            _mm_unpacklo_pd(a, b)
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn horizontal_adjacent(value: __m128d) -> f64 {
            _mm_cvtsd_f64(_mm_add_sd(value, _mm_unpackhi_pd(value, value)))
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn sub(a: __m128d, b: __m128d) -> __m128d {
            _mm_sub_pd(a, b)
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn mul(a: __m128d, b: __m128d) -> __m128d {
            _mm_mul_pd(a, b)
        }
        #[cfg(target_feature = "fma")]
        #[target_feature(enable = "sse2,fma")]
        #[inline]
        pub(in super::super) fn mul_add(a: __m128d, b: __m128d, c: __m128d) -> __m128d {
            // VFMADD: a·b + c, rounded once.
            core::arch::x86_64::_mm_fmadd_pd(a, b, c)
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn div(a: __m128d, b: __m128d) -> __m128d {
            _mm_div_pd(a, b)
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn abs(a: __m128d) -> __m128d {
            _mm_andnot_pd(_mm_set1_pd(-0.0), a)
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn neg(a: __m128d) -> __m128d {
            _mm_xor_pd(a, _mm_set1_pd(-0.0))
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn lt(a: __m128d, b: __m128d) -> Sse2Mask {
            Sse2Mask(_mm_cmplt_pd(a, b))
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn le(a: __m128d, b: __m128d) -> Sse2Mask {
            Sse2Mask(_mm_cmple_pd(a, b))
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn and_m(a: Sse2Mask, b: Sse2Mask) -> Sse2Mask {
            Sse2Mask(_mm_and_pd(a.0, b.0))
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn or_m(a: Sse2Mask, b: Sse2Mask) -> Sse2Mask {
            Sse2Mask(_mm_or_pd(a.0, b.0))
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn not_m(a: Sse2Mask) -> Sse2Mask {
            Sse2Mask(_mm_xor_pd(a.0, _mm_castsi128_pd(_mm_set1_epi64x(-1))))
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn mask_bits(m: Sse2Mask) -> u64 {
            // MOVMSKPD: bit i is lane i's sign bit, so bits 0 and 1 only.
            u64::from(_mm_movemask_pd(m.0).cast_unsigned())
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn select(m: Sse2Mask, a: __m128d, b: __m128d) -> __m128d {
            // SSE2 has no blend: (m ∧ a) ∨ (¬m ∧ b), each mask lane all ones or zeros.
            _mm_or_pd(_mm_and_pd(m.0, a), _mm_andnot_pd(m.0, b))
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn keep(m: Sse2Mask, a: __m128d) -> __m128d {
            _mm_and_pd(m.0, a)
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn min_ordered(a: __m128d, b: __m128d) -> __m128d {
            // MINPD returns the first operand exactly when it is less.
            _mm_min_pd(a, b)
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn to_bits(a: __m128d) -> __m128i {
            _mm_castpd_si128(a)
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn to_float(a: __m128i) -> __m128d {
            _mm_castsi128_pd(a)
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn and_u(a: __m128i, b: __m128i) -> __m128i {
            _mm_and_si128(a, b)
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn or_u(a: __m128i, b: __m128i) -> __m128i {
            _mm_or_si128(a, b)
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn sub_u(a: __m128i, b: __m128i) -> __m128i {
            _mm_sub_epi64(a, b)
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn add_u(a: __m128i, b: __m128i) -> __m128i {
            _mm_add_epi64(a, b)
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn shl_u(a: __m128i, n: u32) -> __m128i {
            _mm_sll_epi64(a, _mm_cvtsi64_si128(i64::from(n)))
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn shr_u(a: __m128i, n: u32) -> __m128i {
            // PSRLQ by the count in the low 64 bits; 64 or more gives 0.
            _mm_srl_epi64(a, _mm_cvtsi64_si128(i64::from(n)))
        }
        #[target_feature(enable = "sse2")]
        #[inline]
        pub(in super::super) fn eq_u(a: __m128i, b: __m128i) -> Sse2Mask {
            // SSE2 compares 32-bit halves only: a 64-bit lane is equal when both
            // halves are, so AND each half's result with its partner's.
            let halves = _mm_cmpeq_epi32(a, b);
            let partners = _mm_shuffle_epi32::<0b10_11_00_01>(halves);
            Sse2Mask(_mm_castsi128_pd(_mm_and_si128(halves, partners)))
        }
    }

    pub(super) mod avx2 {
        use core::arch::x86_64::{
            __m256d, __m256i, _CMP_LE_OQ, _CMP_LT_OQ, _mm_cvtsi64_si128, _mm256_add_pd,
            _mm256_and_pd, _mm256_and_si256, _mm256_andnot_pd, _mm256_blendv_pd,
            _mm256_castpd_si256, _mm256_castsi256_pd, _mm256_cmp_pd, _mm256_cmpeq_epi64,
            _mm256_div_pd, _mm256_fmadd_pd, _mm256_loadu_pd, _mm256_loadu_si256, _mm256_min_pd,
            _mm256_movemask_pd, _mm256_mul_pd, _mm256_or_pd, _mm256_or_si256, _mm256_set1_epi64x,
            _mm256_set1_pd, _mm256_setr_pd, _mm256_srl_epi64, _mm256_storeu_pd, _mm256_sub_epi64,
            _mm256_sub_pd, _mm256_xor_pd,
        };
        use core::arch::x86_64::{
            _mm_add_sd, _mm_cvtsd_f64, _mm256_castpd256_pd128, _mm256_extractf128_pd,
            _mm256_hadd_pd, _mm256_permute4x64_pd, _mm256_unpacklo_pd,
        };
        use core::arch::x86_64::{_mm256_add_epi64, _mm256_sll_epi64};
        use core::arch::x86_64::{
            _mm256_cmpgt_epi64, _mm256_loadu2_m128d, _mm256_maskload_pd, _mm256_maskstore_pd,
            _mm256_setr_epi64x,
        };

        use super::super::Avx2Mask;

        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn splat(x: f64) -> __m256d {
            _mm256_set1_pd(x)
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn splat_bits(x: u64) -> __m256i {
            _mm256_set1_epi64x(x.cast_signed())
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn load_halves(low: &[f64; 2], high: &[f64; 2]) -> __m256d {
            // SAFETY: each pointer is a borrowed [f64; 2], the 16 bytes each
            // unaligned 128-bit load reads.
            unsafe { _mm256_loadu2_m128d(high.as_ptr(), low.as_ptr()) }
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn pairwise_add_halves(a: __m256d, b: __m256d) -> __m256d {
            _mm256_hadd_pd(a, b)
        }
        /// Lanes `0..len` all ones, the rest zero: the `vmaskmovpd` lane enables.
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        fn lane_enables(len: usize) -> __m256i {
            #[allow(clippy::cast_possible_wrap)] // len <= 4
            let len = len as i64;
            _mm256_cmpgt_epi64(_mm256_set1_epi64x(len), _mm256_setr_epi64x(0, 1, 2, 3))
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn load_partial(values: &[f64]) -> __m256d {
            assert!(values.len() <= 4, "partial load exceeds lane width");
            let enables = lane_enables(values.len());
            // SAFETY: only the first values.len() lanes are enabled, each in
            // the live slice; disabled lanes read nothing, fault-free, and are zero.
            unsafe { _mm256_maskload_pd(values.as_ptr(), enables) }
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn from_lanes(lanes: [f64; 4]) -> __m256d {
            let [a, b, c, d] = lanes;
            _mm256_setr_pd(a, b, c, d)
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn store_partial(value: __m256d, out: &mut [f64]) {
            assert!(out.len() <= 4, "partial store exceeds lane width");
            let enables = lane_enables(out.len());
            // SAFETY: enabled lanes are exactly the elements of the exclusive
            // output slice; disabled lanes write nothing and cannot fault.
            unsafe { _mm256_maskstore_pd(out.as_mut_ptr(), enables, value) }
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn load(a: [f64; 4]) -> __m256d {
            // SAFETY: `a` is the four f64 _mm256_loadu_pd reads, unaligned.
            unsafe { _mm256_loadu_pd(a.as_ptr()) }
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn load_bits(a: [u64; 4]) -> __m256i {
            // SAFETY: `a` is the 32 bytes _mm256_loadu_si256 reads, unaligned.
            unsafe { _mm256_loadu_si256(a.as_ptr().cast()) }
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn store(v: __m256d) -> [f64; 4] {
            let mut out = [0.0; 4];
            // SAFETY: `out` is the four f64 _mm256_storeu_pd writes, unaligned.
            unsafe { _mm256_storeu_pd(out.as_mut_ptr(), v) };
            out
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn add(a: __m256d, b: __m256d) -> __m256d {
            _mm256_add_pd(a, b)
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn pairwise_add(a: __m256d, b: __m256d) -> __m256d {
            // HADD interleaves the a/b pairs across its 128-bit halves.
            _mm256_permute4x64_pd::<0xd8>(_mm256_hadd_pd(a, b))
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn even_lanes(a: __m256d, b: __m256d) -> __m256d {
            // UNPCKLPD gives [a0, b0, a2, b2]; the permutation restores order.
            _mm256_permute4x64_pd::<0xd8>(_mm256_unpacklo_pd(a, b))
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn horizontal_adjacent(value: __m256d) -> f64 {
            let pairs = _mm256_hadd_pd(value, value);
            _mm_cvtsd_f64(_mm_add_sd(
                _mm256_castpd256_pd128(pairs),
                _mm256_extractf128_pd::<1>(pairs),
            ))
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn sub(a: __m256d, b: __m256d) -> __m256d {
            _mm256_sub_pd(a, b)
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn mul(a: __m256d, b: __m256d) -> __m256d {
            _mm256_mul_pd(a, b)
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn div(a: __m256d, b: __m256d) -> __m256d {
            _mm256_div_pd(a, b)
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn mul_add(a: __m256d, b: __m256d, c: __m256d) -> __m256d {
            // VFMADD: a·b + c, rounded once.
            _mm256_fmadd_pd(a, b, c)
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn abs(a: __m256d) -> __m256d {
            _mm256_andnot_pd(_mm256_set1_pd(-0.0), a)
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn neg(a: __m256d) -> __m256d {
            _mm256_xor_pd(a, _mm256_set1_pd(-0.0))
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn lt(a: __m256d, b: __m256d) -> Avx2Mask {
            Avx2Mask(_mm256_cmp_pd::<_CMP_LT_OQ>(a, b))
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn le(a: __m256d, b: __m256d) -> Avx2Mask {
            Avx2Mask(_mm256_cmp_pd::<_CMP_LE_OQ>(a, b))
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn and_m(a: Avx2Mask, b: Avx2Mask) -> Avx2Mask {
            Avx2Mask(_mm256_and_pd(a.0, b.0))
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn or_m(a: Avx2Mask, b: Avx2Mask) -> Avx2Mask {
            Avx2Mask(_mm256_or_pd(a.0, b.0))
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn not_m(a: Avx2Mask) -> Avx2Mask {
            Avx2Mask(_mm256_xor_pd(
                a.0,
                _mm256_castsi256_pd(_mm256_set1_epi64x(-1)),
            ))
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn mask_bits(m: Avx2Mask) -> u64 {
            // VMOVMSKPD: bit i is lane i's sign bit, so bits 0 to 3 only.
            u64::from(_mm256_movemask_pd(m.0).cast_unsigned())
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn select(m: Avx2Mask, a: __m256d, b: __m256d) -> __m256d {
            // VBLENDVPD takes the second operand where the mask's sign bit is
            // set; each mask lane is all ones or all zeros.
            _mm256_blendv_pd(b, a, m.0)
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn keep(m: Avx2Mask, a: __m256d) -> __m256d {
            _mm256_and_pd(m.0, a)
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn min_ordered(a: __m256d, b: __m256d) -> __m256d {
            // VMINPD returns the first operand exactly when it is less.
            _mm256_min_pd(a, b)
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn to_bits(a: __m256d) -> __m256i {
            _mm256_castpd_si256(a)
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn to_float(a: __m256i) -> __m256d {
            _mm256_castsi256_pd(a)
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn and_u(a: __m256i, b: __m256i) -> __m256i {
            _mm256_and_si256(a, b)
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn or_u(a: __m256i, b: __m256i) -> __m256i {
            _mm256_or_si256(a, b)
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn sub_u(a: __m256i, b: __m256i) -> __m256i {
            _mm256_sub_epi64(a, b)
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn add_u(a: __m256i, b: __m256i) -> __m256i {
            _mm256_add_epi64(a, b)
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn shl_u(a: __m256i, n: u32) -> __m256i {
            _mm256_sll_epi64(a, _mm_cvtsi64_si128(i64::from(n)))
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn shr_u(a: __m256i, n: u32) -> __m256i {
            // VPSRLQ by the count in the low 64 bits; 64 or more gives 0.
            _mm256_srl_epi64(a, _mm_cvtsi64_si128(i64::from(n)))
        }
        #[target_feature(enable = "avx2,fma")]
        #[inline]
        pub(in super::super) fn eq_u(a: __m256i, b: __m256i) -> Avx2Mask {
            Avx2Mask(_mm256_castsi256_pd(_mm256_cmpeq_epi64(a, b)))
        }
    }

    pub(super) mod avx512 {
        use core::arch::x86_64::{
            __m512d, __m512i, _CMP_LE_OQ, _CMP_LT_OQ, _mm_cvtsi64_si128, _mm512_abs_pd,
            _mm512_add_pd, _mm512_and_si512, _mm512_castpd_si512, _mm512_castsi512_pd,
            _mm512_cmp_pd_mask, _mm512_cmpeq_epi64_mask, _mm512_div_pd, _mm512_fmadd_pd,
            _mm512_loadu_pd, _mm512_loadu_si512, _mm512_mask_blend_pd, _mm512_maskz_mov_pd,
            _mm512_min_pd, _mm512_mul_pd, _mm512_or_si512, _mm512_set1_epi64, _mm512_set1_pd,
            _mm512_setr_pd, _mm512_srl_epi64, _mm512_storeu_pd, _mm512_sub_epi64, _mm512_sub_pd,
            _mm512_xor_si512,
        };
        use core::arch::x86_64::{
            _mm512_add_epi64, _mm512_mask_storeu_pd, _mm512_maskz_loadu_pd, _mm512_sll_epi64,
        };

        use core::arch::x86_64::{
            _mm_loadu_si128, _mm_unpackhi_epi64, _mm_unpacklo_epi64, _mm512_castsi128_si512,
            _mm512_inserti32x4,
        };

        use core::arch::x86_64::{_mm256_storeu_si256, _mm512_cvtepi64_epi32};
        use core::arch::x86_64::{_mm512_cvtsd_f64, _mm512_permutex2var_pd, _mm512_setr_epi64};

        use super::super::Avx512Mask;

        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn gather_wrapped<const N: usize>(
            table: &[u64; N],
            index: __m512i,
        ) -> __m512d {
            assert!(
                N.is_power_of_two(),
                "gather table length must be a positive power of two"
            );
            #[allow(clippy::cast_possible_wrap)] // a Rust array cannot exceed isize::MAX bytes
            let index = _mm512_and_si512(index, _mm512_set1_epi64((N - 1) as i64));
            // SAFETY: masked indices are in 0..N; scale eight addresses exactly
            // the u64 elements of the live array. This helper has AVX-512F.
            unsafe { core::arch::x86_64::_mm512_i64gather_pd::<8>(index, table.as_ptr().cast()) }
        }

        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn gather_pair_wrapped<const N: usize>(
            table: &[u64; N],
            index: __m512i,
        ) -> (__m512d, __m512d) {
            assert!(
                N >= 2 && N.is_power_of_two(),
                "pair table length must be a power of two >= 2"
            );
            let words = if N <= u32::MAX as usize {
                #[allow(clippy::cast_possible_wrap)] // bit mask, not signed arithmetic
                let mask = (N - 2) as i64;
                let narrowed =
                    _mm512_cvtepi64_epi32(_mm512_and_si512(index, _mm512_set1_epi64(mask)));
                // x86 is little-endian: each u64 holds two adjacent u32
                // indices. Extracting both halves shares their lane transfer.
                let mut pairs = [0_u64; 4];
                // SAFETY: pairs has the 32 bytes written by the unaligned
                // AVX store; this AVX-512F helper also has AVX enabled.
                unsafe { _mm256_storeu_si256(pairs.as_mut_ptr().cast(), narrowed) };
                [
                    pairs[0] & u64::from(u32::MAX),
                    pairs[0] >> 32,
                    pairs[1] & u64::from(u32::MAX),
                    pairs[1] >> 32,
                    pairs[2] & u64::from(u32::MAX),
                    pairs[2] >> 32,
                    pairs[3] & u64::from(u32::MAX),
                    pairs[3] >> 32,
                ]
            } else {
                store(_mm512_castsi512_pd(index)).map(f64::to_bits)
            };
            let pair = |lane: usize| {
                #[allow(clippy::cast_possible_truncation)] // bounded by N-2
                let i = (words[lane] & (N - 2) as u64) as usize;
                let row = &table[i..i + 2];
                // SAFETY: row contains exactly two u64 words, the 16 bytes
                // read by this unaligned load. Its checked slice is in table.
                unsafe { _mm_loadu_si128(row.as_ptr().cast()) }
            };
            let (a, b, c, d, e, f, g, h) = (
                pair(0),
                pair(1),
                pair(2),
                pair(3),
                pair(4),
                pair(5),
                pair(6),
                pair(7),
            );
            macro_rules! assemble {
                ($unpack:ident) => {{
                    let v = _mm512_castsi128_si512($unpack(a, b));
                    let v = _mm512_inserti32x4::<1>(v, $unpack(c, d));
                    let v = _mm512_inserti32x4::<2>(v, $unpack(e, f));
                    _mm512_castsi512_pd(_mm512_inserti32x4::<3>(v, $unpack(g, h)))
                }};
            }
            (assemble!(_mm_unpacklo_epi64), assemble!(_mm_unpackhi_epi64))
        }

        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn load_partial(values: &[f64]) -> __m512d {
            assert!(values.len() <= 8, "partial load exceeds lane width");
            #[allow(clippy::cast_possible_truncation)] // len <= 8, so the mask fits u8
            let mask = ((1_u16 << values.len()) - 1) as u8;
            // SAFETY: only the first values.len() lanes are enabled, each in
            // the live slice; disabled lanes perform no memory access.
            unsafe { _mm512_maskz_loadu_pd(mask, values.as_ptr()) }
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn from_quarters(low: [f64; 4], high: [f64; 4]) -> __m512d {
            let [a, b, c, d] = low;
            let [e, f, g, h] = high;
            _mm512_setr_pd(a, b, c, d, e, f, g, h)
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn store_partial(value: __m512d, out: &mut [f64]) {
            assert!(out.len() <= 8, "partial store exceeds lane width");
            #[allow(clippy::cast_possible_truncation)] // len <= 8, so the mask fits u8
            let mask = ((1_u16 << out.len()) - 1) as u8;
            // SAFETY: enabled lanes are exactly the elements of the exclusive
            // output slice; disabled lanes perform no memory access.
            unsafe { _mm512_mask_storeu_pd(out.as_mut_ptr(), mask, value) }
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn splat(x: f64) -> __m512d {
            _mm512_set1_pd(x)
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn splat_bits(x: u64) -> __m512i {
            _mm512_set1_epi64(x.cast_signed())
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn load(a: [f64; 8]) -> __m512d {
            // SAFETY: `a` is the eight f64 _mm512_loadu_pd reads, unaligned.
            unsafe { _mm512_loadu_pd(a.as_ptr()) }
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn load_bits(a: [u64; 8]) -> __m512i {
            // SAFETY: `a` is the 64 bytes _mm512_loadu_si512 reads, unaligned.
            unsafe { _mm512_loadu_si512(a.as_ptr().cast()) }
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn store(v: __m512d) -> [f64; 8] {
            let mut out = [0.0; 8];
            // SAFETY: `out` is the eight f64 _mm512_storeu_pd writes, unaligned.
            unsafe { _mm512_storeu_pd(out.as_mut_ptr(), v) };
            out
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn add(a: __m512d, b: __m512d) -> __m512d {
            _mm512_add_pd(a, b)
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn pairwise_add(a: __m512d, b: __m512d) -> __m512d {
            // All three operations require F only, not AVX-512DQ.
            let even = _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14);
            let odd = _mm512_setr_epi64(1, 3, 5, 7, 9, 11, 13, 15);
            _mm512_add_pd(
                _mm512_permutex2var_pd(a, even, b),
                _mm512_permutex2var_pd(a, odd, b),
            )
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn even_lanes(a: __m512d, b: __m512d) -> __m512d {
            let even = _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14);
            _mm512_permutex2var_pd(a, even, b)
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn horizontal_adjacent(value: __m512d) -> f64 {
            let pairs = pairwise_add(value, value);
            let quads = pairwise_add(pairs, pairs);
            _mm512_cvtsd_f64(pairwise_add(quads, quads))
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn sub(a: __m512d, b: __m512d) -> __m512d {
            _mm512_sub_pd(a, b)
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn mul(a: __m512d, b: __m512d) -> __m512d {
            _mm512_mul_pd(a, b)
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn div(a: __m512d, b: __m512d) -> __m512d {
            _mm512_div_pd(a, b)
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn mul_add(a: __m512d, b: __m512d, c: __m512d) -> __m512d {
            // VFMADD: a·b + c, rounded once.
            _mm512_fmadd_pd(a, b, c)
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn abs(a: __m512d) -> __m512d {
            _mm512_abs_pd(a)
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn neg(a: __m512d) -> __m512d {
            // AVX-512F has no floating-point XOR (that is AVX-512DQ): flip the
            // sign bit in the integer domain.
            _mm512_castsi512_pd(_mm512_xor_si512(
                _mm512_castpd_si512(a),
                _mm512_set1_epi64(i64::MIN),
            ))
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn lt(a: __m512d, b: __m512d) -> Avx512Mask {
            Avx512Mask(_mm512_cmp_pd_mask::<_CMP_LT_OQ>(a, b))
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn le(a: __m512d, b: __m512d) -> Avx512Mask {
            Avx512Mask(_mm512_cmp_pd_mask::<_CMP_LE_OQ>(a, b))
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn select(m: Avx512Mask, a: __m512d, b: __m512d) -> __m512d {
            // VBLENDMPD takes its second operand where the mask bit is set.
            _mm512_mask_blend_pd(m.0, b, a)
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn keep(m: Avx512Mask, a: __m512d) -> __m512d {
            _mm512_maskz_mov_pd(m.0, a)
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn min_ordered(a: __m512d, b: __m512d) -> __m512d {
            // VMINPD returns the first operand exactly when it is less.
            _mm512_min_pd(a, b)
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn to_bits(a: __m512d) -> __m512i {
            _mm512_castpd_si512(a)
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn to_float(a: __m512i) -> __m512d {
            _mm512_castsi512_pd(a)
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn and_u(a: __m512i, b: __m512i) -> __m512i {
            _mm512_and_si512(a, b)
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn or_u(a: __m512i, b: __m512i) -> __m512i {
            _mm512_or_si512(a, b)
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn sub_u(a: __m512i, b: __m512i) -> __m512i {
            _mm512_sub_epi64(a, b)
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn add_u(a: __m512i, b: __m512i) -> __m512i {
            _mm512_add_epi64(a, b)
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn shl_u(a: __m512i, n: u32) -> __m512i {
            _mm512_sll_epi64(a, _mm_cvtsi64_si128(i64::from(n)))
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn shr_u(a: __m512i, n: u32) -> __m512i {
            // VPSRLQ by the count in the low 64 bits; 64 or more gives 0.
            _mm512_srl_epi64(a, _mm_cvtsi64_si128(i64::from(n)))
        }
        #[target_feature(enable = "avx512f")]
        #[inline]
        pub(in super::super) fn eq_u(a: __m512i, b: __m512i) -> Avx512Mask {
            Avx512Mask(_mm512_cmpeq_epi64_mask(a, b))
        }
    }
}
