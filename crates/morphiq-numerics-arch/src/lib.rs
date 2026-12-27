//! Safe binary64 SIMD lanes for `morphiq-numerics`.
//!
//! A *backend* is a zero-sized token type implementing [`Simd`]: [`Scalar`]
//! (one lane, everywhere), `Neon` (two lanes, aarch64), `Sse2` (two lanes,
//! x86-64), `Avx2` (four lanes, AVX2 and FMA) and `Avx512` (eight lanes,
//! AVX-512F). A token can only be obtained from its constructor, which checks
//! that the CPU has the backend's features, so holding one proves they are
//! present; every operation takes the token, so no operation can run on a CPU
//! without its instructions. [`dispatch`] picks the widest available backend.
//!
//! Arithmetic uses IEEE 754 binary64, round-to-nearest-even, exactly as the
//! scalar `f64` operations compute it. Pointwise operations differ in width,
//! never in a lane's result. [`Simd::pairwise_add`] and
//! [`Simd::horizontal_adjacent`] combine lanes using their specified adjacent
//! rounding trees; kernels must preserve their logical tree across widths.
//! [`Simd::mul_add`] is fused (one rounding) and returns `None` on backends
//! without a hardware fused multiply-add ([`Simd::FMA`]); it is never emulated.
//!
//! This is the workspace's only crate with `unsafe` code. The safety argument
//! and the API are in
//! [`docs/arch.md`](https://github.com/MorphIQ-Labs/morphiq-numerics/blob/main/docs/arch.md).
//!
//! The crate is `no_std` and has no dependencies. The `std` feature turns on
//! runtime detection; without it a backend is available only when the target
//! enables its features at compile time.

#![no_std]

#[cfg(any(feature = "std", test))]
extern crate std;

/// Implements each listed `Simd` method by one call to the backend's
/// `#[target_feature]` helper of the same name.
#[cfg(any(
    all(target_arch = "aarch64", target_feature = "neon"),
    all(target_arch = "x86_64", target_feature = "sse2")
))]
macro_rules! forward {
    ($module:ident; $( fn $name:ident($($arg:ident: $ty:ty),*) -> $ret:ty; )*) => {
        $(
            #[inline(always)]
            fn $name(self, $($arg: $ty),*) -> $ret {
                // SAFETY: the helper's only precondition is that the CPU has
                // the features it is compiled with, and `self` is a token
                // that exists only when it does: constructed after detection,
                // or where the target itself enables them.
                unsafe { $module::$name($($arg),*) }
            }
        )*
    };
}

#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
mod neon;
mod scalar;
#[cfg(test)]
mod tests;
#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
mod x86_64;

#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
pub use neon::{Neon, NeonMask};
pub use scalar::Scalar;
#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
pub use x86_64::{Avx2, Avx2Mask, Avx512, Avx512Mask, Sse2, Sse2Mask};

mod sealed {
    /// The table words [`read_lane`](super::read_lane) reads.
    pub trait Word: Copy {}
    impl Word for u64 {}
    impl Word for f64 {}
    impl Word for usize {}
    /// Only this crate's backends implement [`Simd`](super::Simd).
    pub trait Sealed {}
}

/// An operation generic over the backend, run by [`Simd::vectorize`] or
/// [`dispatch`].
///
/// Mark the implementation of [`with`](WithSimd::with), and every generic
/// function it calls, `#[inline(always)]`: the operation is then compiled
/// inside a function with the backend's target features enabled, and each
/// lane operation becomes one instruction.
pub trait WithSimd {
    /// The operation's result.
    type Output;
    /// Runs the operation on `simd`'s lanes.
    fn with<S: Simd>(self, simd: S) -> Self::Output;
}

/// Read one lane's table word, as its own load.
///
/// A kernel that fills a lane array from ordinary table reads leaves the
/// compiler free to merge them into a hardware gather. Whether a gather is
/// faster depends on the processor, and [`Simd::gather_wrapped`] owns that
/// choice; every other per-lane table read goes through this function. It
/// returns `*word` on every target.
#[inline(always)]
pub fn read_lane<T: sealed::Word>(word: &T) -> T {
    #[cfg(target_arch = "x86_64")]
    {
        // SAFETY: a reference is valid, aligned and initialized for reads.
        // Volatile keeps the load separate from the other lanes' loads.
        unsafe { core::ptr::from_ref(word).read_volatile() }
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        *word
    }
}

/// A backend's lanes and their operations.
///
/// `F` holds [`LANES`](Simd::LANES) binary64 numbers, `U` as many 64-bit words
/// and `M` as many booleans. Pointwise operations act on every lane independently,
/// as the scalar operation they name: `add` is `a + b` rounded to nearest, ties
/// to even, and so on, with IEEE 754 special values. The explicitly cross-lane
/// [`pairwise_add`](Simd::pairwise_add) and
/// [`horizontal_adjacent`](Simd::horizontal_adjacent) have fixed adjacent-tree
/// semantics. Comparisons are ordered: false when either operand is NaN.
pub trait Simd: Copy + Send + Sync + core::fmt::Debug + sealed::Sealed + 'static {
    /// The number of lanes.
    const LANES: usize;
    /// The backend's name, for reports.
    const NAME: &'static str;
    /// Whether the backend has a hardware fused multiply-add.
    const FMA: bool;
    /// `LANES` binary64 numbers.
    type F: Copy;
    /// `LANES` 64-bit words.
    type U: Copy;
    /// `LANES` booleans.
    type M: Copy;
    /// `[f64; LANES]`.
    type Array: Copy + Default + AsRef<[f64]> + AsMut<[f64]>;
    /// `[u64; LANES]`.
    type Words: Copy + Default + AsRef<[u64]> + AsMut<[u64]>;

    /// Runs `op` inside a function compiled with this backend's target
    /// features enabled, so that its lane operations inline as single
    /// instructions.
    fn vectorize<W: WithSimd>(self, op: W) -> W::Output;

    /// Every lane `x`.
    fn splat(self, x: f64) -> Self::F;
    /// Every lane `x`.
    fn splat_bits(self, x: u64) -> Self::U;
    /// The lanes of `a`, in order.
    fn load(self, a: Self::Array) -> Self::F;
    /// The lanes of `a`, in order.
    fn load_bits(self, a: Self::Words) -> Self::U;
    /// The lanes of `v`, in order.
    fn store(self, v: Self::F) -> Self::Array;

    /// `a + b`.
    fn add(self, a: Self::F, b: Self::F) -> Self::F;
    /// `a − b`.
    fn sub(self, a: Self::F, b: Self::F) -> Self::F;
    /// `a · b`.
    fn mul(self, a: Self::F, b: Self::F) -> Self::F;
    /// `a / b`.
    fn div(self, a: Self::F, b: Self::F) -> Self::F;
    /// `a·b + c` rounded once, on a backend with a hardware fused
    /// multiply-add ([`FMA`](Simd::FMA)); `None` on one without, which never
    /// emulates it.
    fn mul_add(self, a: Self::F, b: Self::F, c: Self::F) -> Option<Self::F>;
    /// `|a|`: the sign bit cleared.
    fn abs(self, a: Self::F) -> Self::F;
    /// `−a`: the sign bit flipped.
    fn neg(self, a: Self::F) -> Self::F;

    /// `a < b`.
    fn lt(self, a: Self::F, b: Self::F) -> Self::M;
    /// `a ≤ b`.
    fn le(self, a: Self::F, b: Self::F) -> Self::M;
    /// `a ∧ b`.
    fn and_m(self, a: Self::M, b: Self::M) -> Self::M;
    /// `a ∨ b`.
    fn or_m(self, a: Self::M, b: Self::M) -> Self::M;
    /// `¬a`.
    fn not_m(self, a: Self::M) -> Self::M;
    /// Bit `i` set when lane `i` is true; the bits above `LANES` are clear.
    fn mask_bits(self, m: Self::M) -> u64;
    /// Lane `i` is true exactly when bit `i` is set; higher bits are ignored.
    #[inline(always)]
    fn mask_from_bits(self, bits: u64) -> Self::M {
        let mut lane_bits = Self::Words::default();
        for (i, word) in lane_bits.as_mut().iter_mut().enumerate() {
            *word = 1 << i;
        }
        let lane_bits = self.load_bits(lane_bits);
        self.eq_u(self.and_u(self.splat_bits(bits), lane_bits), lane_bits)
    }

    /// `a` where `m` is true, else `b`.
    fn select(self, m: Self::M, a: Self::F, b: Self::F) -> Self::F;
    /// `a` where `m` is true, else `+0`.
    #[inline(always)]
    fn keep(self, m: Self::M, a: Self::F) -> Self::F {
        self.select(m, a, self.splat(0.0))
    }

    /// The encoding of `a` (`f64::to_bits`).
    fn to_bits(self, a: Self::F) -> Self::U;
    /// The binary64 number encoded by `a` (`f64::from_bits`).
    fn to_float(self, a: Self::U) -> Self::F;
    /// `a & b`.
    fn and_u(self, a: Self::U, b: Self::U) -> Self::U;
    /// `a | b`.
    fn or_u(self, a: Self::U, b: Self::U) -> Self::U;
    /// `a − b`, wrapping.
    fn sub_u(self, a: Self::U, b: Self::U) -> Self::U;
    /// `a >> n`, logical; zero for `n ≥ 64`.
    fn shr_u(self, a: Self::U, n: u32) -> Self::U;
    /// `a + b`, wrapping independently in each lane.
    #[inline(always)]
    fn add_u(self, a: Self::U, b: Self::U) -> Self::U {
        self.sub_u(a, self.sub_u(self.splat_bits(0), b))
    }
    /// `a << n`, with zero for `n >= 64`.
    #[inline(always)]
    fn shl_u(self, a: Self::U, n: u32) -> Self::U {
        let a = self.store(self.to_float(a));
        let mut out = Self::Words::default();
        for (out, a) in out.as_mut().iter_mut().zip(a.as_ref()) {
            *out = a.to_bits().checked_shl(n).unwrap_or(0);
        }
        self.load_bits(out)
    }
    /// This backend for evaluating several independent vectors that read the
    /// same tables. A backend may then prefer table reads with more throughput
    /// and more latency; every read still returns the same words, so results
    /// never change. The default, and every backend but AVX-512F, returns
    /// `self`.
    #[must_use]
    #[inline(always)]
    fn batched(self) -> Self {
        self
    }
    /// Load `table[index % N]` as binary64 bits in each lane.
    ///
    /// # Panics
    /// If `N` is not a positive power of two. Masking inside this owner
    /// bounds every memory access, including arbitrary caller indices.
    #[inline(always)]
    fn gather_wrapped<const N: usize>(self, table: &[u64; N], index: Self::U) -> Self::F {
        assert!(
            N.is_power_of_two(),
            "gather table length must be a positive power of two"
        );
        let index = self.store(self.to_float(index));
        let mut out = Self::Array::default();
        for (out, index) in out.as_mut().iter_mut().zip(index.as_ref()) {
            #[allow(clippy::cast_possible_truncation)]
            // The mask bounds the index by a valid array length.
            let index = (index.to_bits() & (N - 1) as u64) as usize;
            *out = f64::from_bits(read_lane(&table[index]));
        }
        self.load(out)
    }
    /// Load adjacent table words into two vectors without changing their bits.
    /// Each lane loads `table[index & (N-2)]` and the following word. Clearing
    /// the low bit chooses an aligned pair; masking wraps arbitrary indices.
    ///
    /// # Panics
    /// If `N` is not a power of two of at least two words.
    #[inline(always)]
    fn gather_pair_wrapped<const N: usize>(
        self,
        table: &[u64; N],
        index: Self::U,
    ) -> (Self::F, Self::F) {
        assert!(
            N >= 2 && N.is_power_of_two(),
            "pair table length must be a power of two >= 2"
        );
        let words = self.store(self.to_float(index));
        let (mut first, mut second) = (Self::Array::default(), Self::Array::default());
        for (lane, word) in words.as_ref().iter().enumerate() {
            #[allow(clippy::cast_possible_truncation)] // the mask bounds both accesses
            let i = (word.to_bits() & (N - 2) as u64) as usize;
            first.as_mut()[lane] = f64::from_bits(read_lane(&table[i]));
            second.as_mut()[lane] = f64::from_bits(read_lane(&table[i + 1]));
        }
        (self.load(first), self.load(second))
    }

    /// Load a prefix of at most `LANES` values; remaining lanes are positive zero.
    ///
    /// # Panics
    /// If the slice is longer than `LANES`.
    #[inline(always)]
    fn load_partial(self, values: &[f64]) -> Self::F {
        assert!(
            values.len() <= Self::LANES,
            "partial load exceeds lane width"
        );
        let mut a = Self::Array::default();
        a.as_mut()[..values.len()].copy_from_slice(values);
        self.load(a)
    }
    /// Adjacent rounded sums of `a`, followed by adjacent rounded sums of `b`.
    /// For width one, returns `a + b`. No fusion or reassociation is permitted.
    fn pairwise_add(self, a: Self::F, b: Self::F) -> Self::F;
    /// Lane `i` is `values[i * stride]`.
    ///
    /// # Panics
    /// Unless `(LANES - 1) * stride < values.len()`.
    #[inline(always)]
    fn load_strided(self, values: &[f64], stride: usize) -> Self::F {
        let mut a = Self::Array::default();
        for (i, lane) in a.as_mut().iter_mut().enumerate() {
            *lane = values[i * stride];
        }
        self.load(a)
    }
    /// The even-indexed lanes of `a`, then those of `b`, in order: the
    /// components of a stride-two view loaded as two contiguous vectors.
    ///
    /// # Panics
    /// If `LANES < 2`.
    #[inline(always)]
    fn even_lanes(self, a: Self::F, b: Self::F) -> Self::F {
        assert!(Self::LANES >= 2, "even lanes need at least two lanes");
        let (a, b, half) = (self.store(a), self.store(b), Self::LANES / 2);
        let mut out = Self::Array::default();
        for i in 0..half {
            out.as_mut()[i] = a.as_ref()[2 * i];
            out.as_mut()[half + i] = b.as_ref()[2 * i];
        }
        self.load(out)
    }

    /// Lanes `0..LANES/2` from `low` and lanes `LANES/2..` from `high`, each a
    /// prefix of at most `LANES/2` values; remaining lanes are positive zero.
    ///
    /// # Panics
    /// If `LANES < 4`, or either slice is longer than `LANES/2`.
    #[inline(always)]
    fn load_halves(self, low: &[f64], high: &[f64]) -> Self::F {
        let half = Self::LANES / 2;
        assert!(Self::LANES >= 4, "halves need at least four lanes");
        assert!(
            low.len() <= half && high.len() <= half,
            "half load exceeds half width"
        );
        let mut a = Self::Array::default();
        a.as_mut()[..low.len()].copy_from_slice(low);
        a.as_mut()[half..half + high.len()].copy_from_slice(high);
        self.load(a)
    }
    /// [`Simd::pairwise_add`] within each half of the lanes: in each half, the
    /// adjacent rounded sums of that half of `a`, then of that half of `b`.
    /// At width four, `[a0+a1, b0+b1, a2+a3, b2+b3]`. No fusion or
    /// reassociation is permitted.
    ///
    /// # Panics
    /// If `LANES < 4`.
    #[inline(always)]
    fn pairwise_add_halves(self, a: Self::F, b: Self::F) -> Self::F {
        assert!(Self::LANES >= 4, "halves need at least four lanes");
        let (a, b, half) = (self.store(a), self.store(b), Self::LANES / 2);
        let (a, b) = (a.as_ref(), b.as_ref());
        let mut out = Self::Array::default();
        for h in [0, half] {
            for i in 0..half / 2 {
                out.as_mut()[h + i] = a[h + 2 * i] + a[h + 2 * i + 1];
                out.as_mut()[h + half / 2 + i] = b[h + 2 * i] + b[h + 2 * i + 1];
            }
        }
        self.load(out)
    }

    /// Reduce by the balanced adjacent tree, preserving every rounding edge.
    /// Width one returns its lane unchanged, including its original NaN bits.
    /// Arithmetic NaN payloads at wider widths are not specified.
    fn horizontal_adjacent(self, value: Self::F) -> f64;

    /// Store only the prefix selected by the output slice's length.
    ///
    /// # Panics
    /// If the slice is longer than `LANES`.
    #[inline(always)]
    fn store_partial(self, value: Self::F, out: &mut [f64]) {
        assert!(out.len() <= Self::LANES, "partial store exceeds lane width");
        out.copy_from_slice(&self.store(value).as_ref()[..out.len()]);
    }
    /// `a = b`.
    fn eq_u(self, a: Self::U, b: Self::U) -> Self::M;
}

/// Runs `op` on the widest backend this CPU has: AVX-512F, then AVX2 with
/// FMA, then SSE2 on x86-64; NEON on aarch64; otherwise [`Scalar`].
pub fn dispatch<W: WithSimd>(op: W) -> W::Output {
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    {
        if let Some(simd) = Avx512::try_new() {
            return simd.vectorize(op);
        }
        if let Some(simd) = Avx2::try_new() {
            return simd.vectorize(op);
        }
        if let Some(simd) = Sse2::try_new() {
            return simd.vectorize(op);
        }
    }
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    {
        Neon::new().vectorize(op)
    }
    #[cfg(not(all(target_arch = "aarch64", target_feature = "neon")))]
    {
        Scalar::new().vectorize(op)
    }
}
