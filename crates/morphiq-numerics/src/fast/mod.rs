//! Explicit bounded-approximation primitives alongside the strong APIs.
//!
//! Each function (or independent output) states its accelerated domain. Outside
//! it, the corresponding strong API supplies its existing result and semantics.
//! The slice APIs preserve this namespace's scalar bits. They do not promise
//! the strong API's bits or correctly rounded results in the accelerated domain.
//! See `docs/fast.md` for the bounds and their derivation.

mod cdf;
mod cdf_far_tables;
mod cdf_tables;
pub mod elementary;
#[cfg(feature = "simd")]
pub(crate) mod lanes;
pub mod normal;
pub mod random;
mod random_tables;
pub mod reduce;

#[cfg(test)]
mod tests;
