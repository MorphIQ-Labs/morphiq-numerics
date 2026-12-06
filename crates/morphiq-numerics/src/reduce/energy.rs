//! Ordered squared energies, with no intermediate input-sized buffer.

use super::{CANONICAL_NAN, ReductionError, defined};

#[cfg(feature = "simd")]
mod lanes;

/// The independently defined outputs of [`distance_energy`].
///
/// This is a pair of squared energies, not a normalized error or a convergence
/// decision. One field can be finite even when the other is infinite or NaN.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct EnergyPair {
    /// Ordered sum of the squared, rounded differences `x[i] - y[i]`.
    pub squared_distance: f64,
    /// Ordered sum of `y[i] * y[i]`, with [`super::sum_squares`]'s bits.
    pub reference_energy: f64,
}

/// Squared distance from `x` to `y` and squared energy of `y`, in one pass.
///
/// For each index, subtraction and each multiplication round separately. Each
/// accumulator starts with its first term and adds the rest left to right,
/// without fused multiply-add. Empty inputs return two positive zeros.
/// `reference_energy` is [`super::sum_squares`]`(y)`, bit for bit.
///
/// A NaN distance is the first input NaN by index (`x` before `y`), unchanged,
/// or the canonical quiet NaN if arithmetic created it. Reference energy
/// considers only NaNs in `y`; a NaN in `x` cannot contaminate it. Infinities,
/// overflow and underflow follow the specified arithmetic without rescaling.
///
/// Work is O(n), with O(1) auxiliary storage and no allocation. The ordinary
/// path traverses the inputs once; a NaN output can require a further scan to
/// select its payload. Inputs are borrowed immutably and may overlap.
///
/// The arithmetic contract and error derivation, including product underflow,
/// are in `docs/energy-reductions.md`.
///
/// # Errors
///
/// [`ReductionError::Shape`] if the input lengths differ, before evaluation.
///
/// ```
/// use morphiq_numerics::reduce::distance_energy;
/// let energy = distance_energy(&[4.0, 6.0], &[1.0, 2.0]).unwrap();
/// assert_eq!(energy.squared_distance, 25.0);
/// assert_eq!(energy.reference_energy, 5.0);
/// ```
pub fn distance_energy(x: &[f64], y: &[f64]) -> Result<EnergyPair, ReductionError> {
    if x.len() != y.len() {
        return Err(ReductionError::Shape);
    }
    let pair = distance_energy_scalar(x, y);
    Ok(EnergyPair {
        squared_distance: defined(pair.squared_distance, x, y),
        reference_energy: defined(pair.reference_energy, y, &[]),
    })
}

fn distance_energy_scalar(x: &[f64], y: &[f64]) -> EnergyPair {
    let Some((&x0, &y0)) = x.first().zip(y.first()) else {
        return EnergyPair {
            squared_distance: 0.0,
            reference_energy: 0.0,
        };
    };
    let difference = x0 - y0;
    let mut distance = difference * difference;
    let mut energy = y0 * y0;
    for (&xi, &yi) in x[1..].iter().zip(&y[1..]) {
        let difference = xi - yi;
        distance += difference * difference;
        energy += yi * yi;
    }
    EnergyPair {
        squared_distance: distance,
        reference_energy: energy,
    }
}

/// Sum of squared complex magnitudes over `[real, imaginary]` component pairs.
///
/// Each term is `(re * re) + (im * im)`, with both products and the addition
/// rounded separately. Start with the first term and add the remaining terms
/// left to right, without fused multiply-add. This is not the reduction order
/// of a sum of squares over flattened components. Empty input returns `+0`.
///
/// A NaN result is the first input NaN in iteration order (`real` before
/// `imaginary`), unchanged, or the canonical quiet NaN if none was supplied.
/// Infinities, overflow and underflow follow the specified arithmetic without
/// rescaling. The arithmetic contract and error derivation are in
/// `docs/energy-reductions.md`.
///
/// Consume the iterator once, to its first `None`, without relying on its size
/// hint or replaying it. The kernel takes O(n) work and O(1) auxiliary storage
/// and allocates nothing; the caller's iterator can have its own costs/effects.
/// The contract concerns the pairs it yields, not its underlying storage.
/// A caller adapting two separate component slices must validate their lengths
/// before zipping them; this API accepts already-paired components.
///
/// No complex dependency or memory-layout guarantee is needed:
///
/// ```
/// use morphiq_numerics::reduce::complex_energy;
/// struct Sample { real: f64, imaginary: f64 }
/// let samples = [Sample { real: 3.0, imaginary: 4.0 }];
/// assert_eq!(
///     complex_energy(samples.iter().map(|z| [z.real, z.imaginary])),
///     25.0,
/// );
/// assert_eq!(complex_energy([[3.0, 4.0], [5.0, 12.0]]), 194.0);
/// ```
#[must_use]
pub fn complex_energy(pairs: impl IntoIterator<Item = [f64; 2]>) -> f64 {
    #[cfg(feature = "simd")]
    {
        lanes::complex_energy(pairs.into_iter())
    }
    #[cfg(not(feature = "simd"))]
    {
        complex_energy_scalar(pairs.into_iter())
    }
}

#[cfg(any(test, not(feature = "simd")))]
fn complex_energy_scalar(pairs: impl Iterator<Item = [f64; 2]>) -> f64 {
    let mut pairs = pairs.into_iter();
    let Some(first) = pairs.next() else {
        return 0.0;
    };
    // An arbitrary iterator is not replayable, even if it implements Clone.
    // The original components retain their bits even if a term quiets a NaN.
    let mut first_nan = None;
    let mut term = |[re, im]: [f64; 2]| {
        let value = re * re + im * im;
        if value.is_nan() {
            record_nan(&[re], &[im], &mut first_nan);
        }
        value
    };
    let mut total = term(first);
    for pair in pairs {
        total += term(pair);
    }
    if total.is_nan() {
        f64::from_bits(first_nan.unwrap_or(CANONICAL_NAN))
    } else {
        total
    }
}

#[cfg(any(test, not(feature = "simd")))]
#[cold]
// Keep payload comparisons out of finite loops in same-crate monomorphizations,
// too: `cold` alone still lets the compiler inline and speculate this work.
#[inline(never)]
fn record_nan(re: &[f64], im: &[f64], first_nan: &mut Option<u64>) {
    if first_nan.is_some() {
        return;
    }
    for (&re, &im) in re.iter().zip(im) {
        if re.is_nan() {
            *first_nan = Some(re.to_bits());
            return;
        }
        if im.is_nan() {
            *first_nan = Some(im.to_bits());
            return;
        }
    }
}
