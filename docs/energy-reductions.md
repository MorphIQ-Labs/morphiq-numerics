# Ordered squared-energy reductions

`reduce::distance_energy(x, y)` returns the squared distance from `x` to `y`
and the squared energy of `y`. `reduce::complex_energy` returns the sum of
squared magnitudes of a sequence of `[real, imaginary]` binary64 pairs.
These are mathematical reductions, not normalized errors, scaled norms,
convergence criteria or guarantees about a consuming algorithm.

## Arithmetic and storage

Write `RN` for binary64 round-to-nearest, ties-to-even. For the paired
reduction, form

```text
d[i] = RN(x[i] - y[i])
q[i] = RN(d[i] * d[i])
r[i] = RN(y[i] * y[i])
```

Each accumulator starts at its first term and adds later terms left to
right. Empty input returns two positive zeros. Unequal lengths return
`ReductionError::Shape` before evaluation. Reference energy is
`sum_squares(y)` bit for bit.

For complex energy, form

```text
t[i] = RN(RN(re[i] * re[i]) + RN(im[i] * im[i]))
```

Start with `t[0]` and add later terms left to right; empty input returns
positive zero. Pairing before accumulation differs from a sum of squares
over flattened components. Neither operation uses fused multiply-add,
compensation, a parallel tree, rescaling or an arithmetic fallback.

The paired reduction immutably borrows two slices, which may overlap.
It makes one ordinary traversal; selecting a NaN payload can require
further O(n) scans. Complex energy consumes an `IntoIterator` of component
pairs once, to its first `None`, without trusting a size hint or replaying
the iterator. Both kernels use O(n) work, O(1) auxiliary storage and no heap
allocation. Costs and side effects of a caller-supplied iterator are not
kernel guarantees.

With `simd`, the architecture crate forms complex terms in fixed-size packets
on the selected backend. The accumulator still visits every logical term
left to right; packet width is not a reduction tree. The complex route
stages at most one packet of original components so a signaling NaN's
payload remains available without replaying the producer. Partial packets
use zero padding only for term formation; padded terms are not accumulated.
Full packets use a statically sized path. Encountering `None` processes any
active partial packet and returns immediately, rather than rejoining the full
packet loop or asking the producer for another item.
The paired slice route uses one fused scalar loop, irrespective of features;
the compiler may vectorize independent operations without reassociation.

An iterator adapter such as `values.iter().map(|z| [z.re, z.im])` does not
require a dependency on the caller's complex type or a memory-layout cast.
The caller owns validation when constructing pairs from separate component
slices or a flat interleaved buffer. The API accepts already-paired data,
not two slices that it silently truncates with `zip`.

## Special values

Infinities, overflow and underflow follow the specified arithmetic.
All-zero squared-energy results are positive zero.

A NaN distance is the first original input NaN, in index order with `x`
before `y`, unchanged. Reference energy considers only `y`. Complex energy
considers iteration order, then real before imaginary. Original signaling
NaN bits are retained. If no relevant input is NaN, an arithmetic-created
NaN is canonical `0x7ff8000000000000`. An earlier arithmetic-created NaN
does not take precedence over a later first input NaN.

The complex iterator route retains the first NaN's bits during its sole
traversal. Even a cloneable iterator need not reproduce its earlier values.
Without `simd`, payload selection uses a cold helper called only for a NaN
term. The helper remains out of line in same-crate monomorphizations as well
as downstream callers, keeping payload comparisons off the finite path.
The SIMD path tests the packet's terms for NaNs and scans only its
active original components when a first payload is still needed. Neither
path replaces an already retained payload, skips subsequent input consumption,
or replays the producer.
Each field of `EnergyPair` has its own semantics: an infinite or NaN distance
does not contaminate finite reference energy, or vice versa.

## Error derivation

Let `u = 2^-53`, `eta = 2^-1074`, `lambda = eta/2`, and
`gamma_k = k*u/(1-k*u)`. Here `lambda` is an exact real constant in the
analysis, not a binary64 literal. For `n >= 1`, finite input, finite output
of the respective reduction, and `(n+2)*u < 1`, the derived budgets are:

| Exact target | Absolute arithmetic error |
| --- | --- |
| `D = Σ(x[i]-y[i])²` | `gamma_(n+2)*D + (1+gamma_(n-1))*n*lambda` |
| `E = Σy[i]²` | `gamma_n*E + (1+gamma_(n-1))*n*lambda` |
| `C = Σ(re[i]²+im[i]²)` | `gamma_(n+1)*C + (1+gamma_n)*n*eta` |

Each finite-output hypothesis is independent. Empty outputs are exact.
There is no relative-error guarantee when product underflow dominates.
In particular, `x=2^-538, y=0` has positive exact squared distance while
its rounded square is zero.

The analysis uses ordinary round-to-nearest error and ordered summation,
not the compensated Dot2 theorem. The summation source and notation are
Ogita, Rump and Oishi, “Accurate sum and dot product”, *SIAM J. Sci.
Comput.* 26(6), 1955–1988, 2005, §2, as recorded in [reduce.md](reduce.md).

1. A finite binary64 sum or difference has relative error at most `u`,
   including subnormal results, since sufficiently small sums/differences
   of binary64 operands are exact. A finite rounded product has error
   at most `u*|exact product| + lambda`.
2. Set `alpha=1+u`. Squaring a rounded difference incurs the subtraction
   error twice, then product rounding. Thus each squared-distance term
   has error at most `(alpha³-1)*(x-y)² + lambda` and magnitude at most
   `alpha³*(x-y)² + lambda`.
3. Ordered summation of `n` nonnegative binary64 terms has error at most
   `gamma_(n-1)` times their total. Combine term and summation errors,
   using `(1+gamma_k)*alpha^j <= 1+gamma_(k+j)` on its stated domain.
   This gives the distance budget. With one product rounding rather
   than three rounding factors, the same argument gives reference energy.
4. A complex term contains two rounded squares and one rounded addition.
   Its error is at most `(alpha²-1)*(re²+im²) + 2*alpha*lambda`.
   Combining the term errors with ordered summation gives the complex
   budget; `alpha*(1+gamma_(n-1)) <= 1+gamma_n` bounds the additive part.

Nonnegative terms ensure that a finite final result cannot hide an earlier
infinity or NaN. Their formation similarly cannot turn an overflowing
subtraction or multiplication back into a finite squared-energy term.
This argument is per output, not a condition on the whole `EnergyPair`.

## Evidence boundary

The implementation and exact-integer tests are in
`crates/morphiq-numerics/src/reduce/energy.rs` and
`crates/reference/tests/energy_reductions.rs`. The tests decide the
inequalities with positive denominators cleared, using exact targets
computed from the original binary64 operands. They also check operation
order, NaN bits, shape errors and non-replayable input adapters.

`formal/binary64/Energy.v` proves the three budgets for its binary64
transcription, the first-input-NaN rules, canonical arithmetic-created NaNs,
reference-energy identity and empty outputs. Its arithmetic lemmas reuse
the ordered-sum theorem in `Reduce.v` and Flocq's round-to-nearest model.
`formal/audit/Audit.v` audits the theorems' assumptions. The extraction and
public cross-check corpus compare the model with Rust, including NaN bits.
Source bindings attach these artifacts to the implementation and derivation.

The lane tests force each available backend against the scalar arithmetic;
the determinism digest appends an `ordered_energies` section without changing
earlier streams or inputs. These are implementation-correspondence and
execution checks, not proofs of the compiler or processor. No correct-rounding,
SIMD speedup or consumer convergence claim follows from these artifacts.
