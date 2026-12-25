# Normal quantile: numerical decision and derivation

## Contract and consumer purpose

For the **original binary64** probability `p`, the target is the unique
`x` with `Φ(x) = p`. Delta-to-strike inversion consumes this deviate, not
the result of a CDF round trip. Its conditioning near the median rules out
subtracting two rounded probabilities. Use the following **acceptance
budgets**, not a whole-domain correct-rounding claim. ULP counts here are
distances from the correctly rounded root, in representable steps.

| Region | Strong | Explicit fast | Rationale |
| --- | --- | --- | --- |
| `abs(p-1/2) <= 0.425` except the median | 1 ULP | 4 ULP | Preserve the consumer's central budget; near zero this is at most four local spacings, not a fixed absolute floor. |
| Other interior inputs, including subnormals | 1 ULP | 8 ULP | Respect the consumer's tail budget without ever rounding a small lower probability away. |
| `±0`, `1/2`, `1` | `-∞`, `+0`, `+∞` | same | Exact limits and canonical median |
| NaN; all other inputs including infinities | input bits; canonical quiet NaN | same | No platform NaN selection |

The interior magnitudes lie between `2^-54` and 39. The closest input
to the median differs by `2^-54`, the density is at most `1/2`, and
`Q(39) < φ(39)/39 < 2^-1074`. Neither overflow nor underflow of the
result is possible. For `|x| < 1/16`, the absolute budgets against the
rounded root are therefore at most `2^-56` (strong) and `2^-54` (fast),
including a crossing of `1/16`. For `|x| >= 1`, the step metric scales
with the result instead. The two modules `normal` and `fast::normal` each
expose `norm_inv(p: f64) -> f64` and `norm_inv_slice(p: &[f64], out: &mut
[f64])`. Slices preserve scalar bits, panic before writing on mismatched
lengths and allocate nothing.

## Cost and selection

Compare the two contracts separately on native AArch64 and x86-64-v3 or
later. The fast replacement must not exceed the existing scalar AS241
consumer's median dependent latency or independent cost per value, nor
its scalar-map cost per value on batches. That comparator is diagnostic
where its accuracy differs. Report strong cost separately; compare against
the best available implementation meeting the same accuracy. No speed
claim without a matched comparator. Use identical words, warmed alternating
pairs (at least 15), median and interquartile range by cell; an IQR wider
than 5% of the median is inconclusive. Require every comparable cell to pass.
Separate uniform, central, log-tail, subnormal and mixed inputs, lengths
1, 7, 16, 257 and 4096, and derivative consumer work. Retain failures.
Stop on a numerical miss or a stable cost miss; do not tune the bounds
against observed maxima. Cross-host identity, the proof audit and native
timings are separate requirements.

## Reduction and work limit

The dependent central path is the cost constraint. A 16-term block
followed by four double-word stages serializes the final operations.
Instead, separate the linear term from a parallel degree-11 evaluation
and compensate that term only in the strong tier. The projection and
evaluation errors must fit the same budgets, including at cell edges.

Use the symmetry and tail conditioning of M. J. Wichura, *Algorithm AS 241:
The Percentage Points of the Normal Distribution*, Applied Statistics
37(3), 1988, **not** its code or coefficients. Let `q=min(p,1-p)`;
the subtraction on the upper half is exact by Sterbenz. Below `1/8` use
`y=-ln(q)`; otherwise work directly in `q`. The last central cell is
anchored at the median, so even its smallest nonzero input retains all bits.

Let `P(t)` approximate the nonnegative magnitude, `Q(x)=Φ(-x)`, and
`g(t)=q0-h*t` or `exp(-y0-h*t)`, with `|t| <= 1`. From `Q(P)=g`:

```
P(0) = Q^-1(g(0))
P'(0) = -g'(0)/φ(P(0))
P'' = P (P')² - b P'        b = 0 centrally, h in the log tail
```

This gives all Taylor coefficients by convolution, without differencing
nearby calls to an inverse. `generators/norm_inv.py` owns the table.
Use 1/64-wide central probability cells (the median covers the final
1/32) and 16 equal cells per log binade starting at 2. Midpoints and
half-widths are dyadic. The reference polynomial has degree 19. Both
runtime polynomials have degree 11, with no iteration or fallback.
The strong path retains the logarithm's low word and compensates the
linear term; fast uses the bounded logarithm and ordinary binary64. No existing API
changes tier. A failed offline bound or cost check blocks qualification;
it is not permission to narrow the domain.

For `1/8 <= q < 1/2`, `floor(64q)-8` selects a cell, clamped at 22.
Rust and the Coq model count those intervals from the probability word.
Subtracting `0x3fc0` from its high 16 bits gives a bin number from 0 to
31. Bins 0–15 span 1/128 each, so pairs of bins select cells 0–7.
Bins 16–31 span 1/64 each, so subtract eight and cap at 22.
`quantile_center_bins` proves that adding the excess over 16 before
halving gives the same capped index across both binades. The 33-entry
pointer table resolves this at compile time. Bins 30 and 31 select cell
22, as does bin 32 for the exact median. The extra lookup table costs 264
bytes on a 64-bit host. Each 128-byte cell starts on a 64-byte boundary.

The inclusive word interval from 1/8 through 7/8 selects this central
path. Comparing `p` with the rounded complement selects the same half as
comparing with 1/2. Below the median the complement is at least 1/2,
and above it subtraction is exact by Sterbenz. At the median the last
cell has `mid = 0.5`, so `t = +0`. Its constant and low constant are both
positive zero and both evaluation trees return positive zero. For an
interior input the sign bit of the wrapping word difference between
`p` and `0.5` is one exactly when `p < 0.5`, since both words lie below
`2^63`. XOR implements the final reflection. In a packet, exceptional
lanes use the median placeholder and their special results are restored
only if the packet contains an exception.

In a log binade `[2^e,2^(e+1))`
the high word's exponent and four leading fraction bits give
`16(e-1)+j`, `0 <= j < 16`. The last binade uses only indices 0 through 7:
`ln(8) > 2` and `1074 ln(2) < 745` with room for either log error.
The center differences and high log differences are exact by Sterbenz,
the scale a power of two. For central cells the coordinate grid is at
least `2^-55 * 128`, except the median's `2^-54 * 32`. Log bins have
grid `2^(e-52) / 2^(e-5)`. Thus `2^-49 <= |t| <= 1` for nonzero
high coordinates. A zero high coordinate need not have a zero low word.

## Approximation and evaluation checks

The generator rounds the 512-bit construction to exact multiples of
`2^-256`. For each of the 159 polynomials it checks `P' > 0` and forms
`R = P'' + b P' - P (P')²` by rational convolution. On `|t| <= r`
the sum of absolute coefficients weighted by `r^i` bounds a polynomial; the
constant term minus the other magnitudes is a lower bound. The resulting
`sum(abs(R_i) r^i)/min(P')` is below `2^-66`. Use `r=1` centrally and
`1+2^-45` in log cells to cover either side of a rounded index switch.
This checks the polynomial
itself, not whether the iteration that produced it stopped changing.

For `H = φ(P) P'/(-g')`, `(log H)' = R/P'`. The generator checks
`abs(H(0)-1) < 2^-100`, so `abs(H-1) < 2^-64`. The integration constant
matters:

* Centrally check `Q(P(0))` against `g(0)` to `2^-100` absolute, then
  integrate from zero. The probability discrepancy is at most
  `2^-100 + h abs(t) 2^-64`. In the median cell the constant error is
  exactly zero by oddness. The density exceeds `1/8` up to magnitude 1.2,
  so multiplying by eight bounds the root error there.
* In a log cell anchor at **+r**, checking relative error below `2^-66`.
  Integrating backwards bounds the relative probability discrepancy by
  `2^-64`: both the anchor and the integral multiply nonnegative parts
  of `g(t)`. A midpoint anchor alone would amplify its absolute error in
  the right tail. The normal hazard exceeds `x` for `x>0` by integrating
  `s φ(s)/x` from `x` to infinity. Here both roots exceed one, so the
  root discrepancy is below `2^-63`.

For the anchors, interval arithmetic (320 bits) uses the integrated
alternating exponential series below 4. Above it use Laplace's continued
fraction `Q(x)/φ(x) = 1/(x + 1/(x + 2/(x + …)))` (DLMF §7.9).
The omitted positive remainder lies in `[0,257/x]`. Neither check
depends on Newton's initial estimate. The checks use the pinned mpmath
interval implementation, not a proof of that tool.

### Projection, evaluation and final rounding

Use `t=cos θ` and the binomial expansion of `cos^i θ` to change from
powers to Chebyshev coefficients exactly. Drop orders above 11 and
convert back with `T_(n+1)=2tT_n-T_(n-1)`. Re-expand the **difference**
between the rational degree-19 polynomial and the stored dyadics in that
basis. Its absolute coefficient sum bounds the total projection and
conversion error at the actual high coordinate (`|t| <= 1`).
At the median divide by `|t|` throughout: all even coefficients vanish,
and for odd `i`, `|T_i(t)| <= i |t|` by the sine multiple-angle identity.
This handles the closest neighbours without an absolute tolerance.

With `u=2^-53`, the shared evaluation is

```
pair(i) = c_i + t*c_(i+1)
four(i) = pair(i) + t²*pair(i+2)
rest = t²*pair(2) + t⁴*(four(4) + t⁴*four(8))
fast = RN(pair(0) + rest)
```

Each operation rounds separately. Fast uses 13 multiplies and 11 adds,
including the two shared powers. Before final rounding, term `i` passes
through at most `[1,2,4,5,8,9,10,11,12,13,14,15][i]` roundings,
counting each shared power with multiplicity. The first two depths drop
by one at the median, where adding zero is exact. The resulting bound
is `sum(abs(c_i) ((1+u)^depth_i-1))`.

Strong uses `TwoProd(t,c1)` and `TwoSum(c0,product)`; the high word
`s` plus the two errors is exactly `c0+t*c1`. Here `1/64 <= c1 <= 1`,
so the nonzero product is at least `2^-55`, far inside the proved domain.
The two residuals have total magnitude at most `4u (|c0|+|c1|)`.
With stored low words `l0,l1`, add
`(l0 + (t*l1 + t_low*c1)) + (product_error + sum_error)` to `rest`,
then round the sum with `s`. Allow six rounding factors on the correction
terms (including the addition to `rest`), one more on `rest` than for
fast. All coefficients are at most 64 in magnitude. Since `|t| <= 1`,
no partial sum can overflow. Under gradual underflow each operation
additionally costs at most `2^-1075` absolute. Even propagating these
terms with a factor 128 per level over 16 levels and 64 operations and
dividing by the smallest `|t|` costs less than `2^-900`.

Write `S = (mid+h)(1+4u)/h` in the log cells. The [fast](fast_ln.md)
log error contributes at most `(u S + 2^-65/h) max |P'|`. For the
[strong](ln.md) logarithm, the normalized low word has magnitude at most
`u S` in scaled coordinates and `|t_exact-t| <= 2u S < 2^-45`. The
`t_low*c1` term recovers its linear contribution. Charge `2^-64 S |a1|`
for the error of the unrounded expansion, `2u S` times the derivative
bound on `P-c1*t` for the remaining variation, and `12u² S |c1|` for
the rounded correction. The derivative bounds use the enlarged radius.

`check_evaluation` checks the summed pre-final errors against a lower
bound for the root magnitude (polynomial lower bound less root error).
The budgets are `u/2` relative for strong and `15u/4` for fast.
`QuantileRounding.v` proves these imply at most one and four binary64
steps respectively, including crossings of powers of two. Reflection
preserves distances. Neither API claims correct rounding.

### Machine-checked composition

[`QuantileEntry.quantile_entry_ok`](../formal/normal/QuantileEntry.v)
takes a tier and any interior binary64 probability word. It proves a
finite result, existence and uniqueness of the root of `normal_cdf` at
the original input, and the representable-step bound after reflection.
The strong result is within one step and the fast result within four
throughout the interior. The public fast tail budget remains eight.
[`Quantile.v`](../formal/normal/Quantile.v) also covers the endpoints,
median, NaN payloads and out-of-domain words.

The proof uses the following checks in addition to the generator's
interval and rational checks.

1. [Index bounds](../formal/normal/QuantileIndex.v) decode the two
   interval ends, midpoint and scale of every row. The
   [reduction](../formal/normal/QuantileReduction.v) applies Sterbenz
   and proves exact scaling. A nonzero difference is at least the
   relative gap at the larger operand, and `mid/h >= 16`. The
   [logarithm proof](../formal/normal/QuantileLog.v) uses
   `fast_ln_public_ok` and `lf_ln_fast_value_ok` through the least
   subnormal. The [coordinate proof](../formal/normal/QuantileShift.v)
   allows the true log coordinate to differ from the high coordinate
   by up to `130u`, inside the enlarged radius. It includes rounding
   the scaled low word.
2. [Polynomial replay](../formal/normal/QuantilePolynomial.v) checks
   the degree-19 witnesses by integer convolution at denominator
   `2^768`. It proves both derivatives, a positive derivative floor and
   the residual inequality. For every row the
   [anchor proofs](../formal/normal/QuantileAnchors.v) bound the initial
   density ratio and the survival integration constant. CoqInterval
   evaluates the [integrated Gaussian series](../formal/normal/QuantileGaussian.v)
   with its analytic remainder below 10. At and above 10 the proof
   uses the first 40 terms of the normalized Mills expansion with the
   signed next-term enclosure from `tail_integral_asymptotic`. The
   generator selects the series length and working precision only.
3. The [projection checker](../formal/normal/QuantileProjection.v)
   subtracts the decoded runtime polynomial from the witness. At the
   median it first factors out `t`. It writes the difference as
   `A(t²) + t B(t²)` and changes variable to `2t²-1`. The sum of the
   transformed coefficient magnitudes bounds the error independently
   of the Chebyshev construction. Let `L = 0.99 (c0-c1)` except at the
   median where `L = 0.99 c1`, and let `d = 1` except at the median
   where `d = |t|`. The projected errors are at most `0.1u d L`
   (strong) and `0.9u d L` (fast). The [range checks](../formal/normal/QuantileRange.v)
   also bound the variation of `P-c1*t` on the enlarged log domain.
4. The [IEEE proof](../formal/normal/QuantileIEEE.v) tracks actual
   and ideal magnitudes and absolute error at each operation. It
   includes half a least subnormal in each rounding bound and checks
   finiteness before applying the binary64 rounding lemmas. The
   [table checks](../formal/normal/QuantileCells.v) bound the remainder
   error by `0.02u d L` and the strong pre-final evaluation error by
   `0.03u d L`. The [composition](../formal/normal/QuantileCompose.v)
   adds projection, argument and root errors before applying the
   [rounding lemmas](../formal/normal/QuantileRounding.v).
   [Negative controls](../formal/normal/QuantileNegative.v) reject a
   missing median correction, a perturbed tail coefficient and a
   one-word shift of a log-cell boundary.

The theorem is about the source-bound IEEE transcription. The extracted
entry is compared bit for bit with Rust. Scalar and SIMD tests check
matching lane results, including mixed packets and remainders. Those
comparisons cover their corpora and do not constitute a proof of the
compiler or the SIMD machine code.

## Reproduction

`generators/norm_inv_reference.py` bisects `erfc` on the binary64 lattice
at 160 bits, then checks that both exact rounding midpoints bracket the
root at 320 bits. The fixture includes every lower probability binade,
cell-edge neighbours, both sides of the median and the upper endpoint,
53 central regression cases and 12 midpoint-sensitive inputs. It never asks the implementation to provide an
expected value. Both APIs preserve NaN bits and use the same endpoint
logic. Slices reduce each lane separately and vectorize the polynomial
including the compensated stages. The last singleton uses the scalar API.

```sh
python3 generators/norm_inv.py --check
python3 generators/norm_inv_reference.py --check
python3 -m unittest scripts.test_quantile_certificate
cargo test --locked -p morphiq-numerics-reference --test norm_inv --test determinism
cargo test --locked -p morphiq-numerics-reference --all-features --test norm_inv --test determinism
cargo run --locked --release --all-features -p morphiq-numerics-reference \
  --bin bench-norm-inv > target/quantile.csv
cargo run --locked --release --all-features -p morphiq-numerics-reference \
  --bin bench-norm-inv -- --sweep > target/quantile.bin
# Test-only gmpy2 2.3.2 with MPFR 4.2.2:
python3 scripts/bench_fast/quantile_roots.py < target/quantile.bin
python3 scripts/bench_fast/quantile.py "$RISK" target/quantile-comparison
```

The benchmark measures the two public tiers. The optional comparison
script links the pinned consumer locally as a black-box third entry.
`map` measures independent scalar calls, `slice` includes dispatch and
remainders, and `chain` carries an opaque zero-masked dependency so each
tier sees the same probabilities. Each sample repeats the entire input
slice until it has processed at least 2,097,152 values. Samples exclude
input generation and allocation. The table payload is 159 × 16 binary64
words (20,352 bytes).
