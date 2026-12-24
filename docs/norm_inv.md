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

The interior magnitudes lie between `2^-54` and 39. Neither overflow nor
underflow of the result is possible. A slice must preserve every scalar
bit, reject mismatched lengths before writing and allocate nothing.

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
half-widths are dyadic. The fixed polynomials use degree 15 (fast)
or 19 (strong), no iteration, rejection or fallback. The strong path
retains the logarithm's low word and compensates the last four stages;
fast uses the bounded logarithm and ordinary binary64. No existing API
changes tier. A failed offline bound or cost check blocks qualification;
it is not permission to narrow the domain.

## Approximation and evaluation checks

The generator rounds the 512-bit construction to exact multiples of
`2^-256`. For each of the 159 polynomials it checks `P' > 0` and forms
`R = P'' + b P' - P (P')²` by rational convolution. On the unit interval
in magnitude, the sum of absolute coefficients bounds a polynomial; the
constant term minus the other magnitudes is a lower bound. The resulting
`sum(abs(R_i))/min(P')` is below `2^-66`. This checks the polynomial
itself, not whether the iteration that produced it stopped changing.

For `H = φ(P) P'/(-g')`, `(log H)' = R/P'`. The generator checks
`abs(H(0)-1) < 2^-100`, so `abs(H-1) < 2^-64`. The integration constant
matters:

* Centrally check `Q(P(0))` against `g(0)` to `2^-100` absolute, then
  integrate from zero. The probability discrepancy is at most
  `2^-100 + h abs(t) 2^-64`. In the median cell the constant error is
  exactly zero by oddness. The density exceeds `1/8` up to magnitude 1.2,
  so multiplying by eight bounds the root error there.
* In a log cell anchor at **+1**, checking relative error below `2^-66`.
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

With `u=2^-53`, `check_evaluation` sums coefficient conversion, omission
and arithmetic errors per monomial. Each 16-term block uses seven inner
pairs in the form `a+b*t`, 17 multiplies and 15 additions in
total, including `t²,t⁴`. Parallel groups avoid a serial chain of 15
multiply/add pairs. The first two coefficients still enter last. An upper
bound on the number of rounding factors multiplying term `i` is `2*i+1`
plus three for `i>=2`, counting a reused power with its multiplicity.
Subtract one where the outer addition is exactly zero plus the product.
The majorant uses `abs(hi_i)*((1+u)^n-1)` plus the exact representation
error. At the median factor out `t` before taking relative bounds.

The log-coordinate contribution uses the sum of absolute derivative
coefficients divided by `h`, times the [fast](fast_ln.md) or
[double-word](ln.md) logarithm error. The cell is chosen on the high
word; even if the exact coordinate lies across an edge, the displacement
in `t` is below `2^-45`. Extending a degree-19 majorant to that radius
costs a factor below `1+2^-40`. The rational checks give less than
`3.25u` (fast) or `u/1024` (strong) times a lower magnitude bound on the
unit cell. The latter is **before** the last four double-word stages and
rounding the high word. These checks do not amount to an extracted
IEEE proof of the complete kernels: in particular the double-word domain
hypotheses, its low-word propagation, branch transcription and final
rounding are not certified by the generator. No global correct-rounding
claim follows from any of the samples.

## Reproduction

`generators/norm_inv_reference.py` bisects `erfc` on the binary64 lattice
at 160 bits, then checks that both exact rounding midpoints bracket the
root at 320 bits. The fixture includes every lower probability binade,
cell-edge neighbours, both sides of the median and the upper endpoint,
and 53 central regression cases. It never asks the implementation to provide an
expected value. Both APIs preserve NaN bits and use the same endpoint
logic. Slices reduce each lane separately and vectorize the polynomial
including the compensated stages. The last singleton uses the scalar API.

```sh
python3 generators/norm_inv.py --check
python3 generators/norm_inv_reference.py --check
cargo test --locked -p morphiq-numerics-reference --test norm_inv --test determinism
cargo test --locked -p morphiq-numerics-reference --all-features --test norm_inv --test determinism
cargo run --locked --release --all-features -p morphiq-numerics-reference \
  --bin bench-norm-inv > target/quantile.csv
```

The benchmark measures the two public tiers, not a downstream implementation.
Use the same harness with a local consumer adapter for a replacement decision.
`map` measures independent scalar calls, `slice` includes dispatch and
remainders, and `chain` carries an opaque zero-masked dependency so each
tier sees the same probabilities. Samples exclude input generation and
allocation. The table payload is 159 × 26 binary64 words (33,072 bytes).
