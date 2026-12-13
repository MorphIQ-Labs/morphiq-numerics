# The bivariate normal distribution function

`bivariate_normal::bivariate_norm_cdf(x, y, rho)` is `P(X <= x, Y <= y)` for a
standard normal pair with correlation `rho`. `BivariateNormal::new(rho)`
builds the part of the work that depends on `rho` alone, and its `cdf` and
`cdf_bounded` evaluate repeatedly at that correlation. This is the first slice
of issue #38. It states what it proves and what it only measures, and it lists
what remains; nothing below claims more than the checks named here establish.

## 1. Status

| Item | State |
| --- | --- |
| Public scalar API, domains, special values, refusals (section 2) | done |
| Genz (2004) low-correlation quadrature and the high-correlation panel scheme (section 3) | done |
| Per-correlation evaluator, no allocation, bit-identical to the one-shot function | done |
| Absolute bound per correlation: `2.07e-16` to `3.72e-16` for `|rho| < 0.925`, `2.708e-16` (`rho > 0`) and `3.333e-16` (`rho < 0`) for `0.925 <= |rho| < 1` | **proved** (section 6) |
| Independent MPFR/mpmath reference, two precisions, second route (section 7) | done |
| Generator for the quadrature rules, replayed by `check_generators.sh` | done |
| Correctly rounded `asin` (#41) | done: the table's angle is `elementary::asin(rho)` (section 5) |
| Relative accuracy of small probabilities (MorphIQ Risk's tail construction) | not ported: refused instead (section 8) |
| ARM NEON, SSE2, AVX2+FMA and AVX-512F lanes returning the scalar bits, with slice and paired entry points (section 12) | done for the low-correlation quadrature: bit equality, digest and mutation witnesses (section 12); AVX2 and AVX-512F not yet run here (CI) |
| Coq proof of the error budget | **proved** for both branches (`formal/bivariate/`), from the named hypotheses of section 6 |
| The kernel the proofs describe | the scalar kernel is transcribed over the proved binary64 operations (`formal/bivariate/BvnKernel.v`), **extracted and compared bit for bit** with this code on 14 134 cases, and its operations are proved equal to the proofs' rounding model (section 6.5); the hypotheses that remain are listed there |
| Same-host scalar and batch timings against the MorphIQ Risk baseline | **not measured in this change**: timings belong to the performance epic #149 (native x86 #216, hardware-sqrt #217), and the repository has no bivariate benchmark binary yet; the machine-independent work per call is counted in section 9 |

## 2. Specification

* **Domain.** `x`, `y` in the extended reals; `rho` in `[-1, 1]`.
* **Value.** The exact probability, within `absolute_error_bound(rho)` (at most
  `ABSOLUTE_ERROR_BOUND = 3.721e-16`, section 6). This is not a correctly rounded
  function: the library's correct-rounding standard (`AGENTS.md`) is claimed only
  for results that carry it, and this one publishes a bound instead, as the issue
  requires. No relative bound is published.
* **Special values.** A NaN argument or a NaN or out-of-range (`|rho| > 1`)
  correlation gives NaN, with a NaN error from the bounded forms. `x = -inf` or
  `y = -inf` gives exactly `+0`; `y = +inf` gives `Phi(x)` and both `+inf`
  give 1. Beyond `|x| = 39` the standard normal CDF is exactly 0 or 1 in
  binary64 (`Phi(-39)` is about `1.4e-333`), so a threshold at or below `-39`
  gives `+0` and one at or above `39` gives `Phi` of the other; this also
  keeps the quadratures from forming `inf * 0`.
* **Exact degenerate correlations.** `rho = 1`: `Phi(min(x, y))`. `rho = -1`:
  `max(0, Phi(lo) - Phi(-hi))`, which is `max(0, Phi(lo) + Phi(hi) - 1)` written
  so a small result keeps its digits. `|rho| < 2^-52`: `Phi(x) Phi(y)`. A
  correlation one unit in the last place inside `+-1` is *not* snapped to the
  endpoint: the pair still smooths over `sqrt(1 - rho^2) = 1.5e-8`, and
  snapping would miss results near `x = y` by about `1e-9`.
* **Signed zero.** The result is a probability and is never `-0`: both
  quadratures end in a clamp that returns `+0` for any value at or below zero,
  and the closed forms are a `norm_cdf` value, a product of two, or a maximum
  with `+0`, where `norm_cdf` never returns `-0`
  (`BvnSpecials.public_never_negative_zero`).
* **Symmetry** in `(x, y)` is structural: the arguments are ordered before any
  arithmetic, so swapped arguments run identical operations and return
  identical bits.
* **Construction.** `BivariateNormal::new(rho)` is fallible: it returns
  `Err(InvalidCorrelation)` for NaN or `|rho| > 1`, so a table can never be
  built for a correlation it cannot serve. It holds three arrays of 24 `f64`
  and a few scalars (about 600 bytes), copies freely, never allocates, and
  builds in `n` `sin` evaluations plus one `asin` for the `n`-node rule of
  the low-correlation regime and in no work otherwise. The one-shot functions
  are the evaluator behind a freshly built table, so the two are the same
  arithmetic by construction.

## 3. Algorithm

Plackett's identity,

    d/d rho P(X <= x, Y <= y; rho) = phi2(x, y; rho),

with the substitution `rho = sin t` gives Genz's angular form

    P = Phi(x) Phi(y)
        + 1/(2 pi) int_0^{asin rho} exp(-(x^2 + y^2 - 2 x y sin t) / (2 cos^2 t)) dt.

The integrand is smooth and bounded by 1 on `[0, asin rho]`: its only
singularities are the essential ones at `t = +-pi/2`, which the angular
substitution moves out of reach of the interval for `|rho| < 1`, where the
`rho` form has a branch point at `rho = 1` close enough to slow a fixed rule.
The sum is `asin(rho)/(4 pi)` times the weighted sum of the integrand over the
rule's nodes, which come in `+-` pairs about the interval's centre and are
summed in node order as a double-word (`two_sum` of each term, the
low parts added in order), which rounds once rather than once per node.

Two regimes (Genz 2004 for the split and the low branch; MorphIQ Risk at commit
`72db248c` for the structure):

* **Low correlation, `|rho| < 0.925`.** The Gauss-Legendre sum above. The
  rule has 4 to 24 nodes depending on `|rho|` (section 4).
* **High correlation, `0.925 <= |rho| < 1`.** Plackett's integral in
  `s = sqrt(1 - rho^2)`, whose small size narrows the integrand: graded
  Gauss-Legendre panels (16 nodes above `s = 0.095`, 15 below) integrate the
  integrand directly, with a double-word sum of the node terms, and below
  `s = 0.003` Genz's closed-form moments replace the last panel. This is not
  Genz's `BVND` series: MorphIQ Risk's transcription of that series (20 nodes
  and a Taylor-corrected subtraction) was `2.58e-16` from the exact value at
  `(-0.21101192279835226, -0.0014549743776884816, 0.925)` against a published
  `2.5e-16`, because the series' integrand is flat at zero with an essential
  singularity there, so no quadrature rule has a proved remainder for it.
  The kernel and its proof are in `docs/bivariate_normal_high.md`.

The split at `0.925` is Genz's. MorphIQ Risk measured the reflection residual of
the low branch at `1.11e-16` through `|rho| = 0.95` and `1.2e-13` at `0.97`;
the high branch is proved up to `|rho| < 1`, so the split's margin is the
low branch's, about `0.025`, on the side that matters.

## 4. Domain splits and quadrature orders

The nodes and weights are generated (`generators/bivariate_normal_nodes.py`):
the roots of the Legendre polynomial `P_n` to 120 digits by Newton's method,
rounded once to nearest-even binary64, with the root residual and the weight
sum checked at generation time. The generator is replayed by
`scripts/check_generators.sh`.

The rule order is the smallest whose *proved* truncation bound is at or below
`2e-17`, one fifth of the published absolute bound, and that has at least as many
nodes as the canonical Genz implementation uses at the same correlation (6 below
0.3, 12 below 0.75, 20 from 0.75): the relative accuracy of a small probability in
the tails follows the node count, and measured against an exact reference the
shorter rules (4 nodes up to 0.055, 10 up to 0.54, 16 up to 0.81) lost to
QuantLib's `BivariateCumulativeNormalDistributionWe04DP` by up to six orders of
magnitude in relative error at thresholds near -8 to -10, with no gain in the
proved absolute bound. The proof is a
Bernstein-ellipse estimate of the Gauss-Legendre remainder, with one
certificate per rule that covers every `|rho|` up to its limit, either sign and
every pair of thresholds (`docs/bivariate_normal_truncation.md`: the derivation,
the classical theorems it assumes, and what is machine-checked in
`formal/bivariate/`). The limits are

| `|rho|` below | 0.20 | 0.29 | 0.66 | 0.75 | 0.89 | 0.925 |
| --- | --- | --- | --- | --- | --- | --- |
| nodes | 6 | 8 | 12 | 14 | 20 | 24 |

A rule serves the correlations below its limit, which its certificate covers
(the 8-node rule's certificate closes to 0.38 and is used below 0.29, where the
12-node band starts; the others close at the limit shown, with the bound divided
by `2 pi` between `1.2e-17` and `1.6e-17`). The 4-, 10- and 16-node rules are not stored. The test
`results_are_continuous_across_every_rule_limit` walks every limit at adjacent
doubles, and the reference fixture has rows on both sides of each.

The estimate is not tight: the truncation measured in exact arithmetic (mpmath,
40 digits, 24 thresholds per correlation) is three to four times smaller than
the proved bound at the limits, so the rules are somewhat longer than the
measurement alone would need. The proof's assumptions, the exact Gauss-Legendre
nodes and weights among them, are listed in the truncation document.

## 5. `asin` of the correlation

The low regime needs `asin(rho)` for `0 < |rho| < 0.925`, an angle up to 1.18.
It is `elementary::asin(rho)`, which is correctly rounded (`docs/asin.md`): the
computed angle is within half an ulp of `asin(rho)`, at most `1.1e-16` at the
top of the range, and the function is odd, so a negative correlation's angle is
exactly the negation of the positive one's. Its effect on the result is that
error times the integrand at the interval end over `2 pi`, at most
`1.1e-16 * 1 / 6.28 = 1.8e-17`. The test
`angular_range_is_the_correctly_rounded_asin` checks the table's angle is
`asin(rho)` bit for bit and odd in `rho`.

## 6. Error budget

The low-correlation result is `Phi(x) Phi(y) + sum_i kw_i exp(-(d p_i + m q_i))`
with `kw_i = w_i asr / (4 pi)` the folded weights and `d p_i + m q_i` the node
exponent as a sum of two non-negative terms (section 3). `docs/bivariate_normal_budget.md`
derives the bound of this operation sequence and `formal/bivariate/` checks it.
The terms:

| Term | Bound | Status |
| --- | --- | --- |
| Quadrature truncation | `<= 2e-17` (section 4) | **proved**: Bernstein ellipse, certificates in `formal/bivariate/`, with the classical theorems the truncation document lists |
| `asin`, the node angles and their `sin` | folded into the per-node constants of the budget | **proved** (`BvnLow.v`, `BvnNode.v`), from the functions' documented contracts |
| Node exponent, `exp`, weight product | per-node constant `<= 6.2e-16` relative on the term, times the correction `<= 0.19` | **proved** (`BvnArg.v`, `BvnQuadG.v`, `BvnLowRule.v`) |
| Double-word sum, one rounding | `O(n^2 u^2)` relative, however many nodes | **proved** (`BvnSum.v`) |
| `Phi(x)`, `Phi(y)` and their product | `2 (2^-54 + 2^-112)` from the operands, kept as a double-word, then one rounding of the result | **proved** from `norm_cdf`'s documented contract (`BvnTail.v`, `BvnFinal.v`) |

**Proved bounds, low-correlation branch.** The bound of the rule `|rho|`
selects, for every threshold pair with `|x|, |y| <= 64`:

| rule (nodes), `|rho|` below | 6, 0.20 | 8, 0.29 | 12, 0.66 | 14, 0.75 | 20, 0.89 | 24, 0.925 |
| --- | --- | --- | --- | --- | --- | --- |
| bound, `1e-16` | 2.07 | 2.31 | 2.76 | 2.95 | 3.48 | 3.72 |

`absolute_error_bound(rho)` returns that bound (rounded up in the fourth digit),
`BoundedProbability::error` carries it, and `ABSOLUTE_ERROR_BOUND = 3.721e-16` is
the largest. MorphIQ Risk's published `2.5e-16` is therefore proved only up to
`|rho| < 0.29`; it was a measured figure, and for the high-correlation branch it
was false (section 3: `bivariate_norm_cdf(-0.21101192279835226, -0.0014549743776884816, 0.925)`
was `2.58e-16` from the exact value). The closed-form regimes (independent,
countermonotone: `1.7e-16`; comonotone and the saturated limits: `5.7e-17`) are
proved from the same `norm_cdf` contract (section 6.2).
The high-correlation branch is proved at `2.708e-16` for `rho > 0` and
`3.333e-16` for `rho < 0` (`formal/bivariate/BvnHighEnd.v`: `high_pos_end`,
`high_neg_end_diff`, `high_neg_end_zero`; rounded up in the fourth digit in
`absolute_error_bound`), with no sampled hypothesis. The `rho < 0` value
carries a looser last step (a second `norm_cdf` rounding counted in full) that
a finer argument would reduce by about `2.8e-17`. Its hypotheses are the same
kind as the low branch's: the published worst cases of `exp`, classical analysis (Plackett's identity, the Gauss-Legendre
remainder, the skip bounds for `hk >= 1400`, `phi >= 700` and `b >= 20 s`, and the
size of the closed form and the integral on the last scale for `100 <= hk < 1400`, the closed form's
truncation bound `|I(0, s) - closed| <= 7.2 s^7/7` for `hk < 100`, and that the assembled exact value is
in `[0, 1]`)
cited and not machine-checked; the Coq transcription of
the operation sequence is checked against `mod.rs` mechanically (section 6.5). `docs/bivariate_normal_high.md`
lists each.

**Measured.** Over the fixture's 3,320 cases (section 7) the worst absolute error
is `1.11e-16`, within the bound of each case's own correlation; the proved figures
are worst-case alignments of every rounding.

**No relative bound.** Nothing here bounds the error relative to the value, and the
bounded forms report only the absolute bound. A caller that divides by a small
probability carries `error` as the error of the quotient's numerator and must refuse
the quotient where `error` is not far below the value (section 8).

### 6.2 Closed forms and saturated thresholds

[`formal/bivariate/BvnClosed.v`](../formal/bivariate/BvnClosed.v) proves these on
the kernel of section 6.5, for finite thresholds:

| Case | Bound | Theorem |
| --- | --- | --- |
| A threshold at or beyond `39` in magnitude on the saturating side (`x <= -39` or `y >= 39`), any correlation | `5.7e-17` | `saturated_ok` |
| `rho = 1` | `5.7e-17` | `public_comonotone_ok` |
| `rho = -1` | `1.7e-16` | `public_countermonotone_ok` |
| `\|rho\| < 2^-52` | `1.7e-16` | `public_independent_ok` |

The theorems take ordered thresholds `x <= y`; `cdf_swap` shows swapped ones run
the same operations. Infinite and NaN thresholds and invalid correlations are
proved on the public function in
[`formal/bivariate/BvnSpecials.v`](../formal/bivariate/BvnSpecials.v), as is the
saturated bound at any admitted correlation (`public_saturated_ok`). The
returned error constants are at least the proved bound of the regime `rho`
selects (`BvnErrorModel.absolute_error_bound_ok`).

**The independent case needs more than a sum of worst cases.** Its error is the
product's rounding, the two distribution values' errors weighted by each other,
and the correlation's contribution, at most
`2^-52 (1 + 2^-30) phi(x) phi(y)`. Taking each at its own worst case gives about
`2.0e-16`, more than the published bound. They are not simultaneous: the
distribution values' weights fall below 1 by their upper tails exactly where the
density is large. The proof uses `phi(t)^2 <= 31/2000 + 49/100 (1 - Phi(t))`
for `t >= 0` (`dens_square`) when both thresholds are non-negative, and when one
is negative the product is at most `1/2` and rounds with half the error. The
margin is small: the proved sum is below `1.7e-16` by less than one part in
`5000`.

Hypotheses (`NcdfContract` and the theorem statements):
- **From the library, proved** (section 6.5, `BvnLibrary.closed_contract`): `norm_cdf`
  returns, in `[0, 1]`, the rounding of a value within `1e-33` of the exact
  distribution function ([normal.md](normal.md)).
- **Cited:** the exact value in each case (Plackett's identity for the
  independent case; `Phi(min(x, y))` at `rho = 1`;
  `max(0, Phi(x) - Phi(-y))` at `rho = -1`) and, for saturated thresholds, the
  Fréchet bounds `Phi(x) + Phi(y) - 1 <= P <= min(Phi(x), Phi(y))`.

### 6.5 What ties the proofs to the shipped code

`formal/bivariate/BvnKernel.v` is the scalar kernel: `BivariateNormal::new` (the regime, the
rule choice, the angle `asr`, `kw`, `p`, `q` of each node) and `::cdf` (ordering, saturation,
the closed forms, the low quadrature's double-word sum and last stage, and the high branch with its
reflection, panels, double-word sum, closed form and scaling), operation for operation over the proved
IEEE 754 operations (`fadd`, `fsub`, `fmul`, `fdiv`, `fsqrt`, `two_sum64`, `two_prod64`), with the Rust's
constants and the stored tables (`BvnTables.v`, written by `generators/bivariate_normal_nodes.py`). The library
functions it calls (`exp`, `sin`, `asin`, `norm_cdf`) are verified elsewhere and are not part of it: they are
the fields of a record, and `sqrt` is the IEEE operation.

**Extracted comparison.** `check_formal.sh` extracts the kernel to OCaml (`formal/extraction/BvnCrosscheck.v`)
and runs it (`bvndriver.ml`) on the `bvn_` lines of the internal cross-check corpus, which
`internal_crosscheck/bivariate.rs` writes from fixed seeds. Each line carries the library calls the Rust made
(`bivariate_normal/trace.rs` records them in tests only), and the extracted kernel's `exp`, `sin`, `asin` and
`norm_cdf` return those results, looked up by argument: a call the kernel makes that the Rust did not, a call
the Rust made that the kernel did not, and a result that differs by one bit are each a mismatch. (A zero argument
is looked up without its sign, since Rust fixes neither the sign of `max(-0.0, 0.0)` nor, here, any library result
that differs between `-0` and `+0`; a recorded pair that disagrees fails.) The corpus is 234 correlations and
14 134 cases, with the table of each correlation compared as well (the regime, `asr`, and every node's `kw`, `p`
and `q`): 234 tables (6 independent, 1 comonotone, 1 countermonotone, 100 low, 119 high, 7 invalid), 14 134 values,
0 mismatches. By the writer's own coverage account (a case may count under several): independent 378, comonotone 63,
countermonotone 63, invalid correlation 567, NaN threshold 492, saturated below 1 644 and above 900, swapped
arguments 3 930, signed-zero threshold 492 and correlation 81; the low rules of 6, 8, 12, 14, 20 and 24
nodes 819, 630, 1 953, 756, 819 and 1 199, each rule limit with the adjacent doubles either side; the high
branch for `rho > 0` 1 730 and `rho < 0` 2 121 (`Phi(-dh) > Phi(dk)` in 473 of them, `<=` in 1 511), the `hk >= 1400` skip 170,
`hk` from 100 to 1400 (the integral computed where it used to be skipped) 359, `hk >= 16` (the split exponent) 507,
the closed form's remainder correction 287,
the closed form evaluated 1 247 and skipped (`sqrt(bs) >= 20 s`) 2 434, 16-node panels 1 772 and 15-node panels 8 953,
and cases with 0 to 7 panels 1 298, 194, 276, 240, 416, 312, 580 and 365, including the correlation at which the panel
scale crosses `0.095 2^j` and `0.003 2^j` and the counterexample `bivariate_norm_cdf(-0.21101192279835226,
-0.0014549743776884816, 0.925)`. A random corpus cannot tell apart two orderings whose results differ with
probability below about `2^-37` per case: the association of `c d ass^2 / 5` in the closed form's `p1`, a term about
`1e-11` of the sum it joins, and of the closed form's `exp(-hk/2) sqrt(tau) Phi(-b/s) b p2` product are two such, and a
mutant that reassociates either is not killed by the corpus (it is by the proofs only through the reading of those
two lines, which `closed_form_ok` states operation by operation). Of thirteen single-fault mutants of `BvnKernel.v`
(a constant, an association, a comparison's direction or strictness, a node order, a dropped factor) run against a
quarter of the corpus, ten are killed, one is an equivalent change (`e + low` for `low + e`), and these two survive.

**The kernel against the proofs.** `BvnLift.v` relates each binary64 operation to the real-valued rounding
the error proofs are written in (`B (fadd a b) = rndF (B a + B b)` when no operation overflows), with crude
magnitude bounds that exclude overflow and carry no accuracy; `BvnRefineLow.v` and `BvnRefineHigh.v` use it to prove
that the kernel's pieces return the proofs' values:

* low branch: the node angle (`angle`), a node's term (`node_term` of BvnLow.v, with `p` and `q` as the table
  stores them), the double-word accumulation (`low_sum` is `acc` of BvnSum.v), the last stage (`low_finish` is
  `finish` of BvnFinal.v, including `PRODUCT_EXACT_FLOOR`, which is the least binary64 not below `1e-270`, so
  `PFLOOR <= hi` and `hi >= 1e-270` are one test on binary64 values), and the whole branch
  (`kernel_low_ok`: the kernel's value is `Rhat` of BvnTop.v on a table whose nodes match the proof's `NodeS`
  records), with the table finite (`BvnTableFacts.v`) and `cdf` on ordered unsaturated thresholds equal to the
  branch (`cdf_low`);
* high branch: a node's term (`node_value_ok`: `node_term` of BvnHighNodeHi.v, the single exponential of BvnHighNode.v
  or, from `hk >= 16`, the split one), Genz's closed form with its remainder correction (`closed_form_ok`:
  `closed_k2` of BvnHighCF.v), the panels' accumulation and loop (`panel_fold_ok`, `panel_sum_ok`: `dwsum` over the
  `node_term`s of every panel, the scale halving, the rule choice, at most seven panels), the integral
  (`high_integral_ok`: `rnd (Cl + rnd (Pw + Pl))` of `J_bound`), the three final assemblies of BvnHighEnd.v
  (`high_finish_pos`, `_neg_diff`, `_neg_zero`) and the whole branch for each sign
  (`high_pos_composite`, `high_neg_diff_composite`, `high_neg_zero_composite`).

Three conditions are derived from the kernel:

| Derived | Theorem |
| --- | --- |
| The closed form's exponent arguments, `rnd(-x/2)` in the kernel and `-(x/2)` in the proof, give the same `exp`: they differ only below `2^-1000`, where `exp` returns 1 (`exp_contract_tiny`, from the contract `exp` meets) | `half_exp`, used by `closed_form_ok`; `BvnTies.exp_contract_tiny` |
| The rule the kernel selects by its binary64 limits covers the correlation up to the decimal limit that rule's theorem states, and `\|rho\| >= 2^-52` | `BvnTies.low_rule_limit_ok` |
| A node meeting its rule's data has the magnitudes `kernel_low_ok` requires | `BvnTies.node_ranges_ok` |

**The stored tables** are proved, not taken from the generator (`BvnGauss.v`, `BvnGaussTables.v`). For every
stored node of all eight rules, exact integer arithmetic on the Legendre recurrence brackets a root of `P_n`
to `2^-147` (a sign change, so a root by the intermediate value theorem), and shows that the stored abscissa
(for the panel rules, the stored unit square) is the binary64 rounding of the root's, and the stored weight
that of `2 (1 - x^2) / (n P_{n-1}(x))^2`, which at a root is the Gauss weight `2 / ((1 - x^2) P_n'(x)^2)`
(that identity is cited). So the nodes the branch theorems take exist: `low_table_6` to `low_table_24`
(`nodes_match` and `ok`, inside the enclosures of `BvnData.v`) and `panel_tables` (`table_near`, the weights
of each panel rule summing to at most `2.001`).

`BvnBounds.v` states each quadrature regime at the public function, for finite ordered thresholds that the
saturation tests leave (`-39 < x <= y < 39`; `cdf_swap` gives the other order), with the tables discharged and
the ranges derived from `cdf` and the regime.

**The library functions** are not assumed (`BvnLibrary.v`). `kernel_lib` instantiates the kernel's `exp`,
`sin`, `asin` and `norm_cdf` at the entry points proved in their own directories, and every contract the
branch theorems take is a theorem about them: `norm_cdf` returns the rounding of a value within `2^-112`
of `Phi`, relatively (`normal/NormalCdfRn.v`; `normal_public_contract`'s `f (1 + d) + a` form does not give
this), `sin` is within `(1/2 + 2^-145)` ulp, and `exp` and `asin` are correctly rounded under the published
worst-case results.

| Regime | Returned value against | Bound | Theorem | Published results assumed |
| --- | --- | --- | --- | --- |
| saturated, `rho = 1` | section 6.2 | `5.7e-17` | `BvnClosed.saturated_ok`, `library_comonotone_ok` | none |
| `rho = -1`, `\|rho\| < 2^-52` | section 6.2 | `1.7e-16` | `library_countermonotone_ok`, `library_independent_ok` | none |
| low, rule of 6 to 24 nodes | `Phi(x) Phi(y) + (1/2 pi) int_0^{asin rho} f` | `2.07e-16` to `3.72e-16`, by rule | `library_low_ok` | `exp_worst`, `CoreMath` (`asin`) |
| high, `rho > 0` | `Phi(x) - J / 2 pi` | `2.708e-16` | `library_high_pos_ok` | `exp_worst` |
| high, `rho < 0` | `J / 2 pi + max(0, Phi(x) - Phi(-y))` | `3.333e-16` | `library_high_neg_ok` | `exp_worst` |

What remains assumed, all of it cited mathematics or published computation:

1. The exact value in each regime: Plackett's identity, the degenerate formulas and the Fréchet bounds,
   and that the quadrature regimes' expression is a probability.
2. The Gauss-Legendre remainder of each rule, stated of the exact nodes that meet the stored table, with
   the identity of the two forms of the Gauss weight; in the high branch the record `BvnHighJoin.analysis`,
   also holding the truncation of the closed form and the skip bounds.
3. `exp_worst` (Lefèvre and Muller, [exp.md](exp.md)) and `CoreMath` ([asin.md](asin.md)).

Infinite and NaN thresholds and invalid correlations are covered by `BvnSpecials` (section 6.2), and the
vector lanes by section 12.

### 6.6 Mutation witnesses for the scalar kernel

cargo-mutants (`-j1`, aarch64 host) over `bivariate_normal/mod.rs` generated 308 mutants: 271 caught,
21 do not compile, 3 time out (non-terminating loops from `s /= 2.0` becoming `%=` or `*=`, and the panel
loop's comparison reversed; a hang is a detection), and 13 survived the first run. Nine were killed by tests
added for them (the `Display` text, the panel rule's threshold, the per-sign bound selection, the batch's
block offsets, the integrand's exponent cutoff, the reflection's sign test, and the panel floor, which the
determinism digest pins at the correlation whose scales halve to exactly `0.003`). The other four survive and are argued equivalent:

  - `hk < HK_CUTOFF` against `<=`: the two differ only at `hk = 1400` exactly, where every node has
    `phi >= 700` (dropped) and only the closed form on the last scale (below `3e-307`) is added, to a
    result of at most `Phi(-sqrt 1400) = 1.05e-306`: a result in the range where nodes with `phi >= 700` are
    dropped and no relative accuracy is claimed (the proved bound is absolute).
  - `b < 20 s` against `<=`, and `20 * s` against `20 + s`: the term skipped or kept is below the proved
    `1.2e-46` bound, or underflows.
  - `-dh > dk` against `>=`: on a tie both `norm_cdf` values are equal, so both branches return the same
    bits, signed zero included.

After the rule set of section 4 changed, the functions that select and bound the rules (`low_correlation_rule`,
`rule_index`, `regime_bound`) were run again: 10 mutants, 10 caught, including the limit comparison's `<` against
`<=` and `==` (the bound at each limit is the next rule's: `the_bound_follows_the_selected_rule`).

The two association-order mutants named in section 6.5 cannot be seen by any corpus and stay pinned by
reading. The lanes' own run is in section 12.

## 7. Evidence

* **Reference fixture** `crates/reference/fixtures/bivariate_normal.json`,
  generated by `generators/bivariate_normal_reference.py` (mpmath 1.4.1,
  replayed by `check_generators.sh`). The value is Plackett's integral in the
  angle, `P(-1) + 1/(2 pi) int_{-pi/2}^{asin rho} f(t) dt`, by tanh-sinh at 280
  and 360 bits; where `x + y > 0` the survival identity moves the integral to
  the side where `P(-1) = 0`, so the integrand is positive and a small result
  has no cancellation and is accurate in relative terms. Each case must
  agree between the two precisions to `1e-36` relative (or `1e-46` absolute);
  a subset is also evaluated by Owen's T-function decomposition, which shares
  no integrand with it, and must agree with the first route to `1e-30`. The
  Genz rule is never called. Inputs are exact binary64.
* **Cases.** The grid is every correlation (each rule limit and split at
  adjacent doubles, `+-(1 - 2^-k)` for several `k`, the extremes) against 21
  threshold pairs; 8 required hard cases from MorphIQ Risk's issue #380; 200 random
  cases; and 1 158 rows imported from MorphIQ Risk's reference corpus
  (section 10), each re-evaluated by this oracle rather than copied, and
  recorded with any disagreement.
* **Properties** (`bivariate_normal/tests.rs`, ported from MorphIQ Risk's
  `bivariate_normal_property.rs` and fuzz target): reflection
  `Phi2(a, b, rho) + Phi2(a, -b, -rho) = Phi(a)` within the two bounds,
  including at the unit-correlation edge; monotonicity within the bounds;
  bit-identical symmetry; the evaluator equal to the one-shot function; the
  exact degenerate correlations; NaN and out-of-range handling; saturated
  thresholds; underflowed tails keeping a positive bound; 60 000 arbitrary
  binary64 patterns for the fuzz invariants.
* **Stress outside the fixture:** 20 000 random low-regime cases against a
  64-node exact-arithmetic evaluation of the same integral (40 digits), and
  3 000 random high-regime cases against the oracle; the worst errors are in
  section 6.

### 7.1 Against the canonical implementations

The published bound is absolute, as is every other implementation's: NAG's
`g01hac` (Genz 2004) states "a maximum absolute error of less than 5e-16" and
says nothing of relative accuracy or the tails; QuantLib's
`BivariateCumulativeNormalDistributionWe04DP` (the same algorithm) and SciPy's
`multivariate_normal.cdf` (Genz-style integration, absolute tolerance `abseps`)
state none either. Measured against an exact reference (a 60-digit adaptive
Gauss-Legendre integral of Plackett's identity, refined until two successive
results agree to `1e-45`; six representative points re-run at 75 digits agree to `1e-24` or better), QuantLib 1.44's
`We04DP` and `Dr78` and SciPy 1.18 on three grids (472 points: correlations
from -0.9999 to 0.9999, thresholds from -2 to -37, mixed-sign and one-sided
pairs):

* absolute error, worst: this function `8.6e-17`, `We04DP` `1.9e-16`;
* relative error where the probability is at least `1e-3`: this function
  `3.6e-16`, `We04DP` `8.2e-15`, SciPy at `abseps = 1e-14` `6.9e-15`;
* where the probability is at least `1e-30` (261 rows), there is no row in which
  this function is both more than 3 times worse than `We04DP` and above `1e-14`
  in relative error, and it is more than 3 times better, with `We04DP` above
  `1e-14`, in 80. With the rule set before section 4's change there were 41
  such rows where it was worse, at correlations where a rule had fewer nodes
  than Genz's (4 nodes below 0.055, 8 from 0.29 to 0.38, 10 from 0.38 to 0.54,
  16 from 0.75 to 0.81);
* `Dr78` (Drezner 1978) is orders of magnitude worse everywhere.

One region is not at parity or better, and neither implementation promises
anything there:

* **Negative correlation in a tail, and every cancellation case.** The integral
  is subtracted from the product, so the result cancels to the rounding floor;
  every implementation measured is wrong in relative terms, and this one
  reports a bound that says so (section 8).

**Correlation above 0.925 with both thresholds far below zero** was the other,
and is not now. The correlation integral is most of the result there (at
`P(-12, -12; 0.99)` the leading term alone is `1.6` off in relative terms), and
the high branch skipped it from `hk = h k = 100`, where its absolute size is
below `1e-22`, while `We04DP` kept it to `hk` of about 200 and then fails the
same way (its exponent test passes `-100`). The branch now computes the integral
out to `hk = 1400`, dropping nodes whose `phi` reaches 700 (`exp(-700) = 1e-304`; from
`hk = 1400` all of them, and the result is at most `1.05e-306`), so a result below about
`1e-304` is the leading term alone (the omitted integral is nonnegative, so for `rho > 0` that value can only err high, and
`results_below_the_integral_cutoff_never_fall_under_the_truth` holds it to that), with the closed form and the node range re-proved over it
(`docs/bivariate_normal_high.md` sections 1.7 and 4; the proofs bound the
absolute error, and the relative accuracy below is measured). Against a
60-digit reference (`generators/bivariate_normal_reference.py`, kind `deep`, each row
also evaluated by Plackett's identity, a positive integral over the correlation that shares no integrand with the first route, and held to `1e-28` relative):

| `rho` | `P(-12,-12)` | `P(-17,-17)` | `P(-25,-25)` | `P(-36,-36)` | `We04DP` |
|---|---|---|---|---|---|
| 0.99 | 7.9e-17 | 7.9e-16 | 9.6e-16 | 2.6e-15 | 5.7e-16 at -12; 3.4 (wrong) at -17; fails after |
| 0.999 | 6.7e-17 | 5.5e-17 | 3.0e-17 | 3.1e-16 | 1.8e-16 at -12; 0.42 at -17 |
| 0.97 | 9.4e-16 | 2.0e-15 | 4.5e-14 | 1.6e-11 | 2.4e-15 at -12; 27 at -17 |
| 0.93 | 7.6e-15 | 3.4e-14 | 6.3e-11 | 8.2e-6 | 1.9e-14 at -12; 860 at -17 |

What is left of the growth with depth is the cancellation in `Phi(-max) - J / 2 pi`, which
grows as `rho` falls toward 0.925 (at 0.93 and `-25` the result is `5e5` times smaller than the
term it is subtracted from); more nodes do not remove it. The rounding of the node's exponent,
which dominated it before (`u phi`, `1e-13` at `phi = 700`), is gone from `hk = 16` on: the node
evaluates `exp(-(hk/2 + bs/(2 xs))) exp(-small)` and the closed form adds back the Taylor remainder
it dropped (`docs/bivariate_normal_high.md` section 1.8). The positive-correlation tail rows of the
fixture (`deep`, 84 of them, each held to `1e-28` by Plackett's identity as well) keep it from
regressing: the worst over the rows with `rho >= 0.97` is within `1e-9` and the worst over rows at
least `1e-150` within `5e-10` (`6.3e-11` at `P(-25, -25; 0.93)`).

On the diagonal `h = k`, where `We04DP`'s exponent `-(bs/xs + hk)/2` is exact for round thresholds,
`We04DP` was ahead of the earlier code by up to 70 times (`4.3e-17` against `3.2e-15` at
`P(-14, -14; 0.999)`). It is not now: over 153 cells (8 correlations from 0.925 to `1 - 2^-30`, thresholds
`-6` to `-16` on and off the diagonal) `We04DP` is more than twice as accurate at four: `1.9e-15`
against `5.1e-15` at `P(-10, -10; 0.93)` (the cancellation above), and `1.2e-16`, `8.0e-17`, `1.6e-16`
against `8.1e-16`, `3.3e-16`, `3.7e-16` at `hk` of 81 to 121 (about 1 ulp against 3 to 7), where its
exponent is exact; ours is the more accurate at most of the rest. On inputs that are not round (100 near-diagonal and off-diagonal points at
correlations 0.93 to 0.9999, thresholds `-8` to `-15`) ours has median relative error `1.1e-16` against
`4.7e-15` and `We04DP` is more than twice as accurate at one (`1.9e-14` against `2.8e-15`).

Provenance of the comparison: QuantLib's `We04DP` source (BSD-style license) was read
for it. What it contributed to this code is three numbers, the node counts 6, 12
and 20 below 0.3, below 0.75 and above, which are Genz's (2004, section 2.4) and
are used as a lower bound on the rules' length; no code, tables or structure were
taken, and the rules' nodes and weights are generated here (section 3).

Not run: Genz's own Fortran `bvnu`/`tvpack`, R's `mvtnorm` (not installed),
and thresholds beyond 64. The fixture's `tail` rows
(`generators/bivariate_normal_reference.py`) keep the positive-correlation
relative accuracy from regressing (`4.7e-9` worst, at 6 nodes where Genz's
rule has 6), and `no_rule_has_fewer_nodes_than_the_canonical_implementation`
keeps the node count at or above Genz's at every correlation.

## 8. The deep-tail negative-correlation corner (MorphIQ Risk #380)

For `x, y` both well below zero and `rho < 0` the true value is far below the
rounding floor of the sum `Phi(x) Phi(y) + (asr/4 pi) S`, whose two terms
cancel to about one part in `1e16`:

| `x` | `y` | `rho` | true value |
| --- | --- | --- | --- |
| -3 | -3 | -0.78615 | 6.663e-22 |
| -6 | -6 | -0.9 | 4.554e-161 |
| -20 | 1 | -0.5 | 2.842e-114 |

The reflection `Phi2(x, y, rho) = Phi(x) - Phi2(x, -y, -rho)` moves the problem
to positive correlation where each term is well conditioned and cancels
*worse* (`2.03e18` against `1e16`), so no rearrangement of the quadrature
recovers the digits. MorphIQ Risk's `bivariate_norm_cdf_bounded` recovered a
relative bound below `1e-3` for `|rho| < 0.925` by integrating the conditional
density `int phi(t) Phi((y - rho t)/s) dt`, whose log-integrand is concave
with `-1/s^2 <= g'' <= -1`, with tangent-line tails, four 16/32-point panels
and a rounding bound from `log_norm_cdf`; its discretization estimate was
its one non-certified part, and it did not cover `|rho| >= 0.925`.

The function does **not** resolve the corner; it **refuses** it, by contract. In the
corner the value is returned to the absolute bound, and the bounded form reports the
correlation's bound (at least `2.07e-16`), which is larger than the value: the
caller sees the result is not usable relative to itself, and must refuse a quotient
by it. Where the bound supports relative use is where the value is far above it: a
relative error of `error / value` is supported only for that ratio, never more. The three cases above, and five more
(`-8,-8,-0.5`, `-12,-12,-0.95`, `-5,-7,-0.99`, and the two positive-correlation
mirrors), are required cases in the fixture (`kind = "hard"`), and the test
`hard_cases_are_bounded_absolutely_and_refuse_relative_use` asserts both the
absolute bound and that the reported error is not smaller than the value. A function
that returns such values to relative accuracy would be a separate one with its own
proved remainder bound on the discretization, which MorphIQ Risk's construction
lacked; this one does not claim it.

## 9. Performance

No timing is claimed here: measurements belong to the performance epic (#149),
which also owns the native x86 runs (#216) and the hardware-`sqrt` re-measurement
(#217), and this repository has no bivariate benchmark binary yet (the others are
`crates/reference/src/bin/bench-*.rs`). What the code does per call is countable
and does not depend on the host.

**Low-correlation branch** (`|rho| < 0.925`), `n` the rule's node count
(6, 8, 12, 14, 20 or 24 by section 4):

| | `asin` | `sin` | `exp` | `norm_cdf` | other |
| --- | --- | --- | --- | --- | --- |
| one call, `bivariate_norm_cdf` | 1 | `n` | `n` | 2 | table: `2n` divisions; sum: `3n` multiplications and `n` `two_sum` (6 flops each) |
| repeated `rho`, `BivariateNormal::cdf` | 0 | 0 | `n` | 2 | the sum only |

The table is built once per correlation (`BivariateNormal::new`: the `asin`, the
`n` sines, `2n` divisions) and a batch at one correlation pays it once. Nothing
allocates; the table is three arrays of 24 binary64.

**High-correlation branch** (`0.925 <= |rho| < 1`): up to 7 panels of 16 or 15
nodes (at most 107 nodes, section 3), each node one `exp` unless its exponent
passes the cutoff (the integrand returns 0 without calling `exp`), then the
closed form for the first panel (two `exp`, one `norm_cdf`), and one or two
`norm_cdf` for the leading term. It is scalar per lane (section 12).

**Closed forms** (independent, comonotone, countermonotone, saturated): one or
two `norm_cdf`.

The library calls are the dominant cost and are the same fast-path-then-fallback
designs as the rest of the crate (`exp` is correctly rounded with a decided fast
path, `norm_cdf` likewise); a cheaper `exp` or `norm_cdf` is a change to those
modules and their proofs, and this branch would take it through its own
`exp_contract` and `norm_cdf` contract. Changes inside this module that keep the
bits (fusing the table build into the one-shot loop, skipping an `exp` whose
argument is past underflow) are candidates for the epic to measure; the first
adds a code path the extracted comparison (section 6.5) does not cover.

## 10. Provenance and port inventory

The implementation, the rule structure, the semantics of the bounded form and
the contract constants are ported from MorphIQ Risk, commit `72db248c`
(`origin/main`, v0.41.4, MorphIQ Labs, same ownership and licensing as this
repository; see `docs/PROVENANCE.md`). Genz (2004) is the published algorithm.
The low branch is a fresh transcription of Genz's published algorithm in this library's idiom, and the high branch is this library's own panel scheme (the pull request records the consultation as `docs/PROVENANCE.md` asks; MorphIQ Risk's own origin for its transcription is in-house, and the owner should confirm it before the MorphIQ Risk copy is deleted): correctly rounded
`exp`, `sincos`, `sqrt` and `norm_cdf` replace the platform libm and
MorphIQ Risk's, the nodes are generated rather than pasted, and `asin` is not
taken from libm. Item by item (the list MorphIQ Risk's deletion cites):

| MorphIQ Risk item | Disposition |
| --- | --- |
| `numerics/bivariate_normal.rs`: Genz low regime, regime classifier, (the high regime is replaced, section 3), saturation limits, degenerate limits, probability clamp | **ported** (this module) |
| `BoundedProbability`, `bivariate_norm_cdf_bounded` semantics | **ported** with a correlation-dependent proved bound; the `2.5e-16`, `1e-3` and `1e-13` constants are **not** carried over (section 6); the sub-floor relative construction is **refused**, not deferred (section 8) |
| `BvnQuadrature` per-correlation reuse | **ported** as `BivariateNormal` (fallible construction, `Copy`, no allocation, bit-identical to the one-shot function) |
| SIMD (`pulp`) fused Genz sum and its x86 padding | **replaced** by the lanes of section 12, which keep the scalar summation order and so return the scalar bits |
| `tests/bivariate_normal_property.rs` | **ported** as deterministic unit tests (proptest is not a dependency) |
| `fuzz/fuzz_targets/bvn_bounded_invariants.rs` | **ported as a test** over 60 000 arbitrary bit patterns; the library has no fuzz target |
| `tests/bivariate_normal_reference.rs`, `testing/bivariate_normal_support.rs` | **ported as test-only**: the reference test reads the fixture and applies the absolute, relative and reported-bound checks |
| `testing/data/bivariate_normal_reference.json` (3 762 rows) | **ported as test-only**: 1 158 rows (BS2002 families dropped, the body and tail families thinned to every tenth row) re-evaluated by this oracle; the other 2 604 rows are in git history at `72db248c` and were **not ported** because the thinned set covers every family and regime edge |
| `testing/calibration/generate_bivariate_normal_reference.py` | **not ported**: replaced by `generators/bivariate_normal_reference.py` (a different route; the earlier script is the cross-check source) |
| `testing/mutations/bivariate_normal.toml` (21 faults) | **not ported**: this library has no mutation harness; the faults map to tests here: the split (`B1`) and every rule limit are held by `results_are_continuous_across_every_rule_limit` and by fixture rows on both sides; the high regime's node terms, `two_sum` accumulation, closed form and reflection branch by the high-correlation fixture rows (including rows at the counterexample) and the proof's operation sequence; the unit-edge snap (`B24`) by `reflection_holds_at_the_unit_correlation_edge`; NaN handling by `nan_and_out_of_range_inputs_*` |
| SPEC section 7.3 and MorphIQ Risk #380 cancellation analysis | **ported** as section 8; the corner is a required fixture case |
| `AmericanBivariate.lean` (5 laws: Gaussian marginal, two complement identities, comonotone and countermonotone closed forms) | **not ported**: this repository's proofs are Coq/Gappa, not Lean. Their statements are the proof targets of the remaining work; their runtime counterparts are tested: reflection (the two complements) and the degenerate closed forms |
| `benches/numerics.rs` bivariate entries (`bivariate_norm_cdf`, `_high_correlation`, `_hoisted_golden_rho`) | **not ported**: there is no bivariate benchmark binary here yet; the matrix they covered (one-shot at several correlations, repeated-`rho`, table construction) is the one the performance epic runs (section 9) |

## 11. Remaining work, in order

1. Add a bivariate benchmark binary and measure the one-shot, repeated-`rho`
   and lane paths on ARM and native x86 (#216), against the MorphIQ Risk baseline,
   on a quiet host: the performance epic (#149).

## 12. Batch evaluation and lanes

Entry points (all return the scalar bits on every target, with or without the
`simd` feature; a length mismatch panics with `<name>: slices of different
lengths`, as the other slice functions do):

| Function | Computes |
| --- | --- |
| `BivariateNormal::cdf_slice(x, y, out)` | `out[i] = self.cdf(x[i], y[i])` at the evaluator's one correlation |
| `BivariateNormal::cdf_bounded_slice(x, y, out)` | the bounded form into `[BoundedProbability]`; values are `cdf_slice`'s, bounds are the scalar function of the value, computed in blocks of 64 so nothing allocates |
| `bivariate_norm_cdf_slice(x, y, rho, out)` | `out[i] = bivariate_norm_cdf(x[i], y[i], rho[i])`; an invalid `rho[i]` gives NaN in lane `i` only |
| `bivariate_norm_cdf_bounded_slice(x, y, rho, out)` | the bounded paired form |

With `simd` the pairs go through the library's backend cascade (AVX-512F, AVX2,
SSE2 on x86-64; NEON on aarch64; a last single pair is scalar). A chunk's lane
`i` reads its own table, so a paired batch may mix regimes and rule lengths:
the evaluator is built per lane by the scalar `BivariateNormal::new` (reused
while consecutive correlations are bit-equal), which costs the same `asin` and
`sincos` as the scalar path.

**Vectorised.** After the scalar ordering `x <= y`, a lane is served by the
vector code when neither argument is NaN, `x > -39`, `y < 39`, and its
correlation selects the low-correlation quadrature (`EPSILON <= |rho| < 0.925`):
`d = (x-y)^2`, `m = (x+y)^2`, the node loop in node order with
`kw[j] * exp(-(d p[j] + m q[j]))` accumulated as the scalar double-word
(`two_sum` per term, the low parts added in order), `two_prod(Phi(x), Phi(y))`
with its error term dropped below `PRODUCT_EXACT_FLOOR`, `two_sum(hi, high)`,
the final `sum + (err + (low + lo))` and the clamp. A lane whose rule has fewer
nodes than the chunk's longest (rules of 4 to 24 nodes) is masked on the extra
nodes (its sums are untouched and its `exp` argument is `0`), so no lane
accumulates a node the scalar code does not. The lane `two_prod` returns
`eft::two_prod`'s bits (docs/lanes.md section 2). `exp` and
`norm_cdf` are the library's lane kernels (`Exp`, `Normal<1>`), each equal to
its scalar function bit for bit, so no new transcendental is introduced and
no platform libm is called. Every operation is an individual lane add,
multiply or divide; nothing is fused or reassociated.

**Scalar per lane.** The high-correlation branch (`|rho| >= 0.925`) is **not**
vectorised: its lanes call `BivariateNormal::cdf`. So are the closed-form
regimes (independent, comonotone, countermonotone), a NaN argument, a
saturated argument (`x <= -39` or `y >= 39`), and a lane whose vector result is
NaN. A lane that is masked out of the quadrature carries a harmless argument
(`0`) and its result is discarded.

**Proved** (`formal/bivariate/BvnLanes.v`, over the lane model of
docs/lanes.md): `bv_out_ok`, that each lane of a chunk, at any tables and any
arguments, holds the word of the scalar evaluator
(`formal/bivariate/BvnKernel.v`'s `cdf`) at that lane's table; and
`bv_each_ok`, that with a correlation per lane each holds
`bivariate_norm_cdf` of its own triple, invalid correlations and repeated ones
included. The lane `exp` and `norm_cdf` enter by their own lane theorems. The
model is a transcription: it is tied to the Rust by hash and replayed against
it on the internal cross-check corpus, and the model holds each table's nodes
as a list whose length is the Rust `nodes`. `bv_cdf_slice_ok` and
`bv_norm_cdf_slice_ok` extend both to slices under every segmentation into
chunks and scalar elements; that the Rust driver is such a segmentation is
compared and tested, not proved.

**Checked by** (`bivariate_normal/lanes/tests.rs`, with `src/lanes/tests.rs`'
backends and `MORPHIQ_LANE_CASES`): bit equality of every lane on every
backend the CPU has, including the one-lane scalar backend, over the
reference fixture's `(h, k, rho)` triples, every correlation (each rule limit
and the Genz split at adjacent doubles, `0`, `+-1` and their neighbours,
`2^-52` and its neighbour, NaN, infinities, `|rho| > 1`) against every
threshold (zeros of both signs, infinities, NaN, the saturation edges at
adjacent doubles, extremes) and random triples with mixed correlations; one
table across every threshold pair; the served-lane mask of each regime class
in every lane position; every length from 0 to 17 at eight offsets through the
driver; repeated invalid correlations; the length checks; and the determinism
digest's `bivariate_normal` and `bivariate_normal_slice` sections, scalar and
`simd`.

**Mutation.** cargo-mutants over `bivariate_normal/lanes.rs`, built with
`simd`: cargo-mutants 27.1.0 (`-j1`, per-job target directories, aarch64 NEON host) generated 98 mutants:
69 are caught, 7 do not compile and 22 survive. None of the survivors changes a result:
  - `&&` against `||` and `<` against `<=` at the node-activity test in `low` (2): a lane that
    reads a node past its rule's end reads the table's zero padding (`kw = 0`), whose term is an
    exact `+0` that `two_sum` and the low-part sum pass through unchanged, and an inactive lane is discarded.
  - `>>` against `<<` where `chunk` decides which lanes the scalar function recomputes (1): the scalar
    function returns the lane's own bits, so recomputing more lanes costs time only.
  - `lane > 0` against `lane < 0` in the table reuse (1): reuse only avoids rebuilding an identical table.
  - `>>` against `<<` in the propagation of an invalid correlation to a repeated neighbour (1): equivalent
    on a two-lane backend, where only lane 1 repeats lane 0; on four- and eight-lane backends
    `repeated_correlations_keep_their_validity_in_every_lane` (40 repeats) is expected to kill it, which this host cannot confirm.
  - The cascade's width test and counter on NEON (2): they select which backend runs which elements,
    which `lanes.md` section 6 records as speed only.
  - The x86-64 cascade lines (15) are not compiled on this host, so cargo-mutants reports them as
    survivors without running them. The mutation run must be repeated on x86-64 (AVX2, AVX-512F under SDE)
    to classify them; the `done +=` and subtraction mutants there should be killed by
    `the_cascade_returns_the_scalar_bits`, and the width tests are speed only.

**Not measured.** The lanes' speed, and whether a regime-mixed batch or the
per-lane table construction pays for itself, are not measured here;
performance is scheduled separately.

## Assurance

Labels and the assumptions every proof makes: [assurance.md](assurance.md).

| Guarantee | Level | Theorem or evidence | Assumes |
| --- | --- | --- | --- |
| absolute bound, low correlation | proved, cited | `BvnLibrary.library_low_ok` | `exp_worst`, `CoreMath`, Plackett, the Gauss–Legendre remainder |
| absolute bound, high correlation | proved, cited | `BvnLibrary.library_high_pos_ok`, `library_high_neg_ok` | `exp_worst`, the analysis of §6 (`BvnHighJoin.analysis`) |
| closed forms and saturated thresholds | proved, cited | `BvnSpecials.public_saturated_ok`, `BvnLibrary.library_comonotone_ok`, `library_countermonotone_ok`, `library_independent_ok` | the exact formulas and Fréchet bounds |
| the returned bound is at least the proved one of its regime | proved | `BvnErrorModel.absolute_error_bound_ok` | the rows above |
| NaN and infinite thresholds, invalid `rho`, the NaN error | proved | `BvnSpecials`, `BvnErrorModel.bounded_invalid`, `bounded_nan_threshold` | — |
| never `−0` | proved | `BvnSpecials.public_never_negative_zero` | — |
| measured relative accuracy (§7) | tested | measurements, not bounds | — |
| slices return the scalar bits | proved (driver segmentation tested) | `BvnLanes.bv_cdf_slice_ok`, `bv_norm_cdf_slice_ok` | — |
