# The high-correlation branch of the bivariate normal: decomposition, truncation, rounding

Status: the branch's absolute error is proved, from the named hypotheses of
section 6.2 and no sampled quantity, to be at most `2.708e-16` for `rho > 0` and
`3.333e-16` for `rho < 0`. The proof is machine-checked in `formal/bivariate/BvnHigh*.v`
over Flocq's binary64 model; the kernel it describes is the extracted transcription of
`mod.rs` (`formal/bivariate/BvnKernel.v`, compared with the Rust bit for bit), which
`formal/bivariate/BvnRefineHigh.v` proves equal to the functions the proof is about;
what it takes from classical analysis, and the few hypotheses of that equality, are listed
in section 6 and in `docs/bivariate_normal.md` section 6.5.

This note covers `0.925 <= |rho| < 1`, evaluated by `high_correlation` in
`crates/morphiq-numerics/src/bivariate_normal/mod.rs`. The low branch is in
`docs/bivariate_normal_budget.md`; the truncation theory it shares is
`docs/bivariate_normal_truncation.md` (theorem T1 below).

## 0. Result

| Quantity | Proved bound |
| --- | --- |
| Computed integral `Jt` against the exact `J` | `9.4e-16` (section 4.6) |
| Branch, `rho > 0` | `2.708e-16` |
| Branch, `rho < 0` | `3.333e-16` |

Both are below the low branch's largest bound (`3.721e-16`). The `9.4e-16` is made of
(in the integral's units; the result carries `1/(2 pi)` of it, `0.1593` times):

| Term | Bound |
| --- | --- |
| Rounding of the 15/16-node terms (`11.7 u` of each node's half-width times weight, which sum to at most `0.382`) | `5.4e-16` |
| Genz's closed form on the last scale: rounding `1.5e-16`, tail `2.3e-18`, the remainder correction of 1.8 (capped at `2e-20`) and its addition `1e-18` | `1.61e-16` |
| Rounding of the scale `a` (`2.03 u` relative) | `9.4e-17` |
| Panel truncation (`63e-18` per unit of panel scale, scales summing below `0.762`) | `5e-17` |
| Rounding of `hi + lo` to `P`, and of `Cl + P` | `4.6e-17` each |
| Double-word accumulation (`112 * 1e-27`) | `1e-24` |

Measured, not claimed: the worst observed error over about 5 000 points of the
branch is `1.10e-16`, and the counterexample of section 2 is `3.6e-17`.

## 1. The exact decomposition

### 1.1 The target

`P(h, k; rho) = P(X >= h, Y >= k)` for standard normals of correlation `rho`
(the code's `dh`, `dk` are the negated thresholds). Everything below is for
`r = |rho| in [0.925, 1)`, `a = sqrt(1 - r^2)`, `a in [1.4e-8, 0.38]`.

### 1.2 Plackett's identity in the angle, and the substitution `x = cos(theta)`

Plackett's identity expresses `P` as `Phi(-h) Phi(-k)` plus an integral over the
correlation. Changing variable to `x^2 = 1 - s^2` (`s` the substituted
correlation) makes the integral range over `x in [0, a]` and splits the
exponent into a part that narrows the integrand and a smooth part
(`BvnHighAlgebra.plackett_exponent`, a field identity):

```
(h^2 + k^2 - 2 h k s) / (2 (1 - s^2)) = (h - k)^2 / (2 x^2) + h k / (1 + s),   s = sqrt(1 - x^2).
```

### 1.3 The integrand

With `bs = (h - k)^2` and `hk = h k` (after the sign convention of 1.6):

```
F(x) = exp(-phi(x)) / rs,   rs = sqrt(1 - x^2),   phi(x) = bs / (2 x^2) + hk / (1 + rs),
J(a) = int_0^a F(x) dx,
P = Phi(-max(h, k)) - J / (2 pi)           (rho > 0).
```

`F` is positive and `F <= 1 / rs <= 1.0818` on `[0, 0.381]` (`bs + 4 hk = (h + k)^2 >= 0`,
so `phi >= bs/(4 x^2) >= 0`). It has an essential singularity at `x = 0`, flat there
to every order, which is what rules out a single Gauss-Legendre rule (section 2).

### 1.4 The analytic part

On `[0, s]`, `s <= 0.003`, the factors `1 / rs` and `exp(-hk / (1 + rs))` are replaced by
`exp(-hk / 2)` times the Taylor polynomial `T = 1 + c x^2 (1 + d x^2)`,
`c = (4 - hk) / 8`, `d = (12 - hk) / 16` (the exact Taylor coefficients, checked
by exact rational series). The three moments
`E_m = int_0^s exp(-bs / (2 x^2)) x^m dx`, `m = 0, 2, 4`, have the closed form
`E_0 = s e - b R`, `3 E_2 = s^3 e - bs E_0`, `5 E_4 = s^5 e - bs E_2`, with
`e = exp(-bs / (2 s^2))`, `b = sqrt(bs)`, `R = sqrt(2 pi) Phi(-b / s)`
(integration by parts), so that `exp(-hk/2) (E_0 + c E_2 + c d E_4)` is

```
A1 - A2,  A1 = s exp(-(bs/s^2 + hk)/2) (1 - c (bs - s^2) (1 - d bs/5)/3 + c d s^4/5),
          A2 = exp(-hk/2) sqrt(2 pi) Phi(-b/s) b (1 - c bs (1 - d bs/5)/3)
```

(`BvnHighAlgebra.moment_closed_form`: the code's two terms are `E_0 + c E_2 + c d E_4`
given the recurrences). The remainder `int_0^s E (G - T)` is at most `kappa s^7 / 7`,
`kappa = 7.2` (claim K: the Schwarz lemma on `|u| = 9/10` with `|1 / rs| <= 3.17` and
`exp(-t/2) (1 + ...) <= 1.8`; `BvnHighPanels` certifies the two numeric constants),
which is `2.3e-18` at `s = 0.003`.

### 1.5 Panels

Above the last scale the integral is taken on panels `[s/2, s]`,
`s = a~, a~/2, a~/4, ...` while `s > 0.003` (`a~` the computed `a`), each with a
Gauss-Legendre rule of 16 nodes where `s > 0.095` and 15 below. The nodes of a
panel are `x_i = s (3 +- t_i) / 4`, so `x_i^2 = s^2 ((3 +- t_i)/4)^2`, the unit
squares being tabulated (`tables.rs`, generated by
`generators/bivariate_normal_nodes.py`). The integrand `F` itself is integrated (its
terms are positive: no cancelling subtraction). The panels cover `[s_f, a~]`, where
`s_f in (0.0015, 0.003]` is the last scale, and `[0, s_f]` belongs to 1.4. Seven
panels at most (`0.38 / 2^7 < 0.003`), 107 nodes at most.

### 1.6 What the code evaluates

`high_correlation(dh, dk, rho)`, as an operation sequence (every `+ - * /`, `sqrt`
and `exp` rounds once):

```
(k, hk) = rho < 0 ? (-dk, -(dh*dk)) : (dk, dh*dk);   bs = (dh - k)*(dh - k)
J = 0
if hk < 1400:
    ass = (1 - |rho|)*(1 + |rho|);  a = sqrt(ass);  c = (4 - hk)/8;  d = (12 - hk)/16
    high = low = 0;  s = a
    while s > 0.003:
        rule = s > 0.095 ? GL16 : GL15;  hw = s/4;  s2 = s*s
        for each node (unit square xu, weight w):                       // plus, minus, centre
            term = hw * (phi < 700 ? w * (exp(-phi)/rs) : 0)            // rs = sqrt(1 - s2*xu),
                                                                        // phi = bs/(2 s2 xu) + hk/(1 + rs)
            // from hk >= 16 (1.8):  big = hk*0.5 + bs/(2 xs);  small = hk*xs/(2*d*d), d = 1 + rs;
            //   term = hw * (big < 700 ? w * (exp(-big)*exp(-small)/rs) : 0)
            (high, err) = two_sum(high, term);  low += err
        s /= 2
    panels = high + low
    b = sqrt(bs)
    if b < 20 s:  J = A1 - A2;  if hk >= 16: J += remainder(s, bs, hk, c, d)   // 1.4 at s = s_f; 1.8
    J += panels
g = -J / TAU                                      // TAU = 2 pi as a double
rho > 0:                    clamp(g + norm_cdf(-max(dh, dk)))
rho < 0, -dh > dk:          (hi, lo) = two_sum(norm_cdf(-dh), -norm_cdf(dk));  clamp(hi + (lo + (-g)))
rho < 0, otherwise:         clamp(-g)
```

The reflection for `rho < 0` is `P(h, k; -r) = Phi(-h) - P(h, -k; r)`; with `J'` the
integral of the reflected pair it reads `P = J' / (2 pi) + max(0, Phi(-dh) - Phi(dk))`
(`BvnHighAlgebra.reflection_phi_terms`). The second term is nonzero only where
`Phi(-dh) > Phi(dk)`, which forces `dk < 0` (the code branches on the thresholds,
not on rounded values).

### 1.7 The approximations made

* **A1** The Taylor remainder `int_0^s E (G - T)` is dropped (bound in 1.4); from `hk >= 16` the code adds it
  back (1.8) and the bound still counts it as dropped.
* **A2** The Gauss-Legendre remainder of each panel is dropped (section 3).
* **A3** For `hk >= 1400`, `J` is not computed: every node has `phi >= hk/2 >= 700`, so
  `J <= a e^-700 / 0.925 < 1e-304`, and the result is at most `Phi(-sqrt 1400) = 1.05e-306`, 47 times
  the smallest normal binary64. (Between `hk = 100`
  and `1400`, `J` is computed: it is the larger share of the result at high correlation with
  both thresholds far below zero, e.g. `1.6` in relative terms at `P(-12, -12; 0.99)`; nodes with
  `phi >= 700` are dropped (A5), so a result below about `1e-304` is the leading term alone.)
* **A4** Where `b >= 20 s`, the closed form is not evaluated: `phi >= bs/(4 x^2) >= 100`
  on `[0, s]`, so `int_0^s F < 1.2e-46`.
* **A5** A node term with `phi >= 700` is zero (its `F` is below `e^-700 < 1e-304`; the node
  bound's additive `1e-39` covers it). A node with `100 <= phi < 700` is computed and is tiny
  (below `1e-42` of its weight); `node_error` covers it by an upper bound alone (`BvnHighNode.tiny_term`).
* **A7** The remainder correction of 1.8 is discarded unless it is within `1e-20` (a NaN is not):
  the closed form's bound does not depend on its value (`BvnHighEnd.closed_total_rem`,
  `BvnHighBig.closed_total_big_rem`).
* **A6** For `100 <= hk < 1400` the closed form `closed_x` and the integral `I(0, s)` are
  each below `1e-24`: they are `exp(-hk/2)` (below `e^-50 < 2e-22`) times the moments, and the three
  moments `E_m = int_0^s exp(-bs/(2 x^2)) x^m dx` lie in `[0, s^(m+1)/(m+1)]`. So the kernel's
  closed form is within `161e-18` of `I(0, s)` without Claim K (`BvnHighBig.closed_x_small`,
  `closed_total_big`), and its float evaluation is under `1e-32` off `closed_x`
  (`BvnHighCF.closed_error_big`, over `BvnHighPolB`).

### 1.8 The split exponent and the remainder correction (`hk >= 16`)

Both are changes to how the same integral is evaluated, made to match the accuracy of
`We04DP` (QuantLib's Genz implementation) near the diagonal, where it was ahead by up to a factor
of 70 (`docs/bivariate_normal.md` section 7.1); neither changes a bound.

*The split exponent.* The node's exponent is `phi = hk/2 + bs/(2 xs) + small`, with
`small = hk (1 - rs) / (2 (1 + rs)) = hk xs / (2 (1 + rs)^2)` (`BvnHighNodeHi.split_identity`).
Evaluated as `exp(-phi)` after `phi = bs/(2 xs) + hk/(1 + rs)`, its rounding is `u phi`, which at
`phi = 100` is the node's whole relative error; as `exp(-big) exp(-small)` with
`big = hk * 0.5 + bs/(2 xs)` it is not, because `hk * 0.5` is exact and `small` is under `0.038 phi`.
The cutoff is on `big`, which is at most `phi`. The proof (`BvnHighNodeHi.node_error_hi`) shows the
computed `big + small` is within `8.41 u q + 3.5 u r2 + 1e-188` of `phi` (`split_exponent`, over
`small_rel` and `big_err`), takes `-ln` of the product of the two computed exponentials as the
exponent proxy (`ln_lump`: within `3.07 u` of `big + small`), and from there reuses the node
chain of 4.2 unchanged: the bound is the same `(s/4) w (11.7 u + 1e-39)`.

*The remainder correction.* Below `PANEL_FLOOR` the integrand is replaced by `exp(-hk/2)` times the
Taylor polynomial `T` of 1.4; the dropped remainder grows like `hk^3 s^6`, and at `hk = 196` is
`1e-13` of the closed form (`6%` of `J` on the diagonal, where `b < 20 s` holds). `We04DP` integrates
that remainder numerically at every scale. The code adds
`int_0^s exp(-bs/(2 x^2) - hk/2) (G - T) dx` by a 5-point Gauss-Legendre rule, and keeps it only
if it is within `REMAINDER_CAP = 1e-20` (its value is at most `1.1e-23` for `hk >= 16`, its
evaluation's rounding at most `5e-22`). A kept correction is finite and under `2^-66`
(`BvnLift.exb_rem_clamp`), which is all the absolute bound uses (`closed_total_rem`): it costs
`1e-18` of the `1.1e-17` the closed form's bound had in hand. Whether the correction improves the
value is measured, not proved.

## 2. Why a single rule is not provable, and what it cost

The previous kernel integrated one 20-node rule over `[0, a]`. The integrand is flat
at the origin, so no Bernstein ellipse containing `0` in its interior exists: the
cited remainder bound does not apply, and none does. Measured, that rule's truncation
peaks at `1.93e-16` (J units) at `hk ~ 0`, `bs / a^2 ~ 0.3`, `|rho| = 0.925`, and the
published `2.5e-16` was false:

```
bivariate_norm_cdf(-0.21101192279835226, -0.0014549743776884816, 0.925)
    error -2.5794e-16 against two independent references (MPFR at two precisions).
```

The panels of 1.5 avoid the singularity by never including `0`: each panel's
Bernstein ellipse (parameter `7/2`, centre `3s/4`, half-length `s/4`) lies in the
sector `|Im z| <= (21/25) Re z`, `|z|^2 <= 0.22`, where `Re(1/z^2) >= 1/2` and
`|exp(-bs / (2 z^2))| <= 1`. The singularity is handled by the closed form (1.4),
which replaces the integrand by an exactly integrable one; the 15/16 nodes are spent
where the integrand is analytic in a fixed ellipse.

## 3. The panels: truncation

### 3.1 Structure

For panel `j`, `s_j = a~ / 2^j`, the exact rule sum is
`g_j = sum_i (s_j/4) w_i F(s_j (3 +- t_i)/4)` with the true Gauss-Legendre nodes and
weights, and the panel's integral is `I(s_{j+1}, s_j)`.

### 3.2 The bound

T1 (Gauss-Legendre remainder for an analytic integrand; cited,
`bivariate_normal_truncation.md`): if `f` is analytic in the closed Bernstein ellipse of
parameter `rho_E` over an interval of half-length `l` and `|f| <= M` there, the `N`-node
rule's error is at most `l 64 M / (15 (1 - rho_E^-2) rho_E^(2 N))`.

Here `l = s/4`, `rho_E = 7/2`, `M = 1.134`: on the filled ellipse, `|z| <= 1.23 s <= 0.4686`
(`|z|^2 <= 0.22`), so `|1/rs| <= 1/sqrt(0.78) <= 1.134`, and the exponential factor is at
most one. For `hk >= 0` it is `exp(-hk Re(1/(1+rs)))` with `Re(rs) >= 0`. For `hk < 0`,
`exp(|hk| Re(1/(1+rs))) exp(-(bs/2) Re z^-2) <= 1`, since `Re(1/(1+rs)) <= 1`,
`Re z^-2 >= 1/2` and `bs >= 4 |hk|`. The panel remainder is at most `63e-18 s` for
`N = 15` and for `N = 16` (`BvnHighPanels.panel_constant_15`, `panel_constant_16`; the
`N = 16` constant is `5.2e-18`). The panels' scales sum below `2 a~ <= 0.762`, so the
truncation of all panels is at most `4.8e-17` (`BvnHighJ2.trunc_sum`).

### 3.3 The certificate

`BvnHighPanels.panel_design` proves the real-number facts the bound rests on: the
ellipse lies in the sector and inside `|z| <= 1.23`; `Re z^-2 >= 1/2` in the sector for
`|z|^2 <= 0.22` (and `(0.381 * 1.23)^2 <= 0.22`); `exp(-(bs/2) q) exp(t) <= 1` for `bs >= 4 t`,
`q >= 1/2`; the constants of claim K; `M <= 1.134`; the panel and tail constants. The
complex-analytic steps (analyticity of `F` on the filled ellipse, the maximum modulus
principle, the Schwarz lemma) are the cited theorems and are not mechanised.

## 4. The rounding of the integral

### 4.1 Model

Flocq `FLT(-1074, 53)`, nearest-even: `|rnd x - x| <= u |x| + eta`, `u = 2^-53`,
`eta = 2^-1075` (`BvnHighRound.rnd_abs`; relative above `2^-1022`). Two calculi track
the error, both machine-checked: `rel x y t` (`|y - x| <= t |x|`, closed under `rnd`,
products, quotients, `sqrt`) and `ab x y m e` (`|x| <= m`, `|y - x| <= e`, closed under
`+ - *` and division by a positive constant), with a verified calculator over
straight-line trees (`BvnHighErrTree.sound`) whose numbers the proofs evaluate by
`interval`. Library contracts enter as hypotheses: `exp` and `sqrt` correctly rounded
(relative `u` on the ranges used), `norm_cdf` as in section 5, `two_sum` exact
(`eft.rs`, `IEEE64Eft.two_sum_ieee`).

The inputs: `hk` is `rnd(dh dk)` (negated for `rho < 0`; relative `u`), `bs` is
`rnd(rnd(dh - k)^2)` (relative `3.1 u`; `BvnHighJ1.bs_rela`, `hk_rela`), and
`bs + 4 hk = (dh + k)^2 >= 0` (`bs_hk_identity`).

### 4.2 One node

`BvnHighNode.node_error`: for `s in (0.003, 0.381]`, `xu in [1/4, 1]`, `w in [1e-3, 1/2]`
(tabulated values within relative `u` of the true nodes and weights), `bs >= 0`,
`bs >= -4 hk`, the computed term is within `(s/4) w (11.7 u + 1e-39)` of `(s/4) w F`. The
stages (`xs = s2 * xu`, `1 - xs`, `sqrt`, `bs / (2 xs)`, `hk / (1 + rs)`, the sum, `exp`, the
quotient, the products) are `BvnHighSteps`, `BvnHighNodeExp`, `BvnHighNodeMul`; the
exponential's absolute error `E * phi_err` is bounded by `exp(-x) x <= e^-1` times the
relative error of `phi`, uniformly in `phi < 100`; from `phi = 100` to `700` the term is below
`1e-42` of its weight and only its upper bound is needed (A5). From `hk >= 16` the kernel computes the
split form of 1.8; `BvnHighNodeHi.node_error_hi` proves it to the same bound, and `BvnHighNodeHi.node_error`
is the statement for the kernel's choice between the two (`node_term`; `node_error_lo` is the single
exponential's, in `BvnHighNode`). Its stages are `split_exponent`, `small_rel` and `big_err`; the
cutoff is on `big`, and a node with `99.9 <= big + small` is tiny and needs only an upper bound
(`small_F2`, `tiny_term`).

### 4.3 The accumulation

`BvnHighSum.dw_ok`: `two_sum` of each term into `high`, the low parts added in order, for
`n <= 112` terms with total at most `0.46`: `|high + low - sum| <= n 1e-27`
(each low update rounds by at most `1e-27`, `|low| <= 1e-13`). One more rounding of
`high + low` gives `P` (`4.6e-17`).

### 4.4 The closed form

The kernel's `A1 - A2` is evaluated in `BvnHighPol` through the verified calculator:
`c`, `d`, `1 - d bs / 5`, `X = c (bs - ass) w / 3`, `Pol1`, `Pol2` (each stage's result is
a leaf of the next, with its proved bound: `|c| <= 13` within `39 u`; `|Pol1|, |Pol2| <= 1.016`
within `2.3 u` and `1.3 u`), then `A1 - A2`. For `100 <= hk < 1400` the same chain runs over
`BvnHighPolB` with the larger bounds `hk` gives (`|c| <= 176` within `527 u`, `|d| <= 89`), and
the two exponential leaves, now under `2e-22`, are within `1e-32` (`BvnHighClosed.E_core_big`,
`BvnHighClosed2.eh_leaf_big`): the closed form's error is under `1e-32`. The leaves, from `BvnHighClosed`,
`BvnHighClosed2` and `BvnHighCF`: the exponent `bs/ass + hk` within `6.4 u (Q + |hk|)`, `exp`
of it within `3.5 u` (absolute, `E <= 1`, using `q exp(-q^2/2) <= 0.607`-type bounds);
`exp(-hk/2)` within `1.5 u`; `SQRT_TAU` within `2e-16`; `sqrt(bs)` within `4.3 u b`;
`Phi(-b/s)` within `1.83 u` (the argument's relative error `5.4 u` through the local
Lipschitz bound of `Phi`, `BvnHighClosed2.Phi_diff`, plus the contract's `0.5 u`). Result:
`BvnHighCF.closed_error`, `|closed_k - closed_x| <= 1.5e-16`: the kernel's sequence
(`closed_k`, proved equal to the calculator's tree by `reflexivity`) against the exact
expression (`closed_x`, proved equal to the tree's semantics by `field`). The guard
`b < 20 s` gives `bs <= 400.1 s^2` (`BvnHighCF.guard_bsq`). From `hk >= 16` the kernel adds the
remainder correction of 1.8 (`closed_k2`); the correction is under `2^-66` whatever it was computed
as (`BvnLift.exb_rem_clamp`), so `BvnHighEnd.closed_total_rem` (and, for `hk >= 100`,
`BvnHighBig.closed_total_big_rem`) bound the sum within `161e-18` of `I(0, s)`, as before.

### 4.5 The scale

`a~ = sqrt(rnd(rnd(1 - r) rnd(1 + r)))`: `1 - r` is exact (Sterbenz, `r in [1/2, 1]`), so
`a~` is within `2.03 u` of `a` (`BvnHighJ1.a_setup`) and in `[1e-8, 0.381]` (`a_range`).
The integral changes by at most `1.0818 |a~ - a| <= 9.4e-17`.

### 4.6 Composition

`BvnHighJ2.J_bound` composes the above, with the integral `I x y` abstract (only
additivity and `0 <= I x y <= 1.0818 (y - x)` are used): the node terms against their
exact values (each within `11.7 u + 1e-39` of its half-width times weight, `m`; the `m` sum
to at most `0.382`, so `5.4e-16`; the error is not relative to the term, which can be far
below `m`), the exact node sums against the panels'
integrals (section 3), the accumulation, the roundings of `P` and `Cl + P`, the closed form
(`1.61e-16`) and the scale: `|Jt - J| <= 9.4e-16`.

## 5. The assembly

`rho > 0` returns `clamp(rnd(g + p))`, `g = rnd(-Jt / TAU)`, `p = norm_cdf(-max(dh, dk))`.
`BvnHighBudget.division_step`: `|g + J/(2 pi)| <= 0.1593 dJ + 1e-17` (`TAU` within `4e-17`
relative of `2 pi`, `1/TAU <= 0.1593`, the rounding of the quotient below `1/8`).
`norm_cdf`'s documented contract is `result = RN(Z)`, `|Z - Phi| <= 2^-112 Phi`, in
`[0, 1]` (`docs/normal.md`): `BvnHighFinal.nc_err` gives `|p - Phi| <= 2^-54 + 1e-33`. With
the clamp (`round_clamp`, which never increases the distance to a probability) and one
rounding of the sum, `BvnHighFinal.pos_final`: error `<= D + e_p + 2^-54`.

`rho < 0`, `Phi(-dh) > Phi(dk)`: `(hi, lo) = two_sum(p1, -p2)` is exact, `hi + lo = p1 - p2`;
the result `hi + (lo + (-g))` rounds once for `lo + g` (`|lo + g| < 1/8`, error `2^-57`) and
once for the sum: `BvnHighFinal.neg_final_diff`, `D + 2 e_p + 9/8 * 2^-54`. Otherwise the
result is `clamp(-g)`, `neg_final_zero`, `D`.

| Branch | Bound |
| --- | --- |
| `D = 0.1593 * 9.4e-16 + 1e-17` | `1.5974e-16` |
| `rho > 0`: `D + 2 * 2^-54 + 2e-33` | `2.708e-16` |
| `rho < 0`: `D + 4 * 2^-54 + 9/8 * 2^-54 + 2e-33` | `3.333e-16` |

`BvnHighEnd.high_pos_end`, `high_neg_end_diff` and `high_neg_end_zero` state these.

`BvnHighJoin` joins these to the kernel. `high_integral_bound`: the kernel's `high_integral`
is within `9.4e-16` of `I(0, a)`, for thresholds of magnitude at most 39,
`0.925 <= |rho| <= 1 - 2^-53` and `hk` below the cutoff; `high_pos_bound`,
`high_neg_diff_bound` and `high_neg_zero_bound`: the value `high_correlation` returns is finite
and within the table's bound of the corresponding expression in `Phi` and `I(0, a)`, the cutoff
included. The panels, the closed form at the last scale, the scale and the computed `bs` and `hk`
are derived there from the kernel. Their remaining hypotheses are the contracts of 6.2(1), the
table of 6.2(3) and the cited analysis, collected in the record `BvnHighJoin.analysis`.
`BvnBounds.bivariate_high_pos_ok` and `bivariate_high_neg_ok` state the same bounds for
`bivariate_norm_cdf`, deriving the ranges of the thresholds and the correlation and discharging
the table; `BvnLibrary.library_high_pos_ok` and `library_high_neg_ok` instantiate the
library's `exp` and `norm_cdf`, leaving the published worst cases of `exp` and the cited analysis.

## 6. What is proved, and what is not

### 6.1 Proved

Machine-checked, with no `Admitted`, `Axiom` or `Parameter`. `formal/audit/KernelAudit.v`
prints the assumptions of each final theorem and the lane checks them against
`formal/axioms*.expected` (the classical-real axioms only). Every named hypothesis of
6.2 is a theorem argument, not a global axiom.

### 6.2 Named hypotheses (each a hypothesis of the theorem that uses it)

1. **Library contracts.** `exp` and `sqrt` correctly rounded on the ranges used
   (`docs/exp.md`, `docs/sqrt.md`), and `exp` under `1e-300` for arguments in `[-1000, -700)`
   (the closed form's exponent reaches `-900`), and `exp` of the split exponents' arguments, `-big` in
   `[-700, 0]` and `-small` in `[-700, 0]`; `norm_cdf` is `RN(Z)` with `|Z - Phi| <= 2^-112 Phi`, in
   `[0, 1]` (`docs/normal.md`); `two_sum` exact (`eft.rs`).
2. **Classical analysis.** (a) Plackett's identity and the decomposition
   `P = Phi(-max) - J/(2 pi)` with the reflection of 1.6. (b) T1 (3.2) with the analyticity of
   `F` on the filled ellipse and its bound `M`. (c) Claim K: `|I(0, s) - closed form| <= 7.2 s^7/7`,
   `s` at most the binary64 `PANEL_FLOOR`, which is `6.2e-20` above `0.003`. (d) `I` additive and `0 <= I x y <= 1.0818 (y - x)` on `[0, 0.381]`; the probability each
   assembly expresses is in `[0, 1]`. (e) The
   skip bounds A3 and A4, and the size facts of A6. (f) `Phi` monotone, in `[0, 1]`, in `[0, 1/2]` for arguments `<= 0`,
   and locally Lipschitz: `|Phi x1 - Phi x2| <= |x1 - x2| exp(-min(|x1|, |x2|)^2 / 2) / 2.5066`
   for `x1, x2 <= 0`. `BvnLibrary` discharges (f) for the library's `norm_cdf`.
3. **Tables** (proved, `BvnGaussTables.panel_tables`; a hypothesis `BvnHighJoin.table_near` of the
   theorems of `BvnHighJoin` and `BvnPublic`, discharged in `BvnBounds`). The tabulated unit squares
   and weights are within relative `u` of those of roots of `P_15` and `P_16` with their Gauss
   weights, and each rule's weights sum to at most `2.001`.
4. **Transcription.** `closed_k`, `node_term` and `dwsum` are written as real-valued rounding
   sequences; the kernel is `BvnKernel.v`, the same operations over the proved IEEE 754 binary64
   operations, extracted and compared bit for bit with `mod.rs` (`docs/bivariate_normal.md`
   section 6.5). `BvnRefineHigh.v` proves the kernel's pieces equal these functions:
   `node_value_ok` (`node_term`, both forms), `closed_form_ok` (`closed_k2`: `closed_base_ok` for
   `closed_k`, and the remainder's clamp), `panel_sum_ok` (the panels' `dwsum` and the loop),
   `high_integral_ok` (`J_bound`'s `rnd (Cl + P)`), and the three assemblies of `BvnHighEnd.v`.
   `closed_form_ok` takes `exp`'s value 1 below `2^-1000`, which the contract gives
   (`BvnTies.exp_contract_tiny`). `closed_k` against the calculator's tree and `closed_x` against
   its semantics are machine-checked. The computed `bs` and `hk` satisfy `-hk <= bs`
   (`BvnRefineHigh.geom_c`). The exact `-(4 hk) <= bs` does not survive rounding: at `dh = 1`,
   `dk = -(1 + 2^-52)` the computed difference is `2`; the node bound uses it only for the exact
   values.

### 6.3 Not proved

* The cited theorems of 6.2(2) are not mechanised (the analytic ones are outside Coq's library;
  their arithmetic is certified in `BvnHighPanels`).
* The branch's performance: none is claimed.
* That `9.4e-16` is attained: it is a bound. The node roundings are its largest term and
  `11.7 u` per node is not tight; a tighter `node_error` is where the bound could improve.

## 7. Evidence and reproduction

* Proofs: `./scripts/check_formal.sh` (the `bivariate` directory compiles flat with the other
  kernels; `KernelAudit.v` reports the final theorems; `formal/binding.sha256` binds the files).
* Tests (`bivariate_normal/tests.rs`): `high_correlation_peak_rows_meet_the_published_bound`
  holds the counterexample and the rows at the correlations of the truncation peak, against
  references computed from a 45-digit Plackett integral; the fixture's high-correlation rows are
  checked against the per-correlation bound; the reference crate's `bivariate_normal` tests
  replay the independent oracle.
* Tables: `python3 generators/bivariate_normal_nodes.py --check` replays them; `BvnGaussTables.v`
  proves them against the exact rules.
