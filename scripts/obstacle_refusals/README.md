# Obstacle-sweep refusal measurements

How often `solve_obstacle_into` returns `NotComplementary` for a problem the
exact sweep solves, and by how much the refused row misses its bound (#393).
This is a local measurement. Its results go to the owning issue; raw output
stays under `target/`.

```sh
cargo run --release --locked -p morphiq-numerics-reference --bin obstacle-refusals -- put
cargo run --release --locked -p morphiq-numerics-reference --bin obstacle-refusals -- extension
cargo run --release --locked -p morphiq-numerics-reference --bin obstacle-refusals -- adversarial
cargo run --release --locked -p morphiq-numerics-reference --bin obstacle-refusals -- witness
```

`put` writes `runs.jsonl` and `refusals.jsonl`, `extension` the same with an
`extension-` prefix, and `adversarial` writes `adversarial.jsonl`, under `target/obstacle-refusals` (`--out DIR`). Both are
deterministic: no timing, no random seed outside the source.

## What is measured

**Refusal.** A solve that returns `NotComplementary(row)`. The harness
recomputes the check's residual and bound in the library's operation order and
requires its own first refused row to be the library's.

**Excess.** `|residual| / bound` at the refused row: 1.02 is 2% over the bound.

**Exact classification.** Each confirmed refusal's system (the binary64
coefficients, right-hand side and obstacle as given to the library) is swept
again in exact dyadic-rational arithmetic: integer continuants, no rounding.
The exact result is then tested against the complementarity conditions
themselves (`x >= g`, `A x - rhs >= 0`, equality off the obstacle), so the
classification doesn't rest on the sweep being right.

- **spurious**: the exact sweep's result is the solution. The problem is in
  the sweep's domain and only rounding refused it.
- **legitimate**: the exact sweep's result is not a solution. The contact set
  is not one this orientation solves.

For each confirmed refusal the harness also records the exact solution's
distance above the obstacle at the row before the refused one, how many rows
the library holds at the obstacle that the exact solution leaves, and the
largest difference between the refused output and the exact solution.

Each run also records how many rows end at the obstacle, the value at the node
nearest the strike, the admitted solves that have a free row directly after a
row at the obstacle (the pattern a refusal needs), and the largest fraction of
its bound any row of an admitted solve used.

Exact classification costs about 2 s at 1600 rows and 0.07 s at 400. Each run
confirms every refusal at 100 rows, its first 32 at 400 and its first 4 at
1600; the rest are counted and reported unconfirmed.

## American-option matrix (`put`)

Black–Scholes, a θ scheme in time to maturity, Dirichlet boundaries at the
payoff, obstacle the payoff. Rows are ordered so the exercise region is last
(descending price for a put). The matrix is constant over a run and factored
once. Central differences are used where they keep nonpositive off-diagonals,
first-order upwind drift elsewhere. After a refusal the stepping continues from
the refused sweep, which is finite and at or above the obstacle.

| Dimension | Values |
| --- | --- |
| Option, rate `r`, dividend yield `q` | put (0.05, 0), put (0.01, 0), put (0.002, 0), put (0, 0), put (0.05, 0.03), put (−0.005, 0), call (0.03, 0.06) |
| Volatility | 0.1, 0.2, 0.4, 0.8 |
| Maturity | 0.25, 1, 5 |
| Coordinate | price, uniform on `[0, ≈4K]`; log-price, uniform on `±5σ√T` |
| Interior nodes | 100, 400, 1600 |
| Time steps | 50, 400 |
| θ | 1 (implicit Euler), 0.5 (Crank–Nicolson) |
| Strike placement | on a node, mid-cell, 0.37 of a cell above a node |
| Strike (binary64 scaling) | 1, 100, 12345.678 |

18,144 runs and 4,082,400 solves. The put with `r = 0` is never exercised
early, so its solution approaches the payoff from above deep in the money. The
put with `r < 0` and Crank–Nicolson's oscillations at the payoff's kink can
have contact sets the sweep doesn't solve; exact classification separates those
from rounding.

## Extension matrix (`extension`)

The same stepping on grids and operators the first matrix leaves out. Strike
100, price coordinate on `[0, 4K]` or up to a barrier, unequal-spacing
differences with the same central-or-upwind rule.

| Dimension | Values |
| --- | --- |
| Contract | put `r` = 0.05; put `r` = 0; put `r` = −0.01, `q` = −0.03; put `r` = 0.05 knocked out at 0.8K; call `r` = 0.03, `q` = 0.06; that call knocked out at 1.3K |
| Spacing | uniform; `K + c sinh ξ` with `c` = 0.2K; with `c` = 0.02K |
| Local volatility | constant `σ`; `σ (S/K)^(−1/2)`; `σ min(1 + 2 ln²(S/K), 3)` |
| `σ` | 0.1, 0.2, 0.4, 0.8 |
| Maturity | 0.25, 1, 5 |
| Interior nodes | 100, 400, 1600 |
| Time steps | 50, 400 |
| θ | 1, 0.5 |

7,776 runs and 1,749,600 solves. A put with `q < r < 0` is exercised only
between two prices, so its contact set is not one the sweep solves: its
refusals are expected and legitimate.

## Policy iteration on refusals

Every confirmed refusal, and every single-row adversarial refusal, is also
given to `solve_obstacle_policy_into` (`docs/tridiagonal.md`, Policy
iteration). The harness records whether it returned a vector, after how many
policy solves, and whether that vector meets the soundness statement exactly:
at or above the obstacle, residual at least `−2τ` on every row and at most
`2τ` off the obstacle, in exact arithmetic.

Each resolved refusal also records `domain_ratio`: the smallest ratio, over
the rows, of the margin a row has to the margin `policy_succeeds`
(`docs/tridiagonal.md`, Policy iteration) needs. The returned vector stands in
for the exact solution, so a ratio near 1 is not decisive.
`domain_ratio_nondegenerate` is the same over the rows that are not degenerate
both ways, with gap and residual each within twice the need.

`barrier_check` tests the hypotheses of `TridiagonalPolicyBarrier.barrier_policy_succeeds`
([derivation](../../docs/tridiagonal.md#policy-iteration)).
Unlike the ratios, it uses the returned vector only to propose a feasible
witness `y`. Exact dyadic comparisons check its residual and the proposed
error bounds against the original input bits. Two auxiliary solves propose
nonnegative vectors `U,D`. With `r = A y − rhs`, every row must satisfy
`(A U)[i] ≥ R[i] − r[i]`, and each row not designated as a contact must
satisfy `(A D)[i] ≥ T[i] + r[i]`. A designated contact has `y[i] = g[i]`
and needs `r[i] > R[i] + |l[i]| U[i−1] + |u[i]| U[i+1]` (omit absent
neighbours). Elsewhere `y[i] − D[i] ≥ g[i]` suffices at an unchanged policy.
A zero floor can use the sign of the Thomas recurrence instead of a strict
gap: every floor in the prefix must be nonnegative, and each RHS must be
nonnegative or round to zero when divided by the original computed pivot.
The right boundary must still be nonnegative (`y[k] ≥ D[k]`, or the end of
the system).
Its residual and couplings are still checked. `pass` means the harness found
witnesses to the theorem's inequalities. Coq checks the implication to a
solution or `Range`, not the Rust witness checker or the corpus counts.
Other values name the first failed condition, or `no-witness` if the fallback refused.
For the band-put packet, count this field in `extension-refusals.jsonl`, one
entry per *confirmed* sweep refusal, not in the per-run totals.

`barrier_obstruction_row` distinguishes a failure to find witnesses from
evidence that none exist under this theorem. For a reported row `j`, use
`X0 = max |g|`, a lower bound on every admissible `X`. A negative `rhs[j]`
whose binary64 quotient by the original pivot is nonzero rules out prefix
protection, and `(A g − rhs)[j] ≤ R(s[j], X0)` rules out
designating `j` as a contact. For the remaining gap alternative the checker
constructs a vector `v` at or above `g` except at `j`, where it is one
binary64 step below. It checks `A v ≥ rhs − T(X0)` on every row using dyadic
arithmetic. Any proposed `y−D` is at most `v` on designated contacts; on
the other rows `A(y−D) ≤ rhs − T(X) ≤ A v`. The discrete comparison principle
forces `y[j]−D[j] ≤ v[j] < g[j]`, contradicting the gap. Coq proves this
implication (`barrier_witness_obstruction`); `null` makes no exclusion claim.
Replay the two grids that require the rounded prefix condition with:

```sh
cargo test --release --locked -p morphiq-numerics-reference --bin obstacle-refusals rounded_prefix_certifies_the_six_subnormal_band_put_cases -- --ignored
```

`price` steps one American option with `solve_obstacle_policy_into`, each step
continuing from the returned solution, and prints the value at the strike and
how many steps needed policy solves (`--rate`, `--dividend`, `--volatility`,
`--maturity`, `--nodes`, `--steps`, `--theta`, `--call`, `--price-grid`). It is
the hook for comparing with another pricer by hand; no comparator runs here.

`policy-cost` times a refused sweep and the policy route on it at orders 100,
400 and 1600: 15 samples each, reported as median, minimum and maximum
nanoseconds per row. A local measurement; its output is not committed.

## Adversarial families (`adversarial`)

An M-matrix `A`, a positive right-hand side, and an obstacle at the largest
binary64 not above the exact unconstrained solution, computed exactly. The
unconstrained solution is then the complementarity solution, so every refusal
is spurious by construction.

- `constant`: diagonal `2 + 2^-k`, off-diagonals −1, right-hand side 0.3 (the
  documented witness's family).
- `random`, seeds 1–8: off-diagonals in `−[0.5, 2]`, diagonal their magnitudes'
  sum plus `2^-k [0.5, 2]`, right-hand side in `[0.1, 1]`.

Orders 11, 41, 161, 641 and `k` = 4, 8, …, 48: 432 systems. For each system:

- every row the rounded unconstrained solve computed below that obstacle, one
  at a time with no obstacle elsewhere: refusals and the largest excess, the
  worst one confirmed exactly;
- the obstacle on every row at once;
- the rounded unconstrained solve's largest relative error, in units of
  `u = 2^-53`, as the measure of conditioning.
