# Checked no-pivot tridiagonal systems

`linalg::tridiagonal` separates checked matrix admission, Thomas factorization,
repeated RHS solves, and a posteriori certification. All four operations are
O(n), allocation-free, safe Rust and `no_std`. They use binary64 operations in
a fixed order, without fused multiply-add or reciprocal substitution. Features
do not change their bits. The solution is **not** claimed correctly rounded.

## Domain and ownership

`DominantTridiagonal::new(lower, diagonal, upper)` takes an n-element diagonal
and two n−1-element off-diagonals (both empty for n=0). `lower[i]` is A[i+1,i];
`upper[i]` is A[i,i+1]. There are no ignored sentinel coefficients. All entries
must be finite. Each row must satisfy strict **row** diagonal dominance:

    |d[i]| − |l[i−1]| − |u[i]| > 0

Absent neighbours contribute zero. Starting with `abs(d[i])`, subtract each
nonzero neighbour magnitude and take `next_down` after each subtraction. This
establishes a lower bound on the exact row margin using only its needed lower
endpoint. Reject a nonpositive intermediate bound; otherwise m is the minimum
row bound. Exact zero neighbours are skipped.

The implementation computes every row's bound without an early exit and
refuses the first row whose final bound is not positive, found by a second scan
only on refusal. This is the sequential rule: a nonpositive intermediate bound
stays nonpositive, since subtracting a magnitude and stepping down cannot make
it positive. The one exception to finiteness, a step below −`f64::MAX`, gives
a NaN rather than −∞, and a NaN bound is also refused. The predecessor is a
branch-free bit selection equal to `f64::next_down` on every finite value
(decrement a positive pattern, increment a negative one, and map either zero to
the least negative subnormal), tested on edge values and 10,000 random
patterns. The margin is the minimum bound, taken over bit patterns, which order
like the values when every bound is positive. The admitted matrices, refused
rows and margins are those of the sequential scan.

Near the boundary, a strictly dominant matrix can be refused if
its positive margin cannot be enclosed above zero. Signs need not be positive
or form an M-matrix. An empty matrix is admitted with margin zero. A one-row
matrix admits every finite nonzero diagonal, including the least subnormal.

Strict dominance implies nonsingularity over the reals. It does not guarantee
well conditioning, representable factors, or an accurate floating-point solve.
Nonsingular matrices outside this domain, including ones that require a row
interchange, return `NotDominant(row)`. This API is not a general pivoted solver.

`factor_into` takes exactly n pivots and n−1 normalized upper coefficients.
The resulting opaque `ThomasFactors` immutably borrows both the complete matrix
and factor storage. Safe Rust prevents modification of either while the factors
are in use. `solve_into` accepts only a new RHS and output, both exactly n long;
it cannot be passed an unrelated matrix. Mutable output cannot overlap the RHS,
matrix or factors. New coefficients require admission and factorization again.
No pointer identity or matrix hash substitutes for equality. There is no hidden
cache, allocation, one-shot duplicate algorithm or automatic pivoted fallback.

`ThomasFactors::min_abs_pivot()` returns the smallest absolute computed pivot,
or `None` for n=0. It is the same private O(n), allocation-free scan as the
unpivoted factors' method (below), so the two agree bit for bit on a common
matrix. Comparing it to a caller's positive floor is equivalent to comparing
every computed pivot; the API imposes no floor. In exact arithmetic every pivot
of an admitted matrix has magnitude at least the dominance margin: `|p[0]| =
|d[0]|`, and if `|p[i−1]| > |u[i−1]|` then `|c[i−1]| < 1`, so
`|p[i]| ≥ |d[i]| − |l[i−1]| ≥ |u[i]| + m`, where m is the exact minimum row
margin, at least `dominance_margin()`. This bound on the exact
pivots is proved (`formal/ln/TridiagonalProofs.v`, `pivot_bound`); it concerns
exact pivots only. No bound relates the computed minimum to `dominance_margin()`, and
neither value is a condition estimate or a singularity test.

## Positive-diagonal, opposite-sign-link domain

`SignTridiagonal::new(lower, diagonal, upper)` separately admits finite inputs
with the same shapes and these exact-real conditions:

    d[i] > 0
    l[i] * u[i] <= 0

The second predicate compares signs after testing each operand against zero;
it never multiplies. Both signed zeros are zero for admission. Consequently,
underflow cannot hide a tiny positive product and overflow cannot invalidate
an opposite-sign pair. `NonPositiveDiagonal(row)` and `SameSignLink(link)`
identify unsupported inputs, not singularity. Shape and finiteness checks run
first. Empty matrices are admitted. No dominance margin is manufactured.

For example, diagonal `[2,2,2]`, lower `[-3,-3]` and upper `[3,3]` is outside
row dominance but has positive exact pivots 2, 13/2 and 44/13 and determinant 44.
In general the exact pivot recurrence below gives `p[i] >= d[i] > 0` by
induction: a nonpositive product is subtracted from a positive diagonal.
Equivalently the leading determinants satisfy the continuant recurrence
`D[0]=1`, `D[1]=d[0]`,
`D[k+1]=d[k]*D[k]-l[k-1]*u[k-1]*D[k-1]`; induction makes all D positive.
The standard tridiagonal determinant expansion identifies these continuants
with the leading determinants, establishing nonsingularity.

The separately rounded recurrence retains positive pivots whenever its
intermediates are finite. Division by a positive pivot preserves the weak sign
of the upper coefficient, including gradual underflow to signed zero. The
lower-times-normalized-upper product is therefore nonpositive, as is its
rounded value. Subtracting it gives a value at least the representable positive
diagonal; monotonic nearest rounding cannot round below that diagonal. There
is no zero-pivot cancellation in this domain. Overflow in division, multiplication,
addition or solving still produces `Range`. Admission does not promise that
all factors, solutions or enclosures are representable, or well conditioned.

`SignTridiagonal::factor_into` returns `SignThomasFactors`. Both public factor
types delegate to one private factor/solve kernel and the same SIMD dispatch.
On the domains' intersection, factor and solution bits agree, including signed
zero. The lifetime/shape/output-failure contracts above apply to both. Only
`ThomasFactors` stores a dominance margin and exposes `certify`.
`SignThomasFactors::certify_residual` returns a distinct `ResidualCertificate`
with only `max_residual()`: the original-matrix interval computation encloses
`max |A*x-rhs|` for any finite candidate, without a forward-error claim.
It can return `Range` even for a finite candidate, and returns zero for n=0.
A solution-error bound for this domain would require separately established
inverse-norm/conditioning evidence; it is not part of this API.

`formal/ln/TridiagonalOps.v` transcribes the admissions, factorization and
substitution, the combined pass, the obstacle sweep with its check, policy
iteration and the certificates over binary64, and the formal gate compares its extraction with the
Rust bit for bit on the internal cross-check corpus (6 000 systems of orders
0–6, including every refusal but `Shape`). On that transcription,
`TridiagonalProofs.sign_pivots` proves that in this domain every computed pivot
is at least its diagonal entry, so factorization refuses only with `Range`.

`Tridiagonal.v` proves exact pivot positivity, positivity of the continuant
recurrence, and monotonic/sign-preserving binary64 nearest-rounding lemmas
that establish rounded pivot positivity for representable diagonals. Flocq's
FLT format includes gradual underflow; its unbounded-exponent real model is
used only while Rust's intermediate finiteness checks succeed. The continuant's
identification with a matrix-library determinant is the standard mathematical
argument above, not a formal matrix determinant theorem here. Signed-zero bit
behavior is fixed by the implementation sequence, the extraction comparison and
cross-target tests; the real-valued proof identifies both zeros. That the Rust
compiler preserves the sequence is an assumption.

## Fixed-order recurrence

Each displayed multiplication, subtraction and division rounds separately to
nearest binary64, ties to even:

    p[0] = d[0]
    c[0] = u[0] / p[0]                     (if n > 1)
    p[i] = d[i] − l[i−1] * c[i−1]
    c[i] = u[i] / p[i]                     (if i < n−1)

    y[0] = rhs[0] / p[0]
    y[i] = (rhs[i] − l[i−1] * y[i−1]) / p[i]
    y[i] = y[i] − c[i] * y[i+1]           (i = n−2 down to 0)

Factorization uses n−1 multiplies, subtracts and divides. A solve uses n divides,
2(n−1) multiplies and 2(n−1) subtracts. There is no factorization in the solve
path. Input finiteness checks are additional linear passes. Factor storage is
8(2n−1) bytes for n>0; output is 8n bytes. The matrix and RHS remain caller-owned.
The handles have only slice descriptors and, for the dominant domain, a margin;
auxiliary stack is O(1).

Underflow, including a rounded zero coefficient or solution component, follows
IEEE binary64 gradual underflow. Signed zero follows the stated operation order.
There is no absolute pivot tolerance. A zero eliminated pivot returns
`ZeroPivot(row)`; a nonfinite factor/intermediate/output returns `Range`. These
are failures of this floating-point algorithm, not proofs that A is singular.
Overflow before cancellation is rejected even if the exact result is finite.
Flushing subnormals or changing the rounding mode is outside the contract.

`Shape` and `NonFinite` failures are detected before writes. Factorization or
solve arithmetic failures can leave partially written buffers; discard those
contents. No factors escape a failed factorization. No operation changes matrix
or RHS entries. Empty operations succeed without indexing a buffer.

## Single-pass admission, factorization and solve

`DominantTridiagonal::factor_solve_into(lower, diagonal, upper, pivots,
normalized_upper, rhs, out)` returns what `new`, `factor_into` and `solve_into`
return in sequence: the same factors, dominance margin, solution bits and
certificate, or the same error. It is for a matrix that changes on every solve.
Separately, those three operations pass over the rows at least four times (finite scans,
dominance bounds, factorization, forward substitution) before back
substitution. The combined route checks shapes, then, for each row, evaluates
the previous row's normalized upper coefficient, the pivot and the forward value,
using the same row-step helpers as the separate routes and so the same
separately rounded operations, together with that row's dominance bound. The
recurrence is latency-bound; the independent bound arithmetic overlaps it.
Back substitution follows. The returned factors keep the margin and accept
further `solve_into`, `solve_many_into` or `certify` calls.

There is no separate finiteness scan. Every entry reaches a checked step:
`d[0]` is tested directly; a later diagonal, lower or upper entry enters its
row's pivot, directly or through the normalized upper, and a nonfinite
normalized upper makes the pivot nonfinite (an infinite or NaN product, including
an infinite lower coefficient times a zero normalized upper, is never cancelled
to a finite value); and each RHS entry enters its forward value. A zero pivot
makes its forward value nonfinite. A nonfinite forward value stays nonfinite
through back substitution, which checks every value it computes (zero times an
infinite value is NaN), and row 0's forward value is tested directly. After row 0
the forward pass therefore checks only the pivots, and it accumulates those
checks without a branch: `x · 0` is a signed zero for finite `x` and NaN
otherwise, so the running sum stays a zero exactly when every pivot is finite.
The forward pass runs to the last row; back substitution follows only if the
sum is zero and every bound is positive. Any nonfinite step, zero pivot or nonpositive bound reruns the
separate sequence, which then supplies the error in its own order (shape,
finiteness, dominance, factorization, then solve). The cost of a
refusal is therefore at most one extra pass. On any error all three buffers may be
partially written and must be discarded; no factors escape.

Tests compare every buffer, solution and certificate bit with the separate
route on 192 generated systems of orders 0–47 at subnormal, unit and 2¹⁰⁰⁰
scales, plus exact zero links and signed zeros. Error tests place NaN and ±∞ in
every coefficient and RHS row, including an infinite lower coefficient behind a
zero link, and cover each shape mismatch, refused rows behind an overflowing
row, precedence of dominance over a short RHS, and factor and solve range
failures. The determinism digest records the combined route beside the
separate one. The tridiagonal mutation gate requires these tests to catch:
- a skipped dominance check;
- ignored or unaccumulated pivot checks;
- an unchecked first diagonal;
- a skipped back substitution;
- a maximum taken in place of the margin's minimum;
- an admission that accepts refused rows or reports the last refused row;
- a predecessor stepping the wrong way.

## Obstacle solves

`solve_obstacle_into(rhs, obstacle, out)`, on every factor type, is the
Brennan–Schwartz sweep for the linear complementarity problem
`min(A x − rhs, x − obstacle) = 0`. It runs the forward recurrence above
unchanged, then the back substitution from row n−1 with each value raised to
its obstacle before the next row consumes it:

    x[n−1] = max(y[n−1], g[n−1])
    x[i]   = max(y[i] − c[i] * x[i+1], g[i])   (i = n−2 down to 0)

`max(v, g)` is `g` when `v < g` and `v` otherwise, so a tie, including signed
zeros, keeps `v`. The added work is n comparisons; storage, errors and
finiteness checks follow `solve_into`, with `obstacle` checked like `rhs`.
With every obstacle below its unconstrained value the bits are `solve_into`'s.

The sweep is the complementarity solution when A is an M-matrix (positive
diagonal, nonpositive off-diagonals, here strictly row dominant) and the
solution's contact set `{i : x[i] = g[i]}` is a final interval of rows
(Brennan and Schwartz 1977; Jaillet, Lamberton and Lapeyre 1990 for the American
put's discretization). A contact set that begins at row 0 is the reversed
system's: reverse the diagonal, swap and reverse the off-diagonals, solve with
reversed `rhs` and `obstacle`, and reverse the output. Any other contact set
makes the sweep's output a vector that is not a solution, so every call checks
its result before returning it.

**Complementarity check.** With `r = A x − rhs` evaluated on the original
matrix, a row at its obstacle (`x[i] = g[i]`) needs `r[i] ≥ −τ[i]` and any
other row `|r[i]| ≤ τ[i]`, else the call returns `NotComplementary(i)` at the
first failing row, with the output holding the unverified sweep (finite and at
or above the obstacle) for a caller's fallback. The bound is

    τ[i] = 5ε (m[i] + |rhs[i]|) + 8η (1 + |l[i]| + |d[i]|)(1 + |x[i−1]| + |x[i]| + |x[i+1]|)
    m[i] = |l[i]| (|x[i−1]| + |c[i−1]| |x[i]|) + |d[i]| (|x[i]| + |c[i]| |x[i+1]|)

with `l` the lower diagonal, `d` the pivots, `c` the normalized upper
diagonal, `m = (|L||U||x|)[i]`, `ε = 2u = 2⁻⁵²` and `η = 2⁻¹⁰⁷⁴`. It is
derived, not tuned. Factorization, forward and back recurrences each round
once or twice per row, so a row whose own and previous back-substitution steps
were not clamped satisfies `|r| ≤ 5.01u m` up to underflow; the residual's own
evaluation adds at most `4.02u (m + |rhs|)`, since `|A| ≤ (1 + u)|L||U|` up to
underflow; and the rounded bound keeps at least `9.99u (m + |rhs|)` of its
`10u = 5ε`. A clamped row over a positive pivot satisfies the lower bound alone,
`r ≥ −(5.02u m + 2.03u |rhs|)` up to underflow, when the previous row was not
clamped. The underflow errors of all of these stay below `8η` times the two
scale sums.

An admitted output is the exact solution of the problem with each `rhs[i]`
moved by at most `2τ[i]`: rows at the obstacle keep `A x ≥ rhs'`, others meet
`A x = rhs'`. Apart from `Range`, and given positive computed pivots (both
admitted matrix domains with a positive diagonal), the check refuses only a row
whose predecessor the sweep raised, and a row at its obstacle only if its exact
residual is also negative.

**Guaranteed admission.** With positive computed pivots, if every row that
follows a raised row (`v < g`) is at its obstacle with exact `A x − rhs ≥ 0`,
the check returns success or `Range`. This holds in particular when the raised
rows form one final block on whose rows `A x − rhs ≥ 0` exactly, and when no row
is raised. The condition is on the computed output `x`.

**A one-sided problem can be refused.** The check judges the rounded sweep, not
the exact problem. Where the exact solution passes within accumulated rounding
error of the obstacle, the sweep can raise a row the exact solution does not
touch, and the following continuation row then misses its bound. With the 41-row
matrix of diagonal `2 + 2⁻³⁰` and off-diagonals −1, `rhs = 0.3`, and an obstacle
only at row 39 just below the exact solution there, the exact contact set is
empty and the call returns `NotComplementary(40)`. This is a refusal, never an
unverified result, and the caller's fallback applies. A problem whose exact
contact set is a final interval is expected to be admitted away from such
near-contact rows; the library does not promise it.

**Measured, not proved** (`scripts/obstacle_refusals/README.md`; each refused
system swept again in exact rational arithmetic).

- *One-sided exercise.* American puts and calls under Black–Scholes, on uniform
  price and log-price grids and on grids stretched toward the strike, with
  constant and two local volatilities, knock-out barriers, implicit Euler and
  Crank–Nicolson steps, 100 to 1600 nodes: none of 5,540,400 solves was
  refused, and no row of an admitted solve used more than 0.30 of its bound.
- *Band exercise.* A put with dividend yield below a negative rate is exercised
  only between two prices, a contact set the sweep does not solve: 66% of its
  solves were refused, and every refusal confirmed was legitimate. Policy
  iteration (below) resolved all 76,649 of them.
- *Constructed.* With an obstacle just below the exact unconstrained solution
  of an ill-conditioned M-matrix, 86% of the rows the rounded solve computed
  below it were refused. The refused residual is then the solve's relative
  error in units of `u`, over about 20, times `τ`: up to `3.3·10¹² τ` at a
  dominance margin of `2⁻⁴⁸`, and never refused while that error stayed within
  `12u`. So no fixed multiple of `τ` admits these problems, and the check is
  kept as it is.

Time-dependent coefficients and other operators were not measured; an
ill-conditioned step matrix moves toward the constructed case.

A nonfinite residual or relative bound is `Range`. The check costs one O(n)
pass over the original coefficients and allocates nothing.

The implementation first tests the residual against the relative term
`b = 5ε (m + |rhs|)`. It still checks both underflow scale sums for finiteness:
an overflowing sum retains `Range`, even when the relative test would admit.
For finite scales, the computed absolute allowance is nonnegative, so IEEE
monotonicity gives `fl(b + allowance) >= b`. A row admitted by `b` is therefore
admitted by the complete bound, with identical decisions and solution bits.
Only a row outside `b` evaluates the original absolute allowance and complete
test, preserving its multiplication order and subnormal rounding.

This short circuit also preserves the complete bound's range check. Each
finite scale is less than `2^1024`; rounding `2^-1071 * matrix_scale` gives at
most `2^-47`, and multiplying by `solution_scale` gives at most `2^977`.
The finite sum `m + |rhs|` is less than `2^1024`, so `b <= 2^975`; their rounded
sum is at most `2^978`, far below overflow. If a scale sum or the relative
term is nonfinite the original full bound is also nonfinite. These bounds
justify evaluation order, not a change to the allowance or acceptance cap.
`Tridiagonal.obstacle_allowance_monotone`, `obstacle_relative_continuation`
and `obstacle_relative_contact` prove the rounded-bound implication, assuming
the relative term is representable and the absolute allowance is nonnegative;
they do not certify the floating-point residual or replace the range argument.
Ordinary accepted rows consequently avoid constructing subnormal allowances.
The unit witnesses cover ordinary continuation/contact rows, both sides of
the exact `16η` subnormal residual boundary, and overflowing scale sums.

### Independent interior rows

After back substitution the check reads a fixed solution. With `simd`
and at least 19 rows, the scalar check visits rows 0 and 1 before dispatch.
Row 1 is the first row whose predecessor could have been clamped, so the
earliest such refusal incurs no vector setup. At order 19 there is space
for two complete groups at the widest supported width after these rows
and before the last endpoint. For width `w` the groups cover
`[2, 2 + w * floor((n - 3) / w))`. The scalar check handles all remaining
rows, including the last one. Short systems and builds without `simd`
retain the original scalar loop with an inlined predicate. The forward and
backward dependencies and the policy update are unchanged.

Lane `j` of a group starting at `i` checks row `r = i + j`. Its neighbours
are `x[r-1]` and `x[r+1]`, the two normalized coefficients are at `r-1`
and `r`, and the lower and upper entries are at `r-1` and `r` respectively.
Since `2 <= r <= n-2`, every load lies in a real row. The residual,
factored magnitude, relative bound and two scales follow the scalar operation
order without contraction. Each lane uses eight multiplies, eleven additions
and one subtraction before testing the bound. No extra workspace is needed.

Accept a lane directly only when the residual, relative bound and both
scales are finite and the residual passes the relative test above.
Comparing the absolute residual and the three nonnegative quantities with
`f64::MAX` excludes infinities and NaNs. Contact requires both ordered
comparisons between the value and its obstacle. This treats opposite zeros
as equal and preserves the two-sided check for a policy iterate below its
obstacle. Visit the remaining lanes in increasing bit order with the scalar
predicate, which alone applies the absolute allowance or reports an error.
Even a whole group requiring replay costs at most one extra check per row.

`TridiagonalObstacle.obstacle_replay` proves that filtering any ordered
list of rows by the model's range and relative tests preserves the scalar
result, including the first refusal and its index. The Rust loads, mask
construction and bit traversal are covered by tests. These include mixed
contacts, the exact subnormal allowance, and a refusal followed by a range
error in the same group.

Tests compare the sweep against enumeration of every contact set, solved
densely, on 4,000 random M-matrix systems of orders 1–9: each orientation whose
contact set is one-sided is admitted and matches, and every two-sided case is
refused in both orientations. A 2,049-row graded system with contact over its
last rows is admitted, and refused once one continuation row's right-hand side
moves by 10⁴ε. The numerical mutation catalog's `skipped-complementarity-check`
fault, which returns the sweep unchecked, must fail the enumeration test.

## Policy iteration

`solve_obstacle_policy_into(rhs, obstacle, pivots, normalized_upper, out)`, on
every factor type, serves contact sets the sweep does not solve: an interior
block of rows, or several. It takes workspace of `n` entries for the policy, one
state per row, and `n − 1` for the policy solve's normalized upper coefficients,
and allocates nothing.

1. Run the sweep. If its result is admitted, return it with a count of 0: the
   bits are `solve_obstacle_into`'s (`policy_keeps_sweep`).
2. Otherwise take as policy the rows the sweep left at their obstacle, with no
   row released, and repeat, at most `max(64, 6n + 1)` times:
   - **Policy solve.** Solve the system whose policy rows are replaced by
     `x = obstacle`, that is by the row `(0, 1, 0)` with the obstacle as
     right-hand side, with the factor and substitution steps of the unmodified
     kernel. A policy row's value is its obstacle.
   - **Acceptance.** If the iterate is at or above the obstacle on every row
     and passes the complementarity check above, on the original matrix and
     its factors, return it with the number of policy solves so far.
   - **Next policy.** A row at its obstacle stays unless its residual is below
     `−τ`; any other row enters if it is below its obstacle, unless it has been
     released three times. A policy row that does not stay is released. If the
     policy does not change, stop.
3. Otherwise return `NotComplementary` at the last iterate's first failing row.

**Why a row is released at most three times.** In exact arithmetic policy
iteration on an M-matrix only raises the iterate (`x^{k+1} ≥ x^k`): every policy
solution lies below the solution, and each change of policy moves it up. A
released row therefore stays at or above its obstacle and is never taken again,
so the limit never acts. In binary64 a row that the solution passes within
rounding of its obstacle can be released, fall just below its obstacle and be
taken again, and the policy can cycle. With the limit each row changes state at
most six times, so the policy stops changing within `6n + 1` policy solves,
which is the loop's limit. The count of three is measured, not derived
(`release_limit_measurement`, an ignored test run by hand). On random
near-degenerate M-matrix systems (orders 3 to 42; obstacles within 16 to 10⁵
ulps of the computed unconstrained solution; dominance margins from 10⁻⁹ to
10⁻³; six families, 739,123 systems that reached policy iteration), allowing one
release refused 1.6 to 3.5 times as many systems as unlimited releases in five
families and 3% more in the loosest; two releases refused 0.2% to 26% more;
three differed in total refusals by at most three per family. Those are net
counts. Paired by input against the previous 64-solve implementation, eight
previous successes became `NotComplementary` and seven previous refusals
became successes across the six families. Neither change occurred in the
76,649 confirmed band-put cases. The one-solve `policy-cost` timing below
does not measure repeated policy updates.

An unrepresentable step or a zero pivot in a policy solve is `Range`. On
`Range` or `NotComplementary` the output and workspace hold no result.

**Proved** (`formal/ln/TridiagonalPolicy.v`, `policy_sound`). A returned vector
is finite, at or above the obstacle on every row, and satisfies the
complementarity conditions on the original matrix within `2τ`: it is the exact
solution of the problem with each `rhs[i]` moved by at most `2τ[i]`, the
sweep's guarantee. The proof rests on the check alone (`checked_sound`: any
finite vector that passes it meets the `2τ` conditions), so it does not depend
on how the iterate was reached.

**Proved: on a Z-matrix only a pinned row is refused**
(`formal/ln/TridiagonalPolicySuccess.v`). For a matrix whose off-diagonals are
nonpositive and whose every row has `|l| + |u| ≤ d` (`z_row`; with strict
dominance, an M-matrix), the check passes a policy solve's iterate, or reports
`Range`, on every row the policy leaves free (`policy_free_row`). Only a
pinned row can therefore fail the residual check (`policy_refusal_pinned`).
The separate obstacle check can reject a rounded iterate even if the policy
is the exact contact set: in the 41-row example above the exact all-free
solution is above its obstacle, but the computed all-free solution is below it.

The iterate uses the pinned factors; the check uses the original factors.
For a free row, `pinned_M` proves
`(1 − u) M_p ≤ (1 + u) M_o + h (4 S_o + S_p)`, where `M` is the factored
magnitude `m[i]`, `S` is the underflow scale product, `p` and `o` denote
pinned and original factors, and `h = η/2`. With `pinned_S`, this bounds the
free row's residual inside the original allowance (`free_row_admitted`).

**Proved: success on a nondegenerate M-matrix problem**
(`formal/ln/TridiagonalPolicyDomain.v`, `policy_succeeds`). Let the matrix be a
strictly dominant Z-matrix, with margin `μ[i] = d[i] − |l[i]| − |u[i]| > 0` and
row size `s[i] = |l[i]| + d[i] + |u[i]|`, and let `x*` be the exact solution of
the obstacle problem with residual `r* = A x* − rhs`. Write

    R(s, X) = 6u s X + 20η (1 + s)(1 + X)
    T[i]    = 40u s[i] X + 20u |rhs[i]| + 50η (1 + s[i])(1 + X)

with `u` and `η` as above. Take any `X` and `E` with, on every row,

- `|g[i]| ≤ X` and `|rhs[i]| + R(s[i], X) ≤ μ[i] X`, which bounds every
  policy solve's values by `X` (`iterate_bounded`), and
- `R(s[i], X) ≤ μ[i] E`, which bounds how far a policy solve can lie above `x*`
  (`error_above`).

If every row of `x*` is clear of degeneracy, either at its obstacle with
`r*[i] > (|l[i]| + |u[i]|) E + R(s[i], X)`, or above it with
`x*[i] − g[i] > E` and `μ[i] (x*[i] − g[i]) > T[i]`, then
`solve_obstacle_policy_into` returns a vector, or `Range` if an intermediate
value overflows. With `policy_sound` that vector carries the `2τ` guarantee.
The smallest `X` is about `max(‖g‖, max |rhs[i]| / μ[i])`, and `E` about
`6u κ X` with `κ = max s[i] / μ[i]`. So a row above its obstacle needs a gap of
roughly `40u κ X`, and a row in contact a residual of roughly `6u κ X` times
its off-diagonal size.

The proof follows the policy, not exact arithmetic:

- The check passes every free row of an iterate (`policy_free_row`).
- A row of the exact contact set that the policy holds keeps a positive
  residual, and one it leaves free falls below its obstacle (`contact_held`,
  `contact_taken`). From the first policy solve on, the policy holds the
  contact set and never releases a row of it.
- While the policy holds more, the row where the iterate lies lowest relative
  to `x*` is one the solution leaves free, and its residual is below the
  check's bound (`release_exists`), so it is released.
- At the contact set the iterate is accepted (`accepted_free`).
- Each change of policy lowers a measure that the loop's limit of `6n + 1`
  exceeds (`step_lowers`, `loop_succeeds`).

**How much of the measured workload the domain covers.** The hypotheses ask
every row to be clear of degeneracy, and a typical option grid has rows that
are not. On the 76,649 band-put refusals below, with the returned vector
standing in for `x*` (`domain_ratio` in `scripts/obstacle_refusals/README.md`;
an estimate, not a proof), the hypotheses hold for 19,682 (26%) and fail
clearly for 55,858. Every failure is at a row degenerate both ways, with gap
and residual each within twice what the theorem needs; the far-field node,
where the put is worth about 10⁻⁹⁰ over a payoff of 0, is the usual one. With
those rows set aside, all 76,649 clear the remaining hypotheses. The theorem
does not cover such rows: one can be released and taken again, and its share
of the proof's error bound can exceed the check's tolerance.

**Proved: success with row-local bounds, including zero-payoff rows**
(`TridiagonalPolicyBarrier.barrier_policy_succeeds`). On the same nonempty
strictly dominant Z-matrix, the exact solution need not be known. Choose `X`
satisfying the scale conditions above, a feasible vector `y ≥ g`, and
nonnegative vectors `U,D`. Write `r = A y − rhs` and `R[i] = R(s[i], X)`.
The following inequalities suffice:

- On every row, `(A U)[i] ≥ R[i] − r[i]`.
- On a designated contact row, `y[i] = g[i]` and
  `r[i] > R[i] + |l[i]| U[i−1] + |u[i]| U[i+1]` (omit absent neighbours).
- On every other row, `(A D)[i] ≥ T[i] + r[i]` and `y[i] − D[i] ≥ g[i]`.
  The latter gap check is unnecessary for a zero floor in a prefix `[0,k)`
  where the obstacle is nonnegative and each RHS is either nonnegative or
  rounds to zero when divided by its **original computed pivot** (binary64,
  nearest, ties to even). If `0 < k < n`, the right boundary must satisfy
  `y[k] − D[k] ≥ 0` too.

`U` bounds every finite policy iterate above by `y + U`. In particular the
loop takes each designated contact on a policy update and never releases it.
`D` is needed only if an update would leave the policy unchanged. Then the
designated contacts are pinned, every pinned row passes its check (otherwise
it would release), and a free row passes or reports `Range`. If the check
passes, the minimum principle gives `x ≥ y − D`. On the protected prefix the
Thomas recurrence preserves nonnegativity, even through underflow to signed
zero. No row is below its obstacle, so that iterate is accepted. Every actual
policy change uses up part of the existing finite release budget. Hence the
bounded loop returns a vector or `Range`; a returned vector has the same `2τ`
guarantee. This argument does not require the policy to equal an exact contact
set.

Why the original pivot suffices: pinning a row sets its normalized upper to
zero. On a subsequent free row, a larger (less negative) previous normalized
upper gives a larger or equal pivot, since the lower coefficient is
nonpositive. Dividing the nonpositive upper by that pivot keeps its normalized
upper at least the original's. These inequalities survive each separate
rounding (`free_pivot_lower`). With a nonnegative previous forward value the
rounded numerator is at least the representable RHS. If that RHS is negative
but its quotient by the original pivot rounds to `−0`, the new numerator and
the free pivot cannot produce a negative nonzero forward value. A pinned row
instead uses the nonnegative obstacle. This tests the pivot, not the diagonal,
and does not treat a negative subnormal result as zero.

The [reference harness](../scripts/obstacle_refusals/README.md) found
witnesses on all 76,649 confirmed band-put refusals. Six order-1,600 cases
needed the rounded prefix condition: at row 1 (zero-based), the obstacle is
zero and the RHS is `−3η`. Dividing by the original pivot (about 7.22) rounds
to `−0`. The harness uses the returned vector to propose `y`, checks the
barrier inequalities with exact dyadic arithmetic, and tests the prefix
division in binary64. Coq proves the implication from those conditions, not
the harness or a success rate for other systems. Neither the theorem nor the
experiment rules out `Range` on all inputs.

Outside the proved domains success is not promised. In exact arithmetic policy
iteration on an M-matrix reaches the solution in finitely many steps (cited:
Howard's algorithm for a monotone linear complementarity problem). In binary64
that is tested and measured:

- Tests compare it with enumeration of every contact set on 4,000 random
  M-matrix systems of orders 1–9 whose obstacles meet the solution on interior
  blocks: every case is solved, in at most 9 policy solves, with the sweep's
  bits wherever the sweep is admitted.
- On the refusals of the measurement above: all 76,649 confirmed legitimate
  refusals of the band-exercise put were resolved, 91% in one policy solve and
  at most 38, and each accepted vector met the `2τ` statement in exact
  arithmetic. Of 40,332 constructed near-contact refusals on ill-conditioned
  matrices, 34,339 were resolved; the rest alternate between a pinned row whose
  residual is below `−τ` and a released row below its obstacle, and need a more
  accurate solve than the binary64 recurrence. Those cases all lie outside
  the domain of `policy_succeeds`. Each puts one obstacle at the exact solution
  rounded down, so the row's gap is below `2u |x*[i]| <= 2u X`, while the domain
  asks for more than `E >= 6u X`.
- Tests place every row just inside that domain
  (`policy_iteration_succeeds_just_inside_its_proved_domain`, in the reference
  harness). The exact solution is chosen first, in small dyadics, and the
  obstacle and right-hand side are set from it so that each row clears its
  margin by less than an eighth, the nearest by 0.1%. All 75 systems (orders 6 to 160, margins
  down to about `2^-22`, three data scales) are solved within the `2τ`
  statement in exact arithmetic, and wherever the policy decides, its contact
  set is the exact one.

**Cost.** One sweep, then per policy solve one factorization and substitution
and two passes of the check's row arithmetic. On one aarch64 host a refused
sweep took 11.5 ns per row and the whole route with one policy solve 28 ns per
row, at orders 100 to 1600 (`obstacle-refusals policy-cost`). A local
measurement, not a guarantee.

## SIMD across right-hand sides

Both factor types expose `solve_many_into(rhs_count, rhs, out)` to solve multiple RHSs
against the same factors. Slices have exactly `n * rhs_count` entries, interleaved
by row: `(row, column)` lives at `row * rhs_count + column`. This layout permits
contiguous lane loads/stores without allocation or packing inside the API.
Factorization is still performed once, using the scalar API. Certification is
still per vector; callers can gather a column into their own storage to certify it.
Different matrices require separate factor objects and calls.

With `simd`, the existing safe lane layer executes independent RHS columns on
SSE2 (2 lanes), AVX2 (4), AVX-512F (8), or ARM NEON (2). With `std`, availability
is detected at runtime; otherwise target features determine availability.
Dispatch cascades from wider to narrower available backends, then uses scalar
code for the final column. Without SIMD, every column uses the scalar recurrence.
No rows are parallelized, and no reciprocal or FMA replaces a scalar operation.
There are no padded lanes whose artificial values might cause a range failure.

The per-lane equivalence argument is induction on the forward row, followed by
reverse induction on the backward row: a lane starts with the same RHS/pivot,
then applies the same separately rounded multiply, subtract and divide to the
same previous lane value and shared coefficients. The row-interleaved address
maps only that RHS into its lane. Thus every successful column has exactly the
`solve_into` bits, including signed zero and gradual underflow. Existing lane
primitive contracts supply the arithmetic premise. This is a source-level
argument, and `formal/ln/LaneTridiagonal.v` proves it over a model of the lane
kernel (`lane_solve_some`, `lane_solve_none`, `tridiagonal_batch_ok`: every
choice of chunk widths, with the scalar finish). The interleaved addressing and
that the Rust cascade is such a choice are checked by comparison and
forced-backend tests, not proved. The appropriate domain certificate applies
to each finite column independently, without a new accuracy claim.

Dimensions use checked multiplication. Shape and nonfinite-input errors leave
the entire output untouched. Any nonfinite intermediate lane returns `Range`;
all output must then be discarded, because partial writes and traversal order
can differ by backend. Zero RHSs or zero rows succeed with empty slices. Total
work is O(n * rhs_count), output is 8*n*rhs_count bytes, and auxiliary storage
is bounded by the backend width. Shared factor storage does not grow with the
batch size. The API does not allocate or change any scalar entry point's bits.

Exact manufactured systems test distinct columns and row boundaries. Independent
rational fixtures check batched solutions against their exact bounds. Forced
backend tests compare scalar bits at short, full-width and remainder sizes,
including mixed signs, subnormals and range failures. The benchmark's `--batches`
mode compares the batched API with independent scalar calls on the same RHSs;
both interleaved and column-contiguous layouts are prepared before timing, so
packing costs are excluded and must be measured separately by consumers that
need conversion. SIMD implementation is not a native speedup claim.

## Numerical certificate

`solve_into` returns a finite fixed-order approximation on success. It does not
by itself promise a useful error bound. `ThomasFactors::certify(rhs, candidate)`
separately supplies an absolute bound for **any** finite candidate x, whether
produced by this solver or elsewhere. Using the exact binary64 input values as
real numbers, it encloses each point product with the predecessor and successor
of its rounded value, then combines these finite intervals with `FiniteInterval`
sums and subtraction. A point product needs one multiply, rather than four
identical interval corners; it has the same enclosure. Let ρ be the largest
absolute residual endpoint. Then:

    max_i |(A*x − rhs)[i]| ≤ ρ
    max_i |x[i] − x_exact[i]| ≤ ρ / m

The returned solution bound is `next_up(round_nearest(ρ/m))`. Direct division
avoids an unnecessary reciprocal overflow for a tiny m. Outward neighbours
account for underflow and cancellation; the result is conservative, not tight.
The empty certificate is exactly (0,0). Any unrepresentable finite interval
endpoint or final bound returns `Range`, even if x itself is finite.

The first inequality is also an **absolute RHS backward-error bound**: x solves
`A*x = rhs + r` with `max |r| ≤ ρ`. It is not a componentwise relative backward
error or a condition-number estimate. A small residual need not imply a small
solution error when m is small. Consumers must compare the returned bound to
their own absolute error budgets; they must not interpret success as acceptance.
Certifying every solve costs another O(n) pass and is measured separately.

To derive the second inequality, set e=x−x_exact and choose a row k attaining
`E=max |e[i]|`. Triangle inequalities give

    |(A*e)[k]| ≥ (|d[k]| − |l[k−1]| − |u[k]|) E ≥ m E.

Thus E≤ρ/m. The same argument with zero residual proves a zero nullspace;
finite-dimensional square-matrix injectivity gives existence and uniqueness.
This argument requires no relative-error model or normal-only arithmetic and
does not depend on the accuracy of the Thomas recurrence.

These are proved on the transcription (`formal/ln/TridiagonalProofs.v`, over
`formal/binary64/Tridiagonal.v` and the interval operations of
`IntervalOps.v`):

| Claim | Theorem |
| --- | --- |
| an admitted nonempty matrix's margin is finite, positive and at most every row's exact margin | `dominant_sound` |
| every exact pivot of such a matrix exceeds `\|u[i]\|` by the margin, and the system has an exact solution | `pivot_bound`, `exact_solution` |
| a successful residual certificate bounds every row's exact residual, for any matrix of the right shape with finite entries | `certify_residual_sound` |
| a successful certificate also bounds the candidate's distance to every exact solution | `certify_sound` |
| `factor_solve_into` returns what `new`, `factor_into` and `solve_into` return in sequence | `factor_solve_is_separately` |
| an obstacle output is finite and at or above the obstacle; with no value below its obstacle it is `solve_into`'s | `sweep_above`, `sweep_free` |
| an admitted obstacle output meets both complementarity conditions on the original matrix within `2τ` | `obstacle_sound` |
| apart from `Range`, only a row after a raised one is refused, and a contact row only with a negative exact residual | `obstacle_refusal` |
| where every row following a raised one is at its obstacle with a nonnegative exact residual, only `Range` can refuse | `obstacle_admitted` |
| computed pivots are positive in both admitted domains with a positive diagonal | `dominant_pivots`, `sign_positive` |

The obstacle theorems are in `formal/ln/TridiagonalObstacle.v`. The theorems do
not model caller buffers or their partial contents on failure, and promise no
success. Cited, not machine-checked: that the exact sweep solves an M-matrix
problem whose contact set is a final interval (Brennan and Schwartz; Jaillet,
Lamberton and Lapeyre). Tested only: admission of one-sided problems. The
batched right-hand-side recurrence is proved (`formal/ln/LaneTridiagonal.v`); the Rust
chunk cascade and addressing are compared and tested, not proved.

## Independent evidence and alternatives

`generators/tridiagonal_reference.py` uses exact Python `Fraction` arithmetic
and dense Gauss–Jordan elimination with row pivoting, independently of Thomas.
It generates exact rational solutions for generic systems and exact manufactured
solutions for the long case. The reference tests compare returned certificates
to exact integer arithmetic, without a rounded test tolerance. Tests cover
empty/single/short/long cases, mixed signs, subnormal and power-of-two scaling,
near-dominance, unequal row scales, repeated RHSs, unsupported/singular inputs,
NaN/infinity, signed zero, and range failures. Compile-fail examples enforce
matrix/factor immutability. The determinism corpus records solutions,
certificates and admission/solve errors across targets and feature configurations.

`generators/tridiagonal_sign_reference.py` adds independently constructed
opposite-sign systems, triangular/zero links, alternating link directions,
extreme scaling and exact manufactured non-dominant systems up to 401 rows.
The reference suite checks arbitrary-candidate residuals with exact arithmetic
and exact manufactured solution values. Forced SIMD tests exercise both domains;
compile-fail tests prevent using dominance certification on sign-domain factors.
No consumer fixtures or private audit data are included.

The established general alternative is LAPACK's pivoted
[DGTTRF/DGTTRS](https://netlib.org/lapack/lug/node38.html), with row pivots and a
second superdiagonal. It supports matrices outside the domain here; it does not
return this certificate or promise the same bits. LAPACK 3.12.1 is a diagnostic
performance comparator, not an accuracy-equivalent parity gate. The normalized
Thomas baseline has matching arithmetic but fewer checks and no certificate.
Dense LU from faer is a different complexity/cost comparison, and is not added
as a runtime dependency. Parallel cyclic reduction changes operation order;
reciprocal pivots change rounding. Neither is part of this API.

The recurrence is adapted from the original MIT MorphIQ Risk kernel at
`100880f67b9da1c66e9a9d03ba9e1a5ad876eb5c`, with factor/solve separation,
compact off-diagonals, explicit domain/range checks and a separate certificate.
The crate's `THIRD_PARTY_NOTICES.md` records the exact source, hash and license.
No later private consumer implementation or data is included. The error-bound
derivation above is self-contained; see also R. S. Varga,
[*Matrix Iterative Analysis*, 2nd ed., Springer (2000)](https://link.springer.com/book/10.1007/978-3-642-05156-2)
for background on matrix properties and iterative methods.

Native performance protocols, raw samples and qualification belong to #152
under performance epic #149. Implementation and release tracking belong to #219
and its pull request. Consumer adoption requires separate
qualification of matrix coverage and composed numerical error.

The existing `bench-tridiagonal` tool accepts
`--sign-one ORDER KIND METHOD CALLS RHS_COUNT`. Kinds `sign`,
`sign-intersection` and `sign-subnormal` cover non-dominance, the common domain
and subnormal scaling. `sign-alternating` reverses every second link pair,
`sign-triangular` uses a zero upper diagonal and a diagonal of two, and
`sign-large` scales the original sign workload by $2^{1010}$. Methods
separate admission, factorization, single solves,
batched solves, residual certification, certified solves, factor-plus-RHS groups,
copy control and the historical recurrence (`legacy`, excluding tiny pivots).
Input/layout construction and correctness checks precede timing; the tool's
single-cell output alone is not qualification. On `sign-intersection`, its
existing `--one` mode uses the same coefficients with dominant admission;
certificate comparisons must distinguish residual-only work from the dominant
solution-error bound. Packing and consumer cache costs remain separately owned.

`scripts/bench_tridiagonal_domains.py BINARY sign` compares prepacked copies
of a single RHS against repeated scalar solves with the same factor. The
`refusal` campaign uses `sign-refusal` to measure a same-sign final link,
a short RHS buffer, a nonfinite last entry and overflow in the last column
on the first division. Each expected error is checked before timing.
These compare rejection costs only. The `unpivoted` campaign uses the
general entry below. All three campaigns retain an order-specific copy
control and use a fresh process per sample. Pass their CSV output to
`scripts/summarize_tridiagonal_bench.py`.

### Native Linux ARM comparison

[`bench_tridiagonal_axion.sh`](../scripts/bench_tridiagonal_axion.sh) is a
guest workload for a fresh Debian 12 ARM64 benchmark VM with four vCPUs.
The launcher supplies an absolute evidence directory as the first argument
and sets `MORPHIQ_SOURCE_ARCHIVE` to a gzip-compressed tar of the pinned
source. The archive contains the workspace manifests, library and lane
crates, digest crates, reference harness and tridiagonal scripts.
Keep the release library fixed when adding an unpublished benchmark.
For example, from a tree with the measured library and harness together,
prepare the archive under ignored build output.

```sh
mkdir -p target
git archive HEAD Cargo.toml Cargo.lock crates/morphiq-numerics \
  crates/morphiq-numerics-arch crates/digest crates/digest-embedded \
  crates/reference/Cargo.toml crates/reference/src 'scripts/*tridiagonal*' \
  > target/tridiagonal.tar
gzip -n target/tridiagonal.tar
```

On the fresh guest, with the archive and script copied to the home directory,
run the following as a user with passwordless sudo for package installation
and profiling. The script installs its build and measurement tools there.

```sh
mkdir "$HOME/evidence"
MORPHIQ_SOURCE_ARCHIVE="$HOME/tridiagonal.tar.gz" \
  bash "$HOME/bench_tridiagonal_axion.sh" "$HOME/evidence"
```

Rust 1.97.1 uses release defaults for the original scalar, dependent-chain,
independent-system and LAPACK comparisons. Batches and checked-domain
comparisons enable `simd,std`. Pin the workers to guest CPU 2. Outside
timing, count packed divides in the actual executable for each width,
check exact residuals and refusal cases, and collect allocation and
profile evidence. Record unavailable guest telemetry.

Each pair calibrates on 16 calls per side, warms up once and records 21
ABBA rounds. Compare the two means within each round. Report the median
ratio and the sixth and sixteenth ordered ratios (nominal 97.34% coverage
under independence). Flag relative IQR above 10% on either side or absolute
copy-control drift above 5% between the first and last ten samples. Check
contention before one repeat. When repeating a full pass, replace only
flagged family/order groups and retain both attempts. Group all interface
phases at the same order together. An unstable repeat
leaves the group unqualified. Check the complete set of cells separately
from the summary tool's per-cell checks.

### Fresh spline systems

`bench-tridiagonal --splines` times dominant systems whose matrix changes on
every call: the interior system of a natural cubic spline in the textbook
second-derivative form, with diagonal `2*(x[i+1]−x[i−1])`, off-diagonal
spacings and slope-difference right-hand sides on synthetic dyadic knots.
Kinds `spline-uniform`, `spline-irregular` (integer gaps 1–8 from a fixed
generator) and `spline-graded` (spacings 1 and 2⁻²⁰) are exactly constructed
and strictly dominant. Method `fresh` times admission, factorization and
`rhs_count` single solves per call; `fresh_batched` times admission,
factorization and one `solve_many_into` over `rhs_count` columns. Method
`combined` times `factor_solve_into` followed by `rhs_count − 1` further
solves. These pair with `legacy`, the fused factor-and-forward recurrence, and
with `reused`, `admit` and `copy_control` for the same orders and RHS counts;
`combined` also pairs with `fresh`. Before timing, every kind's `qualify` step
checks that `combined` matches the separate route bit for bit.
In the single-process `--splines` sweep, buffer placement left by earlier
kinds changed some cells by up to about 3× against fresh-process runs of the
same cell. Decision measurements therefore use
`scripts/bench_tridiagonal_splines.py BINARY [CPU]`, which runs each
calibration, warm-up and retained ABBA sample as a fresh `--one` process
(pinned with `taskset` when a CPU is given), using the same pairs and the
`summarize_tridiagonal_bench.py` format. Bit equality
with `legacy` is checked before timing, including `--one` runs of these kinds.
Building the system from knots and evaluating the spline are consumer work,
excluded from every timed interval, so these cells do not qualify a consumer
by themselves.

## General checked unpivoted contract

`UnpivotedTridiagonal` admits only compact shapes and finite coefficients. It
imposes no global matrix class. `factor_into` shares the exact private recurrence
with both strong APIs and returns `UnpivotedThomasFactors` only when every
computed pivot is finite/nonzero and every normalized upper entry is finite.
Negative pivots and zero original diagonals are permitted. Empty matrices work.
This does not establish exact nonsingularity or numerical stability. Even an
exactly nonsingular matrix such as [[0,1],[1,1]] is refused at its leading pivot.
There is no pivoting, automatic fallback, reciprocal substitution or new kernel.

`solve_into` and `solve_many_into` share the same checked scalar/SIMD substitution;
all output entries are finite on success. Range failure invalidates the output,
whose partial contents are not specified. Shape/nonfinite RHS failures leave
output unchanged. Shape/finite checks precede arithmetic; factor shape failures
leave buffers unchanged and arithmetic failures cannot produce a factor object.
The cost is O(n) admission/factorization/solve, O(n*count) for batches, no
allocation, and caller storage of n pivots plus n-1 normalized upper entries.

`min_abs_pivot()` scans the immutable computed pivots in O(n) without allocation,
returning `None` for an empty system. Absolute value and selection are exact on
finite values. The minimum is positive; comparison to a caller's positive floor
is equivalent to comparing each computed pivot. It is scale-dependent, not a
condition estimate, exact-pivot bound or proof of nonsingularity. No floor is
imposed by this generic API.

`certify_residual` uses the same original-coefficient interval computation and
`ResidualCertificate` as the sign API, with no solution-error certificate. Its
residual enclosure and backward-error interpretation require no matrix sign or
dominance assumption: with r=A*x-b and b'=b+r, A*x=b', and max|b'-b|<=rho.
Small residual does not imply small solution error. Certificate range refusal
can occur after a successful finite solve. Existing dominance/sign contracts and
operation order are unchanged.

`generators/tridiagonal_unpivoted_reference.py` independently constructs mixed
links, negative pivots, zero diagonals, exact manufactured long systems and an
exact nonsingular refusal witness. Dense pivoted rational Gauss-Jordan supplies
exact solutions; manufactured solutions are independently checked by exact A*x.
Reference tests check arbitrary-candidate residual enclosures against exact
integer arithmetic and the dyadic manufactured solutions exactly, without an
accuracy tolerance. The determinism corpus includes general factors, batched
results, residuals and pivot minima. Compile-fail tests prevent mutable factor
reuse and claiming the dominance-only certificate.

`bench-tridiagonal --unpivoted-one ORDER KIND METHOD CALLS [RHS_COUNT]` measures the general
API on public synthetic workload definitions. Kind `unpivoted` uses mixed
links and alternating negative/positive exact pivots outside the strong domains.
Methods `admit`,
`factor` (including admission), `factor_only` (already admitted), `minimum`,
`solve`, `residual`, `copy_control`, `total` (including
admission, factorization, a benchmark caller's pivot floor and solve), and
`legacy` expose the extra validation/storage passes. Result-bit checks precede
timing. These successful finite-domain modes exclude the legacy baseline's
subnormal-pivot refusals and do not qualify performance by themselves.

The `reuse` campaign of `scripts/bench_tridiagonal_domains.py` uses the
optional positive RHS count (default one) for `total` and `legacy`.
For each group, `total` admits and factors the matrix and checks the
pivot floor once, then performs that many sequential scalar solves.
`legacy` repeats elimination with every solve. Both replay the same
input vector. This measures reuse of fixed factors and excludes matrix
comparison, cache lookup and any dependency between successive RHSs.

The shared scalar recurrence traverses the validated coefficient and factor
slices with safe iterators. Forward substitution carries the preceding forward
value; backward substitution carries the next solved value. Contiguous solves
and scalar batch columns use the same helpers, with unchanged separately rounded
multiply/subtract/divide operations. Matrix and RHS finite admission finish
before any factor/output writes; within each slice, admission accumulates all
finite predicates without short-circuiting, permitting vectorized scans. Invalid
input still leaves caller storage unchanged. Range failure still invalidates
partial output.

The unpivoted minimum-pivot diagnostic reduces positive finite absolute pivots
with ordered comparisons. The private validated factors exclude NaNs, infinities
and zero pivots, so the reduction needs neither NaN selection nor signed-zero
selection. Empty factors still return `None`; no minimum metadata or additional
per-factor storage is introduced.

## Assurance

Labels and the assumptions every proof makes: [assurance.md](assurance.md).

| Guarantee | Level | Theorem or evidence | Assumes |
| --- | --- | --- | --- |
| dominance margin admission | proved | `TridiagonalProofs.dominant_sound`, `row_sound`, `pivot_bound` | — |
| sign domain: pivots and refusals | proved | `TridiagonalProofs.sign_pivots`, `TridiagonalObstacle.sign_positive` | — |
| the certificates bound the residual and error | proved | `TridiagonalProofs.certify_residual_sound`, `certify_sound` | — |
| obstacle sweep properties | proved | `TridiagonalObstacle.sweep_above`, `sweep_free`, `obstacle_sound`, `obstacle_refusal`, `obstacle_admitted` | — |
| the sweep solves the problem when the contact set is a final interval | cited | Brennan–Schwartz; Jaillet, Lamberton and Lapeyre | — |
| batched columns return the scalar solutions or refuse as one does | proved (driver segmentation tested) | `LaneTridiagonal.tridiagonal_batch_ok` | — |
| error indices, one-row and empty admission, `min_abs_pivot`, buffers on failure | tested | unit tests | — |
| how often the obstacle check refuses a problem the exact sweep solves | tested | the measurement under Obstacle solves; no rate is promised | — |
| a vector returned by policy iteration is at or above the obstacle and within `2τ` of complementarity; the sweep's bits where the sweep is admitted | proved | `TridiagonalPolicy.policy_sound`, `checked_sound`, `policy_keeps_sweep` | — |
| on a Z-matrix, the check refuses a policy iterate only on a row the policy pins | proved | `TridiagonalPolicySuccess.policy_free_row`, `policy_refusal_pinned` | nonpositive off-diagonals, `\|l\| + \|u\| ≤ d` |
| policy iteration returns a vector (or `Range`) when the exact solution is clear of degeneracy | proved | `TridiagonalPolicyDomain.policy_succeeds`, `loop_succeeds`, `release_exists`, `error_above` | strictly dominant Z-matrix; the margins under Policy iteration |
| policy iteration returns a vector or `Range` given row-local bounds, without a strict gap on a sign-protected zero floor | proved | `TridiagonalPolicyBarrier.barrier_policy_succeeds`, `fixed_policy`, `policy_prefix_sign` | the row and prefix conditions under Policy iteration |
| policy iteration returns a vector elsewhere | tested | enumeration tests and the measurement under Policy iteration; convergence in exact arithmetic is cited | — |
