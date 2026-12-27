//! Refusal measurements for `solve_obstacle_into` (issue #393).
//!
//! `put` time-steps American options on a declared grid matrix and counts the
//! solves the complementarity check refuses. `adversarial` places obstacles
//! just below the exact unconstrained solution of ill-conditioned M-matrices.
//! `witness` replays the documented 41-row refusal.
//!
//! Every refused system is solved again in exact dyadic-rational arithmetic
//! (integers, fraction-free continuants), and the exact candidate is checked
//! against the complementarity conditions themselves. A refusal is *spurious*
//! when the exact Brennan-Schwartz sweep solves the problem, and *legitimate*
//! when it does not. Procedure and declared matrix:
//! `scripts/obstacle_refusals/README.md`.
use morphiq_numerics::elementary::{asinh, exp, ln, sqrt};
use morphiq_numerics::linalg::tridiagonal::{DominantTridiagonal, Error};
use num_bigint::{BigInt, Sign};
use num_traits::{One, ToPrimitive, Zero};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

// ---------------------------------------------------------------------------
// Exact dyadic rationals: m * 2^e.

#[derive(Clone, Debug)]
struct Dy {
    m: BigInt,
    e: i64,
}

impl Dy {
    fn one() -> Self {
        Dy {
            m: BigInt::one(),
            e: 0,
        }
    }

    fn from_f64(x: f64) -> Self {
        assert!(x.is_finite());
        let bits = x.to_bits();
        let field = ((bits >> 52) & 0x7ff) as i64;
        let fraction = bits & ((1 << 52) - 1);
        let (mantissa, e) = if field == 0 {
            (fraction, -1074)
        } else {
            (fraction | (1 << 52), field - 1075)
        };
        let m = BigInt::from(mantissa);
        Dy {
            m: if bits >> 63 == 1 { -m } else { m },
            e,
        }
        .norm()
    }

    // An odd mantissa, so an exact quotient divides mantissas exactly.
    fn norm(mut self) -> Self {
        match self.m.trailing_zeros() {
            None => self.e = 0,
            Some(0) => (),
            Some(zeros) => {
                self.m >>= zeros;
                self.e += zeros as i64;
            }
        }
        self
    }

    fn mul(&self, other: &Dy) -> Dy {
        Dy {
            m: &self.m * &other.m,
            e: self.e + other.e,
        }
    }

    fn sub(&self, other: &Dy) -> Dy {
        let e = self.e.min(other.e);
        Dy {
            m: (&self.m << (self.e - e) as u64) - (&other.m << (other.e - e) as u64),
            e,
        }
    }

    fn add(&self, other: &Dy) -> Dy {
        let e = self.e.min(other.e);
        Dy {
            m: (&self.m << (self.e - e) as u64) + (&other.m << (other.e - e) as u64),
            e,
        }
    }

    fn sign(&self) -> i32 {
        match self.m.sign() {
            Sign::Minus => -1,
            Sign::NoSign => 0,
            Sign::Plus => 1,
        }
    }

    // `self / divisor`, known to be a dyadic rational.
    fn div_exact(&self, divisor: &Dy) -> Dy {
        let quotient = &self.m / &divisor.m;
        assert!(
            (&quotient * &divisor.m) == self.m,
            "quotient is not a dyadic rational"
        );
        Dy {
            m: quotient,
            e: self.e - divisor.e,
        }
    }
}

fn scale2(mut x: f64, mut k: i64) -> f64 {
    let big = f64::from_bits((1023 + 1000) << 52);
    let small = f64::from_bits((1023 - 1000) << 52);
    while k > 1000 {
        x *= big;
        k -= 1000;
    }
    while k < -1000 {
        x *= small;
        k += 1000;
    }
    x * f64::from_bits(((1023 + k) as u64) << 52)
}

// `n / d` to 53 bits, truncated toward zero: the floor of a positive value.
fn ratio_trunc(n: &Dy, d: &Dy) -> f64 {
    if n.m.is_zero() {
        return 0.0;
    }
    let negative = (n.m.sign() == Sign::Minus) != (d.m.sign() == Sign::Minus);
    let (a, b) = (n.m.magnitude(), d.m.magnitude());
    let shift = (64 + b.bits()).saturating_sub(a.bits());
    let quotient = (a << shift) / b;
    let drop = quotient.bits() - 53;
    let top = (&quotient >> drop).to_u64().expect("53 bits");
    let value = scale2(top as f64, n.e - d.e - shift as i64 + drop as i64);
    if negative { -value } else { value }
}

// ---------------------------------------------------------------------------
// The exact sweep and the exact complementarity conditions.

struct Exact {
    // Leading principal minors: `d[k]` is the determinant of the first k rows.
    d: Vec<Dy>,
    // `x[k] = numerator / d[index]`; a raised row has index 0 (`d[0] = 1`).
    x: Vec<(Dy, usize)>,
    contact: Vec<bool>,
    // The first row at which the exact sweep's result is not a solution.
    bad_row: Option<usize>,
}

impl Exact {
    fn solves(&self) -> bool {
        self.bad_row.is_none()
    }

    fn value(&self, k: usize) -> f64 {
        ratio_trunc(&self.x[k].0, &self.d[self.x[k].1])
    }

    // `x[k] - reference`, to 53 bits.
    fn minus(&self, k: usize, reference: f64) -> f64 {
        let (numerator, index) = &self.x[k];
        let d = &self.d[*index];
        ratio_trunc(&numerator.sub(&Dy::from_f64(reference).mul(d)), d)
    }
}

/// Brennan-Schwartz in exact arithmetic, for a matrix with positive leading
/// minors. With `obstacle` absent no row is raised.
fn exact_sweep(
    lower: &[f64],
    diagonal: &[f64],
    upper: &[f64],
    rhs: &[f64],
    obstacle: Option<&[f64]>,
) -> Exact {
    let n = diagonal.len();
    let f = Dy::from_f64;
    // d[k+1] = diagonal[k] d[k] - lower[k-1] upper[k-1] d[k-1].
    let mut d = vec![Dy::one()];
    // y[k] = (forward value k) * d[k+1], a dyadic rational.
    let mut y: Vec<Dy> = Vec::with_capacity(n);
    for k in 0..n {
        let mut next = f(diagonal[k]).mul(&d[k]);
        let mut forward = f(rhs[k]).mul(&d[k]);
        if k > 0 {
            next = next.sub(&f(lower[k - 1]).mul(&f(upper[k - 1])).mul(&d[k - 1]));
            forward = forward.sub(&f(lower[k - 1]).mul(&y[k - 1]));
        }
        let next = next.norm();
        assert!(next.sign() > 0, "leading minor {k} is not positive");
        d.push(next);
        y.push(forward);
    }
    let mut x: Vec<(Dy, usize)> = vec![(Dy::one(), 0); n];
    let mut contact = vec![false; n];
    for k in (0..n).rev() {
        let candidate = if k + 1 == n {
            (y[k].clone(), n)
        } else {
            let (next, index) = &x[k + 1];
            let coupling = f(upper[k]).mul(&d[k]).mul(next);
            if *index == 0 {
                (y[k].sub(&coupling), k + 1)
            } else {
                // Rows below a raised row solve a leading block, so they share
                // its determinant as denominator (Cramer's rule).
                (
                    y[k].mul(&d[*index]).sub(&coupling).div_exact(&d[k + 1]),
                    *index,
                )
            }
        };
        x[k] = candidate;
        if let Some(obstacle) = obstacle {
            let floor = f(obstacle[k]);
            let order = x[k].0.sub(&floor.mul(&d[x[k].1])).sign();
            if order < 0 {
                x[k] = (floor, 0);
            }
            contact[k] = order <= 0;
        }
    }
    let mut exact = Exact {
        d,
        x,
        contact,
        bad_row: None,
    };
    exact.bad_row = (0..n).find(|&k| {
        let sign = exact.residual_sign(k, lower, diagonal, upper, rhs);
        sign < 0 || (sign > 0 && !exact.contact[k])
    });
    exact
}

impl Exact {
    // The sign of `(A x - rhs)[k]`.
    fn residual_sign(
        &self,
        k: usize,
        lower: &[f64],
        diagonal: &[f64],
        upper: &[f64],
        rhs: &[f64],
    ) -> i32 {
        let n = diagonal.len();
        let mut groups: Vec<(usize, Dy)> = vec![(0, Dy::from_f64(-rhs[k]))];
        let mut term = |coefficient: f64, row: usize| {
            let (numerator, index) = &self.x[row];
            let value = Dy::from_f64(coefficient).mul(numerator);
            match groups.iter_mut().find(|(i, _)| i == index) {
                Some((_, sum)) => *sum = sum.add(&value),
                None => groups.push((*index, value)),
            }
        };
        if k > 0 {
            term(lower[k - 1], k - 1);
        }
        term(diagonal[k], k);
        if k + 1 < n {
            term(upper[k], k + 1);
        }
        // Positive denominators: the sign is that of the cross-multiplied sum.
        let mut total = Dy {
            m: BigInt::zero(),
            e: 0,
        };
        for (i, (_, numerator)) in groups.iter().enumerate() {
            let mut product = numerator.clone();
            for (j, (index, _)) in groups.iter().enumerate() {
                if i != j && *index != 0 {
                    product = product.mul(&self.d[*index]);
                }
            }
            total = total.add(&product);
        }
        total.sign()
    }
}

// ---------------------------------------------------------------------------
// One library solve, with the check's quantities at the refused row.

struct Solve {
    out: Vec<f64>,
    result: Result<(), Error>,
}

struct Factored {
    lower: Vec<f64>,
    diagonal: Vec<f64>,
    upper: Vec<f64>,
    pivots: Vec<f64>,
    normalized: Vec<f64>,
}

impl Factored {
    fn new(lower: Vec<f64>, diagonal: Vec<f64>, upper: Vec<f64>) -> Result<Self, Error> {
        let n = diagonal.len();
        let (mut pivots, mut normalized) = (vec![0.0; n], vec![0.0; n.saturating_sub(1)]);
        DominantTridiagonal::new(&lower, &diagonal, &upper)?
            .factor_into(&mut pivots, &mut normalized)?;
        Ok(Factored {
            lower,
            diagonal,
            upper,
            pivots,
            normalized,
        })
    }

    // `(residual, bound)` of the complementarity check at row `i`, in the
    // library's operation order (`check_complementarity`).
    fn check_row(&self, rhs: &[f64], x: &[f64], i: usize) -> (f64, f64) {
        let n = self.diagonal.len();
        let (lower, previous, previous_upper) = match i {
            0 => (0.0, 0.0, 0.0),
            _ => (self.lower[i - 1], x[i - 1], self.normalized[i - 1]),
        };
        let (upper, next, normalized) = if i + 1 < n {
            (self.upper[i], x[i + 1], self.normalized[i])
        } else {
            (0.0, 0.0, 0.0)
        };
        let pivot = self.pivots[i];
        let residual = lower * previous + self.diagonal[i] * x[i] + upper * next - rhs[i];
        let factored = lower.abs() * (previous.abs() + previous_upper.abs() * x[i].abs())
            + pivot.abs() * (x[i].abs() + normalized.abs() * next.abs());
        let roundoff = 5.0 * f64::EPSILON * (factored + rhs[i].abs());
        let matrix_scale = 1.0 + lower.abs() + pivot.abs();
        let solution_scale = 1.0 + previous.abs() + x[i].abs() + next.abs();
        (
            residual,
            roundoff + 8.0 * f64::from_bits(1) * matrix_scale * solution_scale,
        )
    }

    // Twice the real τ in the published contract, not twice the rounded
    // decision threshold from `check_row`. Form even the scale sums exactly.
    fn twice_published_bound(&self, rhs: &[f64], x: &[f64], i: usize) -> Dy {
        let abs = |v: f64| Dy::from_f64(v.abs());
        let (l, xm, cm) = i.checked_sub(1).map_or((0.0, 0.0, 0.0), |j| {
            (self.lower[j], x[j], self.normalized[j])
        });
        let xp = x.get(i + 1).copied().unwrap_or(0.0);
        let c = self.normalized.get(i).copied().unwrap_or(0.0);
        let xi = abs(x[i]);
        let p = abs(self.pivots[i]);
        let m = abs(l)
            .mul(&abs(xm).add(&abs(cm).mul(&xi)))
            .add(&p.mul(&xi.add(&abs(c).mul(&abs(xp)))));
        let scales = Dy::one()
            .add(&abs(l))
            .add(&p)
            .mul(&Dy::one().add(&abs(xm)).add(&xi).add(&abs(xp)));
        let relative = Dy::from_f64(5.0 * f64::EPSILON).mul(&m.add(&abs(rhs[i])));
        let underflow = Dy::from_f64(8.0 * f64::from_bits(1)).mul(&scales);
        Dy::from_f64(2.0).mul(&relative.add(&underflow))
    }

    // The first row the check refuses, recomputed here: it must be the row
    // the library reports.
    fn first_refused(&self, rhs: &[f64], obstacle: &[f64], x: &[f64]) -> Option<usize> {
        (0..x.len()).find(|&i| {
            let (residual, bound) = self.check_row(rhs, x, i);
            residual < -bound || (x[i] != obstacle[i] && residual > bound)
        })
    }
}

/// Runs `f` with the library's factors of `system`, which borrow separate
/// factor storage of their own.
fn with_factors<T>(
    system: &Factored,
    f: impl FnOnce(&dyn Fn(&[f64], &[f64], &mut [f64]) -> Result<(), Error>) -> T,
) -> T {
    let n = system.diagonal.len();
    let (mut pivots, mut normalized) = (vec![0.0; n], vec![0.0; n.saturating_sub(1)]);
    let factors = DominantTridiagonal::new(&system.lower, &system.diagonal, &system.upper)
        .expect("admitted before")
        .factor_into(&mut pivots, &mut normalized)
        .expect("factored before");
    f(&|rhs, obstacle, out| factors.solve_obstacle_into(rhs, obstacle, out))
}

fn solve_once(system: &Factored, rhs: &[f64], obstacle: &[f64]) -> Solve {
    let mut out = vec![0.0; rhs.len()];
    let result = with_factors(system, |solve| solve(rhs, obstacle, &mut out));
    Solve { out, result }
}

// ---------------------------------------------------------------------------
// Exact classification of one refusal.

#[derive(Clone, Debug)]
struct Refusal {
    row: usize,
    order: usize,
    // |residual| / bound at the refused row: above 1 by how much it missed.
    excess: f64,
    refused_in_contact: bool,
    predecessor_in_contact: bool,
    // Does the exact sweep solve the problem? Then the refusal is spurious.
    exact_solves: bool,
    exact_bad_row: Option<usize>,
    exact_contact_rows: usize,
    exact_contact_is_final_interval: bool,
    // Rows the library holds at the obstacle that the exact solution leaves.
    falsely_raised: usize,
    // Exact solution minus obstacle at the row before the refused one.
    gap_before: f64,
    obstacle_before: f64,
    // max |library output - exact solution| and max |exact solution|.
    forward_error: f64,
    solution_scale: f64,
    fallback: Fallback,
    // Is the fallback's output within twice each row's bound, exactly?
    fallback_exact: bool,
    // max |fallback output - exact solution|, where the exact sweep solves.
    fallback_error: f64,
    // The smallest margin ratio of `policy_succeeds`' hypotheses over the rows,
    // with the fallback output standing in for the exact solution (above 1: the
    // problem looks inside the proved domain), and the same over the rows that
    // are not degenerate both ways (gap and residual each within twice what
    // the theorem needs).
    domain_ratio: f64,
    domain_ratio_nondegenerate: f64,
    // Input inequalities checked in exact dyadic arithmetic, using the returned
    // vector only to propose a witness for `barrier_policy_succeeds`.
    barrier_check: &'static str,
    // A row excluding *every* witness, if `barrier_witness_obstruction`'s
    // separate certificate passed. A failed positive check alone is not one.
    barrier_obstruction_row: Option<usize>,
}

// ---------------------------------------------------------------------------
// The library's route for a refused sweep: `solve_obstacle_policy_into`.

#[derive(Clone, Copy, Debug)]
struct Fallback {
    admitted: bool,
    // Policy solves after the refused sweep.
    iterations: usize,
}

fn fallback(system: &Factored, rhs: &[f64], obstacle: &[f64]) -> (Fallback, Vec<f64>) {
    let n = rhs.len();
    let (mut pivots, mut normalized) = (vec![0.0; n], vec![0.0; n.saturating_sub(1)]);
    let factors = DominantTridiagonal::new(&system.lower, &system.diagonal, &system.upper)
        .expect("admitted before")
        .factor_into(&mut pivots, &mut normalized)
        .expect("factored before");
    let (mut work_pivots, mut work_upper) = (vec![0.0; n], vec![0.0; n.saturating_sub(1)]);
    let mut x = vec![0.0; n];
    let result = factors.solve_obstacle_policy_into(
        rhs,
        obstacle,
        &mut work_pivots,
        &mut work_upper,
        &mut x,
    );
    let fallback = match result {
        Ok(iterations) => Fallback {
            admitted: true,
            iterations,
        },
        Err(Error::NotComplementary(_) | Error::Range) => Fallback {
            admitted: false,
            iterations: 0,
        },
        Err(error) => panic!("{error:?}"),
    };
    (fallback, x)
}

// The soundness statement, tested exactly on a binary64 candidate: at or above
// the obstacle, residual at least minus twice the bound, and at most twice the
// bound off the obstacle.
fn exactly_within_twice_bound(system: &Factored, rhs: &[f64], obstacle: &[f64], x: &[f64]) -> bool {
    let n = x.len();
    (0..n).all(|i| {
        let residual = exact_row_residual(system, rhs, x, i, x[i]);
        let twice = system.twice_published_bound(rhs, x, i);
        x[i] >= obstacle[i]
            && residual.add(&twice).sign() >= 0
            && (x[i] == obstacle[i] || twice.sub(&residual).sign() >= 0)
    })
}

// `policy_succeeds`' hypotheses (`docs/tridiagonal.md`, Policy iteration), with
// `x` standing in for the exact solution: the smallest ratio, over the rows, of
// the margin a row has to the margin it needs, and the same over the rows not
// degenerate both ways. `x` differs from the exact solution by about `E`, so a
// ratio near 1 is not decisive. The underflow unit is taken as 2^-1074, twice
// the proof's.
fn domain_ratio(system: &Factored, rhs: &[f64], obstacle: &[f64], x: &[f64]) -> (f64, f64) {
    let Some(needs) = domain_needs(system, rhs, obstacle) else {
        return (0.0, 0.0);
    };
    (0..x.len())
        .map(|i| {
            let residual = ratio_trunc(&exact_row_residual(system, rhs, x, i, x[i]), &Dy::one());
            let (need_contact, need_free) = needs[i];
            let ratio = if x[i] == obstacle[i] {
                residual / need_contact
            } else {
                (x[i] - obstacle[i]) / need_free
            };
            let both = residual.abs() <= 2.0 * need_contact
                && (x[i] - obstacle[i]).abs() <= 2.0 * need_free;
            (ratio, if both { f64::INFINITY } else { ratio })
        })
        .fold((f64::INFINITY, f64::INFINITY), |(a, b), (r, q)| {
            (a.min(r), b.min(q))
        })
}

// The margins `policy_succeeds` needs on each row, for the smallest `X` and `E`
// it admits: the residual of a row in contact, and the gap of a row above its
// obstacle. `None` if a dominance margin is too small for any `X`.
fn domain_needs(system: &Factored, rhs: &[f64], obstacle: &[f64]) -> Option<Vec<(f64, f64)>> {
    let n = rhs.len();
    let (u, h) = (f64::EPSILON / 2.0, f64::from_bits(1));
    let lower = |i: usize| if i > 0 { system.lower[i - 1] } else { 0.0 };
    let upper = |i: usize| if i + 1 < n { system.upper[i] } else { 0.0 };
    let margin = |i: usize| system.diagonal[i] - lower(i).abs() - upper(i).abs();
    let size = |i: usize| lower(i).abs() + system.diagonal[i] + upper(i).abs();
    let mut big_x = obstacle.iter().fold(0.0_f64, |m, g| m.max(g.abs()));
    for (i, b) in rhs.iter().enumerate() {
        let (s, m) = (size(i), margin(i));
        let (alpha, beta) = (40.0 * h * (1.0 + s), 6.0 * u * s + 40.0 * h * (1.0 + s));
        if m <= beta {
            return None;
        }
        big_x = big_x.max((b.abs() + alpha) / (m - beta));
    }
    let r_bound = |s: f64| 6.0 * u * s * big_x + 40.0 * h * (1.0 + s) * (1.0 + big_x);
    let e = (0..n).fold(0.0_f64, |e, i| e.max(r_bound(size(i)) / margin(i)));
    let needs = (0..n).map(|i| {
        let s = size(i);
        let t =
            40.0 * u * s * big_x + 20.0 * u * rhs[i].abs() + 100.0 * h * (1.0 + s) * (1.0 + big_x);
        (
            (lower(i).abs() + upper(i).abs()) * e + r_bound(s),
            e.max(t / margin(i)),
        )
    });
    Some(needs.collect())
}

// Original coefficients, with zero for missing neighbours. Substitute `center`
// only on this row (the obstruction checker tries a one-value change).
fn exact_row_residual(a: &Factored, b: &[f64], x: &[f64], i: usize, center: f64) -> Dy {
    let f = Dy::from_f64;
    let mut r = f(a.diagonal[i]).mul(&f(center)).sub(&f(b[i]));
    if i > 0 {
        r = r.add(&f(a.lower[i - 1]).mul(&f(x[i - 1])));
    }
    if i + 1 < x.len() {
        r = r.add(&f(a.upper[i]).mul(&f(x[i + 1])));
    }
    r
}

// R(s,X) and T[i] in the derivation. Keep their underflow terms in exact
// dyadic arithmetic even when X = 0.
fn barrier_bounds(s: &Dy, abs_b: &Dy, x: &Dy) -> (Dy, Dy) {
    let f = Dy::from_f64;
    let u = f(f64::EPSILON / 2.0);
    let relative = u.mul(s).mul(x);
    let underflow = f(f64::from_bits(1))
        .mul(&Dy::one().add(s))
        .mul(&Dy::one().add(x));
    let rho = f(6.0).mul(&relative).add(&f(20.0).mul(&underflow));
    let tau2 = f(40.0)
        .mul(&relative)
        .add(&f(20.0).mul(&u).mul(abs_b))
        .add(&f(50.0).mul(&underflow));
    (rho, tau2)
}

// The original computed pivot bounds every free policy pivot from below.
// For a negative RHS, test the actual binary64 division (including ties to
// signed zero), not a tolerance or the quotient by the unfactored diagonal.
fn prefix_rhs(b: f64, pivot: f64) -> bool {
    b >= 0.0 || b / pivot == 0.0
}

// See #437. For a witness y >= g, bound all finite policy iterates above by
// y + upper_error. At a refused iterate with no policy change, bound them
// below by y - lower_error. A zero floor needs no lower-error margin when the
// Thomas recurrence preserves nonnegativity. Do not omit a row merely because
// it is near a tie. All comparisons below are exact; floats propose bounds.
fn barrier_check(system: &Factored, rhs: &[f64], g: &[f64], y: &[f64]) -> &'static str {
    let f = Dy::from_f64;
    let one = Dy::one();
    // Forward substitution preserves nonnegativity through this prefix for
    // *every* policy, regardless of which rows to its right get pinned.
    let prefix = rhs
        .iter()
        .zip(g)
        .zip(&system.pivots)
        .take_while(|&((&b, &g), &p)| prefix_rhs(b, p) && g >= 0.0)
        .count();
    let mut rows = Vec::with_capacity(y.len());
    let mut scale = 1.0_f64;
    for (i, &b) in rhs.iter().enumerate() {
        let l = i.checked_sub(1).map_or(0.0, |j| system.lower[j]);
        let v = system.upper.get(i).copied().unwrap_or(0.0);
        if l > 0.0 || v > 0.0 || y[i] < g[i] {
            return "shape-or-witness";
        }
        let off = f(-l).add(&f(-v));
        let d = f(system.diagonal[i]);
        let m = d.sub(&off);
        if m.sign() <= 0 {
            return "dominance";
        }
        let s = d.add(&off);
        let r = exact_row_residual(system, rhs, y, i, y[i]);
        let abs_b = f(b.abs());
        scale = scale.max(g[i].abs()).max(ratio_trunc(&abs_b, &m));
        rows.push((m, s, abs_b, r));
    }
    // Slack in the proposal is not a numerical tolerance. If any inequality
    // fails, this certificate says nothing about the solver's outcome.
    let scale = 2.0 * scale;
    if !scale.is_finite() {
        return "scale";
    }
    let x = f(scale);
    let mut errors = Vec::with_capacity(rows.len());
    let mut uniform = 0.0_f64;
    let mut upper = Vec::with_capacity(y.len());
    let mut lower = Vec::with_capacity(y.len());
    let mut diag = system.diagonal.clone();
    let (mut lo, mut hi) = (system.lower.clone(), system.upper.clone());
    for (i, (m, s, b, r)) in rows.iter().enumerate() {
        let (rho, tau2) = barrier_bounds(s, b, &x);
        if m.mul(&x).sub(&b.add(&rho)).sign() < 0 {
            return "scale";
        }
        let up = rho.sub(r);
        let down = tau2.add(r); // tau2 >= rho
        uniform = uniform.max(ratio_trunc(&up, m));
        let held = g[i] == y[i] && !(i < prefix && g[i] == 0.0);
        if held {
            diag[i] = 1.0;
            if i > 0 {
                lo[i - 1] = 0.0;
            }
            if i < hi.len() {
                hi[i] = 0.0;
            }
        }
        let load = |v: &Dy| {
            if held {
                0.0
            } else {
                1.001 * ratio_trunc(v, &one).max(ratio_trunc(&rho, &one))
            }
        };
        lower.push(load(&down));
        upper.push(load(&up));
        errors.push((rho, up, down, held));
    }
    // Propose both barriers with zero Dirichlet data on C, then verify
    // the inequalities against the original coefficients, including on C.
    let mut pivots = vec![0.0; diag.len()];
    let mut normalized = vec![0.0; hi.len()];
    let Ok(factors) = DominantTridiagonal::new(&lo, &diag, &hi)
        .and_then(|a| a.factor_into(&mut pivots, &mut normalized))
    else {
        return "error-scale";
    };
    for bound in [&mut upper, &mut lower] {
        let load = bound.clone();
        if factors.solve_into(&load, bound).is_err()
            || bound.iter().any(|v| !v.is_finite() || *v < 0.0)
        {
            return "error-scale";
        }
    }
    // At a stalled policy z >= y-D. A nonnegative right boundary lets
    // backward substitution preserve the sign through all earlier rows.
    let protected = if prefix == y.len() {
        prefix
    } else {
        (0..=prefix).rev().find(|&i| y[i] >= lower[i]).unwrap_or(0)
    };
    // The local solve can lose a tiny RHS in cancellation. Keep the uniform
    // upper barrier as an alternative, but require one barrier to pass *all*
    // its rows; do not mix choices row by row.
    let uniform = uniform.next_up();
    let mut uniform_ok = uniform.is_finite();
    let uniform = f(if uniform_ok { uniform } else { 0.0 });
    let mut local_ok = true;
    for (i, ((m, _, _, r), (rho, up, down, held))) in rows.iter().zip(errors).enumerate() {
        let neighbours = |v: &[f64]| {
            let mut sum = f(0.0);
            if i > 0 {
                sum = f(-system.lower[i - 1]).mul(&f(v[i - 1]));
            }
            if i + 1 < y.len() {
                sum = sum.add(&f(-system.upper[i]).mul(&f(v[i + 1])));
            }
            sum
        };
        let nu = neighbours(&upper);
        if held {
            let off = f(system.diagonal[i]).sub(m);
            uniform_ok &= r.sub(&off.mul(&uniform).add(&rho)).sign() > 0;
            local_ok &= r.sub(&nu.add(&rho)).sign() > 0;
            if !local_ok && !uniform_ok {
                return "contact";
            }
        } else if f(system.diagonal[i])
            .mul(&f(lower[i]))
            .sub(&neighbours(&lower))
            .sub(&down)
            .sign()
            < 0
        {
            return "error-scale";
        }
        local_ok &= f(system.diagonal[i])
            .mul(&f(upper[i]))
            .sub(&nu)
            .sub(&up)
            .sign()
            >= 0;
        uniform_ok &= m.mul(&uniform).sub(&up).sign() >= 0;
        if !uniform_ok && !local_ok {
            return "error-scale";
        }
        if !held
            && !(i < protected && g[i] == 0.0)
            && f(y[i]).sub(&f(g[i])).sub(&f(lower[i])).sign() < 0
        {
            return "gap";
        }
    }
    "pass"
}

// Seek the negative certificate on a strictly dominant Z-matrix. Set X0 to
// max |g|. Start v at the supplied feasible vector and lower one component
// below its floor. All neighbouring residuals can only increase, so one pass
// verifying the original residuals and the changed row suffices.
fn barrier_obstruction_row(a: &Factored, b: &[f64], g: &[f64], proposal: &[f64]) -> Option<usize> {
    let f = Dy::from_f64;
    let x0 = f(g.iter().map(|v| v.abs()).fold(0.0, f64::max));
    let mut obstruction = None;
    for (i, &rhs) in b.iter().enumerate() {
        let l = i.checked_sub(1).map_or(0.0, |p| a.lower[p]);
        let u = a.upper.get(i).copied().unwrap_or(0.0);
        let off = f(-l).add(&f(-u));
        let d = f(a.diagonal[i]);
        if l > 0.0 || u > 0.0 || d.sub(&off).sign() <= 0 || proposal[i] < g[i] {
            return None;
        }
        let (rho, t) = barrier_bounds(&d.add(&off), &f(rhs.abs()), &x0);
        if exact_row_residual(a, b, proposal, i, proposal[i])
            .add(&t)
            .sign()
            < 0
        {
            return None;
        }
        // If even the rounded quotient is negative, prefix protection fails.
        // If even A*g-b misses the strict contact margin, it must instead
        // carry a lower gap. The dipped comparison vector rules that out.
        let dip = g[i].next_down();
        if obstruction.is_none()
            && !prefix_rhs(rhs, a.pivots[i])
            && dip.is_finite()
            && exact_row_residual(a, b, g, i, g[i]).sub(&rho).sign() <= 0
            && exact_row_residual(a, b, proposal, i, dip).add(&t).sign() >= 0
        {
            obstruction = Some(i);
        }
    }
    obstruction
}

fn classify(system: &Factored, rhs: &[f64], obstacle: &[f64], out: &[f64], row: usize) -> Refusal {
    assert_eq!(
        system.first_refused(rhs, obstacle, out),
        Some(row),
        "the harness's check disagrees with the library's"
    );
    let n = out.len();
    let (residual, bound) = system.check_row(rhs, out, row);
    let exact = exact_sweep(
        &system.lower,
        &system.diagonal,
        &system.upper,
        rhs,
        Some(obstacle),
    );
    let contact_rows = exact.contact.iter().filter(|&&c| c).count();
    let first_contact = exact.contact.iter().position(|&c| c).unwrap_or(n);
    let (mut falsely_raised, mut forward_error, mut solution_scale) = (0, 0.0_f64, 0.0_f64);
    for k in 0..n {
        if out[k] == obstacle[k] && !exact.contact[k] {
            falsely_raised += 1;
        }
        forward_error = forward_error.max(exact.minus(k, out[k]).abs());
        solution_scale = solution_scale.max(exact.value(k).abs());
    }
    let (fallback, repaired) = fallback(system, rhs, obstacle);
    let fallback_exact =
        fallback.admitted && exactly_within_twice_bound(system, rhs, obstacle, &repaired);
    let fallback_error = if fallback.admitted && exact.solves() {
        (0..n).fold(0.0_f64, |e, k| e.max(exact.minus(k, repaired[k]).abs()))
    } else {
        f64::NAN
    };
    let domain = if fallback.admitted {
        domain_ratio(system, rhs, obstacle, &repaired)
    } else {
        (f64::NAN, f64::NAN)
    };
    let barrier_check = if fallback.admitted {
        barrier_check(system, rhs, obstacle, &repaired)
    } else {
        "no-witness"
    };
    let before = row.checked_sub(1);
    Refusal {
        row,
        order: n,
        excess: residual.abs() / bound,
        refused_in_contact: out[row] == obstacle[row],
        predecessor_in_contact: before.is_some_and(|k| out[k] == obstacle[k]),
        exact_solves: exact.solves(),
        exact_bad_row: exact.bad_row,
        exact_contact_rows: contact_rows,
        exact_contact_is_final_interval: exact.contact[first_contact..].iter().all(|&c| c),
        falsely_raised,
        gap_before: before.map_or(f64::NAN, |k| exact.minus(k, obstacle[k])),
        obstacle_before: before.map_or(f64::NAN, |k| obstacle[k]),
        forward_error,
        solution_scale,
        fallback,
        fallback_exact,
        fallback_error,
        domain_ratio: domain.0,
        domain_ratio_nondegenerate: domain.1,
        barrier_check,
        barrier_obstruction_row: if fallback.admitted && barrier_check != "pass" {
            barrier_obstruction_row(system, rhs, obstacle, &repaired)
        } else {
            None
        },
    }
}

impl Refusal {
    fn json(&self) -> String {
        // Missing measurements (NaN) and unbounded ratios (for example, a
        // minimum over no nondegenerate rows) are not JSON numbers.
        let metric = |v: f64| {
            if v.is_finite() {
                format!("{v:e}")
            } else {
                "null".into()
            }
        };
        format!(
            "\"row\":{},\"order\":{},\"excess\":{},\"refused_in_contact\":{},\
             \"predecessor_in_contact\":{},\"exact_solves\":{},\"exact_bad_row\":{},\
             \"exact_contact_rows\":{},\"exact_contact_is_final_interval\":{},\
             \"falsely_raised\":{},\"gap_before\":{},\"obstacle_before\":{},\
             \"forward_error\":{},\"solution_scale\":{},\"fallback_admitted\":{},\
             \"fallback_iterations\":{},\"fallback_exact\":{},\"fallback_error\":{},\
             \"domain_ratio\":{},\"domain_ratio_nondegenerate\":{},\"barrier_check\":\"{}\",\
             \"barrier_obstruction_row\":{}",
            self.row,
            self.order,
            metric(self.excess),
            self.refused_in_contact,
            self.predecessor_in_contact,
            self.exact_solves,
            self.exact_bad_row
                .map_or("null".to_string(), |r| r.to_string()),
            self.exact_contact_rows,
            self.exact_contact_is_final_interval,
            self.falsely_raised,
            metric(self.gap_before),
            metric(self.obstacle_before),
            metric(self.forward_error),
            metric(self.solution_scale),
            self.fallback.admitted,
            self.fallback.iterations,
            self.fallback_exact,
            metric(self.fallback_error),
            metric(self.domain_ratio),
            metric(self.domain_ratio_nondegenerate),
            self.barrier_check,
            self.barrier_obstruction_row
                .map_or("null".to_string(), |i| i.to_string()),
        )
    }
}

// ---------------------------------------------------------------------------
// American options on a theta scheme.

#[derive(Clone, Copy, Debug, PartialEq)]
enum Coordinate {
    Price,
    Log,
}

#[derive(Clone, Copy, Debug)]
struct Params {
    call: bool,
    rate: f64,
    dividend: f64,
    volatility: f64,
    maturity: f64,
    coordinate: Coordinate,
    nodes: usize,
    steps: usize,
    theta: f64,
    // The strike sits this fraction of a cell above a node.
    offset: f64,
    strike: f64,
}

impl Params {
    fn json(&self) -> String {
        format!(
            "\"option\":\"{}\",\"rate\":{},\"dividend\":{},\"volatility\":{},\"maturity\":{},\
             \"coordinate\":\"{}\",\"nodes\":{},\"steps\":{},\"theta\":{},\"offset\":{},\"strike\":{}",
            if self.call { "call" } else { "put" },
            self.rate,
            self.dividend,
            self.volatility,
            self.maturity,
            if self.coordinate == Coordinate::Price {
                "price"
            } else {
                "log"
            },
            self.nodes,
            self.steps,
            self.theta,
            self.offset,
            self.strike,
        )
    }
}

// The spatial operator `L V = -(diffusion + drift - rate V)` on the interior
// rows, in sweep order, and the payoff on every node, boundaries included.
// Sweep order puts the exercise region last: descending price for a put.
struct Grid {
    before: Vec<f64>,
    centre: Vec<f64>,
    after: Vec<f64>,
    payoff: Vec<f64>,
}

fn grid(p: &Params) -> Grid {
    let m = p.nodes;
    let variance = p.volatility * p.volatility;
    let carry = p.rate - p.dividend;
    let mut price = vec![0.0; m + 2];
    // Per node: half the diffusion coefficient over h^2, and drift over h.
    let mut diffusion = vec![0.0; m + 2];
    let mut drift = vec![0.0; m + 2];
    match p.coordinate {
        Coordinate::Price => {
            // Nodes j h on [0, about 4 K].
            let h = p.strike / (((m + 1) / 4) as f64 + p.offset);
            for j in 0..m + 2 {
                price[j] = j as f64 * h;
                diffusion[j] = 0.5 * variance * price[j] * price[j] / (h * h);
                drift[j] = carry * price[j] / h;
            }
        }
        Coordinate::Log => {
            // ln(S / K) uniform on about [-5 sigma sqrt(T), 5 sigma sqrt(T)].
            let half_width = 5.0 * p.volatility * sqrt(p.maturity);
            let h = 2.0 * half_width / (m + 1) as f64;
            let centre = m.div_ceil(2) as f64 + p.offset;
            for j in 0..m + 2 {
                price[j] = p.strike * exp((j as f64 - centre) * h);
                diffusion[j] = 0.5 * variance / (h * h);
                drift[j] = (carry - 0.5 * variance) / h;
            }
        }
    }
    let payoff: Vec<f64> = price
        .iter()
        .map(|&s| {
            let value = if p.call { s - p.strike } else { p.strike - s };
            if value > 0.0 { value } else { 0.0 }
        })
        .collect();
    // Central differences where they keep nonpositive off-diagonals, first-order
    // upwind drift elsewhere.
    let (mut down, mut centre, mut up) = (vec![0.0; m], vec![0.0; m], vec![0.0; m]);
    for j in 1..=m {
        let (a, b) = (diffusion[j], drift[j]);
        let (lo, mid, hi) = if a >= 0.5 * b.abs() {
            (-(a - 0.5 * b), 2.0 * a + p.rate, -(a + 0.5 * b))
        } else if b > 0.0 {
            (-a, 2.0 * a + b + p.rate, -(a + b))
        } else {
            (-(a - b), 2.0 * a - b + p.rate, -a)
        };
        down[j - 1] = lo;
        centre[j - 1] = mid;
        up[j - 1] = hi;
    }
    if p.call {
        Grid {
            before: down,
            centre,
            after: up,
            payoff,
        }
    } else {
        down.reverse();
        centre.reverse();
        up.reverse();
        let mut payoff = payoff;
        payoff.reverse();
        Grid {
            before: up,
            centre,
            after: down,
            payoff,
        }
    }
}

#[derive(Default)]
struct RunResult {
    solves: usize,
    refused: usize,
    first_refused_step: Option<usize>,
    stopped: Option<String>,
    confirmed: Vec<(usize, Refusal)>,
    // Rows at the obstacle after the last step, and over all steps.
    contact_last: usize,
    contact_total: usize,
    // Admitted solves with a free row directly after a row at the obstacle.
    free_after_contact: usize,
    // The largest fraction of its bound any row of an admitted solve used.
    max_used: f64,
    // The value at the node nearest the strike after the last step.
    value_near_strike: f64,
}

fn run(p: &Params, confirm_cap: usize) -> RunResult {
    step(&grid(p), p.maturity, p.steps, p.theta, confirm_cap)
}

fn step(g: &Grid, maturity: f64, steps: usize, theta: f64, confirm_cap: usize) -> RunResult {
    let m = g.centre.len();
    let dt = maturity / steps as f64;
    let (implicit, explicit) = (theta * dt, (1.0 - theta) * dt);
    let lower: Vec<f64> = (1..m).map(|i| implicit * g.before[i]).collect();
    let diagonal: Vec<f64> = (0..m).map(|i| 1.0 + implicit * g.centre[i]).collect();
    let upper: Vec<f64> = (0..m - 1).map(|i| implicit * g.after[i]).collect();
    let mut result = RunResult::default();
    let system = match Factored::new(lower, diagonal, upper) {
        Ok(system) => system,
        Err(error) => {
            result.stopped = Some(format!("{error:?}"));
            return result;
        }
    };
    let obstacle = &g.payoff[1..=m];
    let mut value = g.payoff.clone();
    let mut rhs = vec![0.0; m];
    let mut out = vec![0.0; m];
    with_factors(&system, |solve| {
        for step in 0..steps {
            for i in 0..m {
                let t = i + 1;
                rhs[i] = value[t]
                    - explicit
                        * (g.before[i] * value[t - 1]
                            + g.centre[i] * value[t]
                            + g.after[i] * value[t + 1]);
            }
            rhs[0] -= implicit * g.before[0] * value[0];
            rhs[m - 1] -= implicit * g.after[m - 1] * value[m + 1];
            result.solves += 1;
            match solve(&rhs, obstacle, &mut out) {
                Ok(()) => {
                    for i in 0..m {
                        let contact = out[i] == obstacle[i];
                        let (residual, bound) = system.check_row(&rhs, &out, i);
                        let used = if contact { -residual } else { residual.abs() } / bound;
                        result.max_used = result.max_used.max(used);
                        if !contact && i > 0 && out[i - 1] == obstacle[i - 1] {
                            result.free_after_contact += 1;
                        }
                    }
                }
                Err(Error::NotComplementary(row)) => {
                    result.refused += 1;
                    result.first_refused_step.get_or_insert(step);
                    if result.confirmed.len() < confirm_cap {
                        result
                            .confirmed
                            .push((step, classify(&system, &rhs, obstacle, &out, row)));
                    }
                }
                Err(error) => {
                    result.stopped = Some(format!("{error:?} at step {step}"));
                    return;
                }
            }
            // A refused sweep is finite and at or above the obstacle; the
            // stepping continues from it, as a caller without a fallback would.
            value[1..=m].copy_from_slice(&out);
            result.contact_last = (0..m).filter(|&i| out[i] == obstacle[i]).count();
            result.contact_total += result.contact_last;
        }
    });
    // The payoff is zero from the strike on, in sweep order before the
    // exercise region: the last zero-payoff node is the nearest to the strike.
    let near = (0..m + 2).rfind(|&t| g.payoff[t] == 0.0).unwrap_or(0);
    result.value_near_strike = value[near];
    result
}

fn price(p: &Params) -> String {
    let m = p.nodes;
    let g = grid(p);
    let dt = p.maturity / p.steps as f64;
    let (implicit, explicit) = (p.theta * dt, (1.0 - p.theta) * dt);
    let lower: Vec<f64> = (1..m).map(|i| implicit * g.before[i]).collect();
    let diagonal: Vec<f64> = (0..m).map(|i| 1.0 + implicit * g.centre[i]).collect();
    let upper: Vec<f64> = (0..m - 1).map(|i| implicit * g.after[i]).collect();
    let (mut pivots, mut normalized) = (vec![0.0; m], vec![0.0; m - 1]);
    let factors = DominantTridiagonal::new(&lower, &diagonal, &upper)
        .expect("dominant")
        .factor_into(&mut pivots, &mut normalized)
        .expect("factors");
    let obstacle = &g.payoff[1..=m];
    let mut value = g.payoff.clone();
    let (mut rhs, mut out) = (vec![0.0; m], vec![0.0; m]);
    let (mut work_pivots, mut work_upper) = (vec![0.0; m], vec![0.0; m - 1]);
    let (mut sweeps, mut policy, mut most) = (0, 0, 0);
    for step in 0..p.steps {
        for i in 0..m {
            let t = i + 1;
            rhs[i] = value[t]
                - explicit
                    * (g.before[i] * value[t - 1]
                        + g.centre[i] * value[t]
                        + g.after[i] * value[t + 1]);
        }
        rhs[0] -= implicit * g.before[0] * value[0];
        rhs[m - 1] -= implicit * g.after[m - 1] * value[m + 1];
        let solved = factors.solve_obstacle_policy_into(
            &rhs,
            obstacle,
            &mut work_pivots,
            &mut work_upper,
            &mut out,
        );
        match solved {
            Ok(0) => sweeps += 1,
            Ok(solves) => {
                policy += 1;
                most = most.max(solves);
            }
            Err(error) => return format!("{{\"error\":\"{error:?} at step {step}\"}}"),
        }
        value[1..=m].copy_from_slice(&out);
    }
    // The strike is the last node of zero payoff before the exercise side.
    let at_strike = (0..m + 2)
        .rfind(|&t| g.payoff[t] == 0.0)
        .expect("a node at the strike");
    format!(
        "{{{},\"value_at_strike\":{:e},\"admitted_sweeps\":{sweeps},\"policy_steps\":{policy},\
         \"most_policy_solves\":{most}}}",
        p.json(),
        value[at_strike]
    )
}

fn matrix() -> Vec<Params> {
    // (call, rate, dividend)
    let contracts = [
        (false, 0.05, 0.0),
        (false, 0.01, 0.0),
        (false, 0.002, 0.0),
        (false, 0.0, 0.0),
        (false, 0.05, 0.03),
        (false, -0.005, 0.0),
        (true, 0.03, 0.06),
    ];
    let mut all = Vec::new();
    for (call, rate, dividend) in contracts {
        for volatility in [0.1, 0.2, 0.4, 0.8] {
            for maturity in [0.25, 1.0, 5.0] {
                for coordinate in [Coordinate::Price, Coordinate::Log] {
                    for nodes in [100, 400, 1600] {
                        for steps in [50, 400] {
                            for theta in [1.0, 0.5] {
                                for offset in [0.0, 0.5, 0.37] {
                                    for strike in [1.0, 100.0, 12345.678] {
                                        all.push(Params {
                                            call,
                                            rate,
                                            dividend,
                                            volatility,
                                            maturity,
                                            coordinate,
                                            nodes,
                                            steps,
                                            theta,
                                            offset,
                                            strike,
                                        });
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    all
}

// A small problem outside the declared matrix, to exercise the pipeline.
fn smoke(nodes: usize) -> Vec<Params> {
    let mut all = Vec::new();
    for (rate, theta) in [(0.04, 1.0), (0.0, 1.0), (0.04, 0.5), (0.0, 0.5)] {
        for coordinate in [Coordinate::Price, Coordinate::Log] {
            all.push(Params {
                call: false,
                rate,
                dividend: 0.0,
                volatility: 0.3,
                maturity: 0.5,
                coordinate,
                nodes,
                steps: 20,
                theta,
                offset: 0.25,
                strike: 10.0,
            });
        }
    }
    all
}

fn parallel<T: Sync, R: Send>(
    items: &[T],
    threads: usize,
    work: impl Fn(&T) -> R + Sync,
) -> Vec<R> {
    let next = AtomicUsize::new(0);
    let done: Mutex<Vec<(usize, R)>> = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..threads.max(1) {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some(item) = items.get(index) else { break };
                    let result = work(item);
                    done.lock().expect("no panic").push((index, result));
                }
            });
        }
    });
    let mut done = done.into_inner().expect("no panic");
    done.sort_by_key(|(index, _)| *index);
    done.into_iter().map(|(_, result)| result).collect()
}

#[derive(Default, Clone)]
struct Tally {
    runs: usize,
    runs_refused: usize,
    solves: usize,
    refused: usize,
    spurious: usize,
    legitimate: usize,
    unconfirmed: usize,
    stopped: usize,
    max_excess: f64,
    fallback_admitted: usize,
    fallback_exact: usize,
    fallback_iterations: usize,
}

impl Tally {
    fn add(&mut self, r: &RunResult) {
        self.runs += 1;
        self.runs_refused += usize::from(r.refused > 0);
        self.solves += r.solves;
        self.refused += r.refused;
        self.unconfirmed += r.refused - r.confirmed.len();
        self.stopped += usize::from(r.stopped.is_some());
        for (_, refusal) in &r.confirmed {
            self.fallback_admitted += usize::from(refusal.fallback.admitted);
            self.fallback_exact += usize::from(refusal.fallback_exact);
            if refusal.fallback.admitted {
                self.fallback_iterations =
                    self.fallback_iterations.max(refusal.fallback.iterations);
            }
            if refusal.exact_solves {
                self.spurious += 1;
                self.max_excess = self.max_excess.max(refusal.excess);
            } else {
                self.legitimate += 1;
            }
        }
    }

    fn row(&self, label: &str) -> String {
        format!(
            "{label:<28} {:>6} {:>8} {:>9} {:>8} {:>9} {:>10} {:>11} {:>7} {:>10.4} {:>8} {:>8} {:>5}",
            self.runs,
            self.runs_refused,
            self.solves,
            self.refused,
            self.spurious,
            self.legitimate,
            self.unconfirmed,
            self.stopped,
            self.max_excess,
            self.fallback_admitted,
            self.fallback_exact,
            self.fallback_iterations,
        )
    }
}

// Each run confirms its first refusals only: exact classification costs about
// 2 s at 1600 rows and 0.07 s at 400. The rest are counted unconfirmed.
fn declared_cap(nodes: usize, confirm_cap: Option<usize>) -> usize {
    confirm_cap.unwrap_or(match nodes {
        0..=100 => usize::MAX,
        101..=400 => 32,
        _ => 4,
    })
}

// Writes `<prefix>runs.jsonl` and `<prefix>refusals.jsonl`, and prints the
// tallies. A case is its JSON fields and the table groups it belongs to.
fn report(out_dir: &str, prefix: &str, cases: &[(String, Vec<String>)], results: &[RunResult]) {
    std::fs::create_dir_all(out_dir).expect("output directory");
    let (mut runs, mut refusals) = (String::new(), String::new());
    let mut tables: BTreeMap<String, Tally> = BTreeMap::new();
    for (index, ((json, keys), r)) in cases.iter().zip(results).enumerate() {
        writeln!(
            runs,
            "{{\"run\":{index},{json},\"solves\":{},\"refused\":{},\"first_refused_step\":{},\
             \"confirmed\":{},\"stopped\":{},\"contact_last\":{},\"contact_total\":{},\
             \"free_after_contact\":{},\"max_used\":{:e},\"value_near_strike\":{:e}}}",
            r.solves,
            r.refused,
            r.first_refused_step
                .map_or("null".to_string(), |s| s.to_string()),
            r.confirmed.len(),
            r.stopped
                .as_ref()
                .map_or("null".to_string(), |s| format!("\"{s}\"")),
            r.contact_last,
            r.contact_total,
            r.free_after_contact,
            r.max_used,
            r.value_near_strike,
        )
        .expect("string");
        for (step, refusal) in &r.confirmed {
            writeln!(
                refusals,
                "{{\"run\":{index},\"step\":{step},{json},{}}}",
                refusal.json()
            )
            .expect("string");
        }
        tables.entry("all".to_string()).or_default().add(r);
        for key in keys {
            tables.entry(key.clone()).or_default().add(r);
        }
    }
    std::fs::write(format!("{out_dir}/{prefix}runs.jsonl"), runs).expect("runs");
    std::fs::write(format!("{out_dir}/{prefix}refusals.jsonl"), refusals).expect("refusals");
    println!(
        "{:<28} {:>6} {:>8} {:>9} {:>8} {:>9} {:>10} {:>11} {:>7} {:>10} {:>8} {:>8} {:>5}",
        "group",
        "runs",
        "refusing",
        "solves",
        "refused",
        "spurious",
        "legitimate",
        "unconfirmed",
        "stopped",
        "max excess",
        "fb admit",
        "fb exact",
        "iters"
    );
    for (label, tally) in &tables {
        println!("{}", tally.row(label));
    }
}

fn put(out_dir: &str, cases: Vec<Params>, confirm_cap: Option<usize>, threads: usize) {
    let results = parallel(&cases, threads, |p| {
        run(p, declared_cap(p.nodes, confirm_cap))
    });
    let described: Vec<(String, Vec<String>)> = cases
        .iter()
        .map(|p| {
            let option = format!(
                "{} r={} q={}",
                if p.call { "call" } else { "put" },
                p.rate,
                p.dividend
            );
            let keys = vec![
                format!("option      {option}"),
                format!("volatility  {}", p.volatility),
                format!("maturity    {}", p.maturity),
                format!("coordinate  {:?}", p.coordinate),
                format!("nodes       {}", p.nodes),
                format!("steps       {}", p.steps),
                format!("theta       {}", p.theta),
                format!("offset      {}", p.offset),
                format!("strike      {}", p.strike),
                format!("option x theta  {option} theta={}", p.theta),
            ];
            (p.json(), keys)
        })
        .collect();
    report(out_dir, "", &described, &results);
}

// ---------------------------------------------------------------------------
// The extension: non-uniform grids, local volatility, knock-out barriers and
// a put whose exercise region is a band (dividend yield below a negative rate).

#[derive(Clone, Copy, Debug, PartialEq)]
enum Spacing {
    Uniform,
    // Nodes K + c sinh(xi), xi uniform: concentrated at the strike. The field
    // is c / K.
    Sinh(f64),
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Volatility {
    Constant,
    // sigma (S / K)^(-1/2): constant elasticity of variance, exponent 1/2.
    Cev,
    // sigma min(1 + 2 ln(S / K)^2, 3).
    Smile,
}

#[derive(Clone, Copy, Debug)]
struct Extension {
    name: &'static str,
    call: bool,
    rate: f64,
    dividend: f64,
    // A knock-out barrier as a multiple of the strike: below it for a put,
    // above it for a call. The value there is zero.
    barrier: Option<f64>,
    volatility: f64,
    maturity: f64,
    spacing: Spacing,
    model: Volatility,
    nodes: usize,
    steps: usize,
    theta: f64,
}

const EXTENSION_STRIKE: f64 = 100.0;

fn extension_grid(p: &Extension) -> Grid {
    let (m, k) = (p.nodes, EXTENSION_STRIKE);
    let (low, high) = match (p.call, p.barrier) {
        (false, Some(barrier)) => (barrier * k, 4.0 * k),
        (true, Some(barrier)) => (0.0, barrier * k),
        (_, None) => (0.0, 4.0 * k),
    };
    let mut price = vec![0.0; m + 2];
    for (j, node) in price.iter_mut().enumerate() {
        let fraction = j as f64 / (m + 1) as f64;
        *node = match p.spacing {
            Spacing::Uniform => low + (high - low) * fraction,
            Spacing::Sinh(scale) => {
                let c = scale * k;
                let (a, b) = (asinh((low - k) / c), asinh((high - k) / c));
                let xi = a + (b - a) * fraction;
                k + c * 0.5 * (exp(xi) - exp(-xi))
            }
        };
    }
    price[0] = low;
    price[m + 1] = high;
    assert!(price.windows(2).all(|w| w[0] < w[1]), "nodes increase");
    let mut payoff: Vec<f64> = price
        .iter()
        .map(|&s| {
            let value = if p.call { s - k } else { k - s };
            if value > 0.0 { value } else { 0.0 }
        })
        .collect();
    if p.barrier.is_some() {
        payoff[if p.call { m + 1 } else { 0 }] = 0.0;
    }
    let carry = p.rate - p.dividend;
    let (mut down, mut centre, mut up) = (vec![0.0; m], vec![0.0; m], vec![0.0; m]);
    for j in 1..=m {
        let s = price[j];
        let local = match p.model {
            Volatility::Constant => p.volatility * p.volatility * s * s,
            Volatility::Cev => p.volatility * p.volatility * k * s,
            Volatility::Smile => {
                let l = ln(s / k);
                let factor = 1.0 + 2.0 * l * l;
                let sigma = p.volatility * if factor < 3.0 { factor } else { 3.0 };
                sigma * sigma * s * s
            }
        };
        let (hm, hp) = (s - price[j - 1], price[j + 1] - s);
        // Second and first differences on unequal spacings; the drift is
        // central where that keeps both off-diagonals nonpositive, first-order
        // upwind elsewhere.
        let (am, ap) = (local / (hm * (hm + hp)), local / (hp * (hm + hp)));
        let drift = carry * s;
        let (cm, cp) = (
            -drift * hp / (hm * (hm + hp)),
            drift * hm / (hp * (hm + hp)),
        );
        let (lo, hi) = if am + cm >= 0.0 && ap + cp >= 0.0 {
            (-(am + cm), -(ap + cp))
        } else if drift > 0.0 {
            (-am, -(ap + drift / hp))
        } else {
            (-(am - drift / hm), -ap)
        };
        down[j - 1] = lo;
        up[j - 1] = hi;
        centre[j - 1] = -lo - hi + p.rate;
    }
    if p.call {
        Grid {
            before: down,
            centre,
            after: up,
            payoff,
        }
    } else {
        down.reverse();
        centre.reverse();
        up.reverse();
        payoff.reverse();
        Grid {
            before: up,
            centre,
            after: down,
            payoff,
        }
    }
}

fn extension_matrix(smoke: bool) -> Vec<Extension> {
    // (name, call, rate, dividend, barrier)
    let contracts = [
        ("put r=0.05", false, 0.05, 0.0, None),
        ("put r=0", false, 0.0, 0.0, None),
        ("put r=-0.01 q=-0.03 (band)", false, -0.01, -0.03, None),
        ("put r=0.05 down-out 0.8K", false, 0.05, 0.0, Some(0.8)),
        ("call r=0.03 q=0.06", true, 0.03, 0.06, None),
        (
            "call r=0.03 q=0.06 up-out 1.3K",
            true,
            0.03,
            0.06,
            Some(1.3),
        ),
    ];
    let nodes: &[usize] = if smoke { &[60] } else { &[100, 400, 1600] };
    let volatilities: &[f64] = if smoke { &[0.3] } else { &[0.1, 0.2, 0.4, 0.8] };
    let maturities: &[f64] = if smoke { &[0.5] } else { &[0.25, 1.0, 5.0] };
    let step_counts: &[usize] = if smoke { &[20] } else { &[50, 400] };
    let mut all = Vec::new();
    for (name, call, rate, dividend, barrier) in contracts {
        for spacing in [Spacing::Uniform, Spacing::Sinh(0.2), Spacing::Sinh(0.02)] {
            for model in [Volatility::Constant, Volatility::Cev, Volatility::Smile] {
                for &volatility in volatilities {
                    for &maturity in maturities {
                        for &nodes in nodes {
                            for &steps in step_counts {
                                for theta in [1.0, 0.5] {
                                    all.push(Extension {
                                        name,
                                        call,
                                        rate,
                                        dividend,
                                        barrier,
                                        volatility,
                                        maturity,
                                        spacing,
                                        model,
                                        nodes,
                                        steps,
                                        theta,
                                    });
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    all
}

fn extension(out_dir: &str, confirm_cap: Option<usize>, threads: usize, smoke: bool) {
    let cases = extension_matrix(smoke);
    let results = parallel(&cases, threads, |p| {
        step(
            &extension_grid(p),
            p.maturity,
            p.steps,
            p.theta,
            declared_cap(p.nodes, confirm_cap),
        )
    });
    let described: Vec<(String, Vec<String>)> = cases
        .iter()
        .map(|p| {
            let json = format!(
                "\"contract\":\"{}\",\"volatility\":{},\"maturity\":{},\"spacing\":\"{:?}\",\
                 \"model\":\"{:?}\",\"nodes\":{},\"steps\":{},\"theta\":{}",
                p.name, p.volatility, p.maturity, p.spacing, p.model, p.nodes, p.steps, p.theta
            );
            let keys = vec![
                format!("contract    {}", p.name),
                format!("spacing     {:?}", p.spacing),
                format!("model       {:?}", p.model),
                format!("volatility  {}", p.volatility),
                format!("maturity    {}", p.maturity),
                format!("nodes       {}", p.nodes),
                format!("steps       {}", p.steps),
                format!("theta       {}", p.theta),
                format!("contract x theta  {} theta={}", p.name, p.theta),
            ];
            (json, keys)
        })
        .collect();
    report(out_dir, "extension-", &described, &results);
}

// ---------------------------------------------------------------------------
// Adversarial families: an obstacle at the floor of the exact unconstrained
// solution, so the exact contact set is empty or a touching point and every
// refusal is spurious by construction.

struct Adversary {
    family: &'static str,
    order: usize,
    // The dominance margin is about 2^-margin_bits.
    margin_bits: u32,
    seed: u64,
}

fn random_unit(state: &mut u64) -> f64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    ((z ^ (z >> 31)) >> 11) as f64 / (1u64 << 53) as f64
}

fn adversary_system(a: &Adversary) -> (Factored, Vec<f64>) {
    let n = a.order;
    let margin = f64::from_bits(u64::from(1023 - a.margin_bits) << 52);
    if a.family == "constant" {
        let system = Factored::new(vec![-1.0; n - 1], vec![2.0 + margin; n], vec![-1.0; n - 1]);
        return (system.expect("dominant"), vec![0.3; n]);
    }
    let mut state = a.seed;
    let lower: Vec<f64> = (0..n - 1)
        .map(|_| -(0.5 + 1.5 * random_unit(&mut state)))
        .collect();
    let upper: Vec<f64> = (0..n - 1)
        .map(|_| -(0.5 + 1.5 * random_unit(&mut state)))
        .collect();
    let diagonal: Vec<f64> = (0..n)
        .map(|i| {
            let below = if i > 0 { -lower[i - 1] } else { 0.0 };
            let above = if i + 1 < n { -upper[i] } else { 0.0 };
            below + above + margin * (0.5 + 1.5 * random_unit(&mut state))
        })
        .collect();
    let rhs = (0..n)
        .map(|_| 0.1 + 0.9 * random_unit(&mut state))
        .collect();
    (
        Factored::new(lower, diagonal, upper).expect("dominant"),
        rhs,
    )
}

fn adversary(a: &Adversary) -> String {
    let n = a.order;
    let (system, rhs) = adversary_system(a);
    let exact = exact_sweep(&system.lower, &system.diagonal, &system.upper, &rhs, None);
    let floor: Vec<f64> = (0..n).map(|k| exact.value(k)).collect();
    let free = solve_once(&system, &rhs, &vec![-f64::MAX; n]);
    free.result.expect("unconstrained solve");
    let mut forward_error = 0.0_f64;
    for k in 0..n {
        assert!(floor[k] > 0.0 && exact.minus(k, floor[k]) >= 0.0);
        forward_error = forward_error.max((exact.minus(k, free.out[k]) / floor[k]).abs());
    }
    // One obstacle row at a time: every row the rounded solve computed below
    // the floor of the exact value.
    let (mut candidates, mut refused, mut max_excess, mut worst) = (0, 0, 0.0_f64, None);
    let (mut repaired, mut repaired_exact) = (0, 0);
    for j in 0..n {
        if free.out[j] >= floor[j] {
            continue;
        }
        candidates += 1;
        let mut obstacle = vec![-f64::MAX; n];
        obstacle[j] = floor[j];
        let solve = solve_once(&system, &rhs, &obstacle);
        if let Err(Error::NotComplementary(row)) = solve.result {
            refused += 1;
            let (attempt, x) = fallback(&system, &rhs, &obstacle);
            if attempt.admitted {
                repaired += 1;
                repaired_exact +=
                    usize::from(exactly_within_twice_bound(&system, &rhs, &obstacle, &x));
            }
            let (residual, bound) = system.check_row(&rhs, &solve.out, row);
            if residual.abs() / bound > max_excess {
                max_excess = residual.abs() / bound;
                worst = Some((obstacle, solve.out, row));
            }
        } else {
            solve.result.expect("only a complementarity refusal");
        }
    }
    // The worst single-row refusal, confirmed exactly.
    let worst_confirmed = worst.map(|(obstacle, out, row)| {
        let refusal = classify(&system, &rhs, &obstacle, &out, row);
        assert!(refusal.exact_solves, "spurious by construction");
        refusal
    });
    // The obstacle at the floor of every row.
    let hugging = solve_once(&system, &rhs, &floor);
    let mut hugging_fallback = "null".to_string();
    let (hugging_refused, hugging_excess, hugging_raised) = match hugging.result {
        Ok(()) => (false, 0.0, 0),
        Err(Error::NotComplementary(row)) => {
            let refusal = classify(&system, &rhs, &floor, &hugging.out, row);
            assert!(refusal.exact_solves, "spurious by construction");
            hugging_fallback = format!(
                "{{\"admitted\":{},\"exact\":{},\"iterations\":{}}}",
                refusal.fallback.admitted, refusal.fallback_exact, refusal.fallback.iterations
            );
            (true, refusal.excess, refusal.falsely_raised)
        }
        Err(error) => panic!("{error:?}"),
    };
    format!(
        "{{\"family\":\"{}\",\"order\":{n},\"margin_bits\":{},\"seed\":{},\
         \"forward_error_in_u\":{:e},\"candidates\":{candidates},\"refused\":{refused},\
         \"max_excess\":{max_excess:e},\"worst\":{},\"hugging_refused\":{hugging_refused},\
         \"hugging_excess\":{hugging_excess:e},\"hugging_falsely_raised\":{hugging_raised},\
         \"fallback_admitted\":{repaired},\"fallback_exact\":{repaired_exact},\
         \"hugging_fallback\":{hugging_fallback}}}",
        a.family,
        a.margin_bits,
        a.seed,
        forward_error * (1u64 << 53) as f64,
        worst_confirmed.map_or("null".to_string(), |r| format!("{{{}}}", r.json())),
    )
}

fn adversarial(out_dir: &str, threads: usize, smoke: bool) {
    std::fs::create_dir_all(out_dir).expect("output directory");
    let mut cases = Vec::new();
    let orders: &[usize] = if smoke {
        &[11, 41]
    } else {
        &[11, 41, 161, 641]
    };
    for &order in orders {
        for margin_bits in (4..=48).step_by(if smoke { 22 } else { 4 }) {
            cases.push(Adversary {
                family: "constant",
                order,
                margin_bits,
                seed: 0,
            });
            for seed in 1..=if smoke { 1 } else { 8 } {
                cases.push(Adversary {
                    family: "random",
                    order,
                    margin_bits,
                    seed,
                });
            }
        }
    }
    let lines = parallel(&cases, threads, adversary);
    std::fs::write(
        format!("{out_dir}/adversarial.jsonl"),
        lines.join("\n") + "\n",
    )
    .expect("adversarial");
    for line in &lines {
        println!("{line}");
    }
}

// The 41-row refusal of docs/tridiagonal.md.
fn witness() -> Refusal {
    const N: usize = 41;
    let diagonal = vec![2.0 + f64::from_bits(0x3e10_0000_0000_0000); N];
    let system = Factored::new(vec![-1.0; N - 1], diagonal, vec![-1.0; N - 1]).expect("dominant");
    let rhs = vec![0.3; N];
    let mut obstacle = vec![-f64::MAX; N];
    obstacle[39] = f64::from_bits(0x4027_ffff_c658_009e);
    let solve = solve_once(&system, &rhs, &obstacle);
    assert_eq!(solve.result, Err(Error::NotComplementary(40)));
    classify(&system, &rhs, &obstacle, &solve.out, 40)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let option = |name: &str| {
        args.iter()
            .position(|a| a == name)
            .and_then(|i| args.get(i + 1))
    };
    let threads = option("--threads").map_or_else(
        || std::thread::available_parallelism().map_or(1, usize::from),
        |t| t.parse().expect("thread count"),
    );
    let out_dir = option("--out").map_or("target/obstacle-refusals", String::as_str);
    let smoke_run = args.iter().any(|a| a == "--smoke");
    match args.first().map(String::as_str) {
        Some("put") => {
            let cases = if smoke_run {
                smoke(option("--nodes").map_or(60, |n| n.parse().expect("nodes")))
            } else {
                matrix()
            };
            let cap = option("--confirm-cap").map(|c| c.parse().expect("cap"));
            put(out_dir, cases, cap, threads);
        }
        Some("extension") => {
            let cap = option("--confirm-cap").map(|c| c.parse().expect("cap"));
            extension(out_dir, cap, threads, smoke_run);
        }
        Some("adversarial") => adversarial(out_dir, threads, smoke_run),
        Some("witness") => println!("{{{}}}", witness().json()),
        Some("price") => {
            // One American option stepped with `solve_obstacle_policy_into`,
            // each step continuing from the returned solution: the value at
            // the strike, which sits on a node.
            let number = |name: &str, default: f64| {
                option(name).map_or(default, |v| v.parse().expect("a number"))
            };
            let p = Params {
                call: args.iter().any(|a| a == "--call"),
                rate: number("--rate", 0.05),
                dividend: number("--dividend", 0.0),
                volatility: number("--volatility", 0.2),
                maturity: number("--maturity", 1.0),
                coordinate: if args.iter().any(|a| a == "--price-grid") {
                    Coordinate::Price
                } else {
                    Coordinate::Log
                },
                nodes: number("--nodes", 400.0) as usize,
                steps: number("--steps", 400.0) as usize,
                theta: number("--theta", 1.0),
                offset: 0.0,
                strike: number("--strike", 100.0),
            };
            println!("{}", price(&p));
        }
        Some("policy-cost") => {
            // Same-host cost of a refused sweep and of the policy route on it:
            // an obstacle met on the middle third of the rows.
            for n in [100_usize, 400, 1600] {
                let system = Factored::new(vec![-1.0; n - 1], vec![2.5; n], vec![-1.0; n - 1])
                    .expect("dominant");
                let rhs: Vec<f64> = (0..n)
                    .map(|i| {
                        if (n / 3..2 * n / 3).contains(&i) {
                            -4.0
                        } else {
                            1.0
                        }
                    })
                    .collect();
                let obstacle: Vec<f64> = (0..n)
                    .map(|i| {
                        if (n / 3..2 * n / 3).contains(&i) {
                            0.25
                        } else {
                            -9.0
                        }
                    })
                    .collect();
                let (mut pivots, mut normalized) = (vec![0.0; n], vec![0.0; n - 1]);
                let factors =
                    DominantTridiagonal::new(&system.lower, &system.diagonal, &system.upper)
                        .expect("dominant")
                        .factor_into(&mut pivots, &mut normalized)
                        .expect("factors");
                let (mut wp, mut wc, mut out) = (vec![0.0; n], vec![0.0; n - 1], vec![0.0; n]);
                let rounds = 2_000_000 / n;
                let mut samples = [[0.0_f64; 2]; 15];
                let mut solves = 0;
                for sample in &mut samples {
                    let start = std::time::Instant::now();
                    for _ in 0..rounds {
                        let refused = factors.solve_obstacle_into(
                            std::hint::black_box(&rhs),
                            std::hint::black_box(&obstacle),
                            &mut out,
                        );
                        assert!(refused.is_err());
                    }
                    sample[0] = start.elapsed().as_secs_f64() * 1e9 / (rounds * n) as f64;
                    let start = std::time::Instant::now();
                    for _ in 0..rounds {
                        solves = factors
                            .solve_obstacle_policy_into(
                                std::hint::black_box(&rhs),
                                std::hint::black_box(&obstacle),
                                &mut wp,
                                &mut wc,
                                &mut out,
                            )
                            .expect("admitted");
                    }
                    sample[1] = start.elapsed().as_secs_f64() * 1e9 / (rounds * n) as f64;
                }
                let median = |k: usize| {
                    let mut v: Vec<f64> = samples.iter().map(|s| s[k]).collect();
                    v.sort_by(f64::total_cmp);
                    (v[7], v[0], v[14])
                };
                println!(
                    "order {n}: refused sweep {:?} ns/row, policy route ({solves} policy solves) {:?} ns/row (median, min, max of 15)",
                    median(0),
                    median(1)
                );
            }
        }
        Some("exact-cost") => {
            // Seconds for one exact classification at this order.
            let n = option("--nodes").map_or(1600, |n| n.parse().expect("nodes"));
            let a = Adversary {
                family: "random",
                order: n,
                margin_bits: 10,
                seed: 1,
            };
            let (system, rhs) = adversary_system(&a);
            let start = std::time::Instant::now();
            let exact = exact_sweep(&system.lower, &system.diagonal, &system.upper, &rhs, None);
            println!(
                "order {n}: {:.2} s, {} bits in the determinant",
                start.elapsed().as_secs_f64(),
                exact.d[n].m.bits()
            );
        }
        _ => {
            eprintln!(
                "usage: obstacle-refusals <put|extension|adversarial|witness|price|exact-cost|policy-cost> [--out DIR] [--threads N] \
                 [--confirm-cap N] [--smoke [--nodes N]]"
            );
            std::process::exit(2);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rounded_allowance_is_not_the_published_tolerance() {
        let system = Factored::new(vec![], vec![9.0 / 128.0], vec![]).unwrap();
        let x = [f64::from_bits(250)];
        // In units of η: the planted residual is 17.578125. The rounded
        // allowance doubled is 18, but the published 2τ is about 17.125.
        assert_eq!(2.0 * system.check_row(&[0.0], &x, 0).1, f64::from_bits(18));
        assert!(!exactly_within_twice_bound(&system, &[0.0], &[0.0], &x));
        assert!(exactly_within_twice_bound(
            &system,
            &[0.0],
            &[0.0],
            &[f64::from_bits(240)]
        ));
    }

    #[test]
    fn unbounded_refusal_metrics_are_json_null_not_infinity_tokens() {
        let mut r = witness();
        r.domain_ratio_nondegenerate = f64::INFINITY;
        r.domain_ratio = f64::NEG_INFINITY;
        r.fallback_error = f64::NAN;
        let obj: serde_json::Value = serde_json::from_str(&format!("{{{}}}", r.json())).unwrap();
        for key in [
            "domain_ratio_nondegenerate",
            "domain_ratio",
            "fallback_error",
        ] {
            assert_eq!(obj.get(key), Some(&serde_json::Value::Null));
        }
    }

    #[test]
    #[ignore = "replay two 1,600-row grids with exact classification"]
    fn rounded_prefix_certifies_the_six_subnormal_band_put_cases() {
        let all = extension_matrix(false);
        for id in [2759, 2783] {
            let p = &all[id];
            let results = step(&extension_grid(p), p.maturity, p.steps, p.theta, 4);
            assert_eq!(results.confirmed.len(), 4);
            for (expected, (step, r)) in results.confirmed.iter().enumerate() {
                assert_eq!(*step, expected);
                assert!(r.fallback.admitted && r.fallback_exact);
                assert_eq!(r.barrier_check, "pass", "run {id}, step {step}");
                assert_eq!(r.barrier_obstruction_row, None);
            }
        }
    }

    #[test]
    fn excluding_a_witness_needs_all_rows_not_just_a_weak_contact() {
        let a = Factored::new(vec![0.0], vec![1.0; 2], vec![0.0]).unwrap();
        let tiny = f64::from_bits(1);
        let zero = [0.0; 2];
        assert_eq!(
            barrier_obstruction_row(&a, &[-tiny, 0.0], &zero, &zero),
            Some(0)
        );
        // Same local evidence at row 0, but this comparison vector fails
        // A*v >= b-T on row 1. A better vector supplies the missing bound.
        assert_eq!(
            barrier_obstruction_row(&a, &[-tiny, 1.0], &zero, &zero),
            None
        );
        assert_eq!(
            barrier_obstruction_row(&a, &[-tiny, 1.0], &zero, &[0.0, 1.0]),
            Some(0)
        );
        // Negative zero does not exclude a prefix. An ordinary negative RHS
        // need not exclude designation as a contact either.
        assert_eq!(
            barrier_obstruction_row(&a, &[-0.0, 0.0], &zero, &zero),
            None
        );
        assert_eq!(
            barrier_obstruction_row(&a, &[-1.0, 0.0], &zero, &zero),
            None
        );
    }

    #[test]
    fn zero_floor_needs_no_positive_gap_but_its_neighbours_still_count() {
        let a = Factored::new(vec![-1.0], vec![2.0, 2.0], vec![-1.0]).unwrap();
        // Exactly tied at zero, including a negative zero in the input.
        assert_eq!(
            barrier_check(&a, &[-0.0, 0.0], &[0.0; 2], &[0.0; 2]),
            "pass"
        );
        // Sign protection does not apply to a tiny positive obstacle.
        let tiny = f64::from_bits(1);
        assert_eq!(
            barrier_check(&a, &[0.0; 2], &[0.0, tiny], &[0.0, tiny]),
            "contact"
        );
        // At row 0 -η/2 is an exact tie and rounds to -0. At row 1 the
        // diagonal is also 2, but the pivot is 1.5: -η/1.5 stays negative.
        assert_eq!(
            barrier_check(&a, &[-tiny, 0.0], &[0.0; 2], &[0.0; 2]),
            "pass"
        );
        assert_eq!(
            barrier_check(&a, &[0.0, -tiny], &[0.0; 2], &[0.0; 2]),
            "contact"
        );
        assert!(!prefix_rhs(-tiny, 2.0_f64.next_down()));
        assert!(!prefix_rhs(-f64::MAX, tiny));
    }

    #[test]
    fn a_nonnegative_prefix_needs_a_nonnegative_boundary() {
        let a = Factored::new(vec![-1.0; 2], vec![3.0; 3], vec![-1.0; 2]).unwrap();
        assert_eq!(
            barrier_check(&a, &[0.0, 0.0, -1.0], &[0.0, 0.0, 1.0], &[0.0, 0.0, 1.0]),
            "pass"
        );
        let a = Factored::new(vec![-1.0], vec![2.0; 2], vec![-1.0]).unwrap();
        // Forward substitution gives zero at the first row; backward
        // substitution can import a negative value from the second.
        assert_eq!(
            barrier_check(&a, &[0.0, -1.0], &[0.0, -2.0], &[0.0, -0.5]),
            "gap"
        );
    }

    #[test]
    fn a_barrier_witness_need_not_be_a_solution() {
        let a = Factored::new(vec![], vec![2.0], vec![]).unwrap();
        // Exact solution 1, witness 1.125. No call to the obstacle solver.
        assert_eq!(barrier_check(&a, &[2.0], &[0.5], &[1.125]), "pass");
        assert_eq!(
            barrier_check(&a, &[2.0], &[0.5], &[0.25]),
            "shape-or-witness"
        );
    }

    // A policy problem whose exact solution is chosen first, in small dyadics:
    // rows `contact` rest on the obstacle, the others lie above it. The
    // obstacle and right-hand side are then set so that every row clears the
    // margin `policy_succeeds` needs by as little as binary64 allows.
    fn just_inside(n: usize, margin_bits: u32, scale: f64) -> (Factored, [Vec<f64>; 3]) {
        let margin = f64::from_bits(u64::from(1023 - margin_bits) << 52);
        let lower: Vec<f64> = (1..n).map(|i| -0.5 - 0.25 * (i % 4) as f64).collect();
        let upper: Vec<f64> = (1..n).map(|i| -0.5 - 0.25 * (i % 3) as f64).collect();
        let diagonal: Vec<f64> = (0..n)
            .map(|i| {
                let below = if i > 0 { -lower[i - 1] } else { 0.0 };
                let above = if i + 1 < n { -upper[i] } else { 0.0 };
                below + above + margin * (1 + i % 2) as f64
            })
            .collect();
        let system = Factored::new(lower, diagonal, upper).unwrap();
        let x: Vec<f64> = (0..n).map(|i| scale * (1 + i % 3) as f64).collect();
        // Interior blocks of three rows in contact, between free ones.
        let contact = |i: usize| i % 6 >= 2 && i % 6 < 5;
        let product: Vec<f64> = (0..n)
            .map(|i| {
                let row = exact_row_residual(&system, &vec![0.0; n], &x, i, x[i]);
                let value = ratio_trunc(&row, &Dy::one());
                assert_eq!(row.sub(&Dy::from_f64(value)).sign(), 0, "A x is exact");
                value
            })
            .collect();
        // The needs grow with the data they place: start from the solution
        // itself, then allow for that growth.
        let needs = domain_needs(&system, &product, &x).expect("a domain");
        let slack = 1.0 + 1.0 / 1024.0;
        let below = |v: f64, gap: f64| {
            let mut g = v - gap;
            while v - g < gap {
                g = g.next_down();
            }
            g
        };
        let (mut rhs, mut obstacle) = (product.clone(), x.clone());
        for i in 0..n {
            if contact(i) {
                rhs[i] = below(product[i], needs[i].0 * slack);
            } else {
                obstacle[i] = below(x[i], needs[i].1 * slack);
            }
        }
        (system, [x, rhs, obstacle])
    }

    #[test]
    fn policy_iteration_succeeds_just_inside_its_proved_domain() {
        let (mut nearest, mut decided) = (f64::INFINITY, 0);
        for n in [6, 7, 12, 41, 160] {
            for margin_bits in [0, 4, 10, 16, 22] {
                for scale in [1.0, scale2(1.0, -40), scale2(1.0, 60)] {
                    let case = format!("order {n}, margin 2^-{margin_bits}, scale {scale:e}");
                    let (system, [x, rhs, obstacle]) = just_inside(n, margin_bits, scale);
                    // Every row is inside, and none by more than an eighth.
                    let needs = domain_needs(&system, &rhs, &obstacle).unwrap();
                    for i in 0..n {
                        let ratio = if x[i] == obstacle[i] {
                            ratio_trunc(&exact_row_residual(&system, &rhs, &x, i, x[i]), &Dy::one())
                                / needs[i].0
                        } else {
                            // The free rows solve the system exactly.
                            assert_eq!(exact_row_residual(&system, &rhs, &x, i, x[i]).sign(), 0);
                            (x[i] - obstacle[i]) / needs[i].1
                        };
                        assert!(
                            ratio > 1.0 + 1e-6 && ratio < 1.125,
                            "{case}, row {i}: {ratio}"
                        );
                        nearest = nearest.min(ratio);
                    }
                    let (result, out) = fallback(&system, &rhs, &obstacle);
                    assert!(
                        result.admitted && result.iterations <= 6 * n + 1,
                        "{case}: {result:?}"
                    );
                    assert!(
                        exactly_within_twice_bound(&system, &rhs, &obstacle, &out),
                        "{case}"
                    );
                    // The sweep admits some of these within its tolerance. Where
                    // the policy decides, its contact set is the exact one.
                    if result.iterations > 0 {
                        decided += 1;
                        for i in 0..n {
                            let held = out[i] == obstacle[i];
                            assert_eq!(held, x[i] == obstacle[i], "{case}, row {i}");
                        }
                    }
                }
            }
        }
        assert!(nearest < 1.01 && decided > 40, "{nearest} {decided}");
    }

    // The near-contact refusals policy iteration cannot resolve put one
    // obstacle at the exact solution rounded down, so its gap is below
    // `2u |x*| <= 2u X`, while the domain needs more than `E >= 6u X`.
    #[test]
    fn unresolved_near_contact_refusals_are_outside_the_proved_domain() {
        let mut unresolved = 0;
        for margin_bits in [24, 32, 40] {
            for seed in 1..=4 {
                let (system, rhs) = adversary_system(&Adversary {
                    family: "random",
                    order: 41,
                    margin_bits,
                    seed,
                });
                let n = rhs.len();
                let exact = exact_sweep(&system.lower, &system.diagonal, &system.upper, &rhs, None);
                let floor: Vec<f64> = (0..n).map(|k| exact.value(k)).collect();
                // Obstacles the solution clears easily, so that the data scale
                // `X` is the solution's own and not that of a sentinel.
                let clear: Vec<f64> = floor.iter().map(|v| -v).collect();
                for j in 0..n {
                    let mut obstacle = clear.clone();
                    obstacle[j] = floor[j];
                    if solve_once(&system, &rhs, &obstacle).result.is_ok()
                        || fallback(&system, &rhs, &obstacle).0.admitted
                    {
                        continue;
                    }
                    unresolved += 1;
                    let gap = exact.minus(j, floor[j]);
                    if let Some(needs) = domain_needs(&system, &rhs, &obstacle) {
                        assert!(gap >= 0.0 && 2.0 * gap < needs[j].1, "row {j}: {gap:e}");
                    }
                }
            }
        }
        assert!(unresolved > 0);
    }

    #[test]
    fn the_exact_sweep_solves_a_two_row_problem_by_hand() {
        // 2x + y = 3, x + 2y = 3 gives (1, 1); an obstacle of 1.5 on the last
        // row raises it and the first row follows: (3 - 1.5) / 2.
        let exact = exact_sweep(&[1.0], &[2.0, 2.0], &[1.0], &[3.0, 3.0], Some(&[0.0, 1.5]));
        assert!(exact.solves());
        assert_eq!((exact.value(0), exact.value(1)), (0.75, 1.5));
        assert_eq!(exact.contact, [false, true]);
        let free = exact_sweep(&[1.0], &[2.0, 2.0], &[1.0], &[3.0, 3.0], None);
        assert_eq!((free.value(0), free.value(1)), (1.0, 1.0));
    }

    #[test]
    fn the_exact_sweep_reports_a_contact_set_it_cannot_solve() {
        // An obstacle met only at the first row: the backward sweep computes
        // the last row before it knows the first is raised.
        let exact = exact_sweep(
            &[-1.0],
            &[2.0, 2.0],
            &[-1.0],
            &[1.0, 1.0],
            Some(&[5.0, 0.0]),
        );
        assert_eq!(exact.bad_row, Some(1));
    }

    #[test]
    fn the_documented_witness_is_a_spurious_refusal() {
        let refusal = witness();
        assert!(refusal.exact_solves && refusal.exact_contact_rows == 0);
        assert!(refusal.predecessor_in_contact && refusal.falsely_raised == 1);
        assert!(refusal.gap_before > 0.0 && refusal.excess > 1.0 && refusal.excess < 1.1);
    }

    #[test]
    fn dyadic_conversion_truncates_toward_zero() {
        let third = ratio_trunc(&Dy::from_f64(1.0), &Dy::from_f64(3.0));
        assert_eq!(third, f64::from_bits(0x3fd5_5555_5555_5555));
        assert_eq!(ratio_trunc(&Dy::from_f64(-7.5), &Dy::from_f64(2.5)), -3.0);
        let tiny = f64::from_bits(3);
        assert_eq!(ratio_trunc(&Dy::from_f64(tiny), &Dy::one()), tiny);
    }
}
