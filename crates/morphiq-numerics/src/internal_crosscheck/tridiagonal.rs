//! Compare `linalg::tridiagonal` with Coq (`formal/ln/TridiagonalOps.v`):
//! the admissions, factorization, solve, the combined pass, the obstacle
//! sweep, its policy iteration and the certificates.
use super::{SplitMix64, String};
use crate::linalg::tridiagonal::{
    DominantTridiagonal, Error, POLICY_RETAKES_REFUSED, RELEASE_LIMIT_WITNESS, UnpivotedTridiagonal,
};
use std::fmt::Write as _;
use std::vec;
use std::vec::Vec;

fn code<T>(r: &Result<T, Error>) -> [u64; 2] {
    let (code, row) = match r {
        Ok(_) => (0, 0),
        Err(Error::Shape) => (1, 0),
        Err(Error::NonFinite) => (2, 0),
        Err(Error::NotDominant(i)) => (3, *i),
        Err(Error::NonPositiveDiagonal(i)) => (4, *i),
        Err(Error::SameSignLink(i)) => (5, *i),
        Err(Error::ZeroPivot(i)) => (6, *i),
        Err(Error::Range) => (7, 0),
        Err(Error::NotComplementary(i)) => (8, *i),
    };
    [code, row as u64]
}

fn words(out: &mut String, values: &[u64]) {
    for w in values {
        write!(out, " {w:016x}").unwrap();
    }
}

fn floats(out: &mut String, values: &[f64]) {
    for x in values {
        write!(out, " {:016x}", x.to_bits()).unwrap();
    }
}

struct System {
    lower: Vec<f64>,
    diagonal: Vec<f64>,
    upper: Vec<f64>,
    rhs: Vec<f64>,
    obstacle: Vec<f64>,
}

// Returns the policy iteration's outcome where the line reached it.
fn emit(out: &mut String, s: &System) -> Option<Result<usize, Error>> {
    let mut policy_outcome = None;
    let n = s.diagonal.len();
    write!(out, "tridiagonal {:016x}", n as u64).unwrap();
    for values in [&s.lower, &s.diagonal, &s.upper, &s.rhs, &s.obstacle] {
        floats(out, values);
    }
    out.push_str(" :");
    let dominant = DominantTridiagonal::new(&s.lower, &s.diagonal, &s.upper);
    words(out, &code(&dominant));
    floats(
        out,
        &[dominant.as_ref().map_or(0.0, |m| m.dominance_margin())],
    );
    words(
        out,
        &code(&crate::linalg::tridiagonal::SignTridiagonal::new(
            &s.lower,
            &s.diagonal,
            &s.upper,
        )),
    );
    let unpivoted = UnpivotedTridiagonal::new(&s.lower, &s.diagonal, &s.upper);
    words(out, &code(&unpivoted));
    let mut x = vec![0.0; n];
    if let Ok(matrix) = unpivoted {
        let mut p = vec![0.0; n];
        let mut c = vec![0.0; n.saturating_sub(1)];
        let factored = matrix.factor_into(&mut p, &mut c).map(|_| ());
        words(out, &code(&factored));
        if factored.is_ok() {
            floats(out, &p);
            floats(out, &c);
            let factors = matrix.factor_into(&mut p, &mut c).unwrap();
            let solved = factors.solve_into(&s.rhs, &mut x);
            words(out, &code(&solved));
            if solved.is_ok() {
                floats(out, &x);
            } else {
                x.copy_from_slice(&s.rhs);
            }
            let minimum = factors.min_abs_pivot();
            words(out, &[u64::from(minimum.is_some())]);
            floats(out, &[minimum.unwrap_or(0.0)]);
            let mut swept = vec![0.0; n];
            let verdict = factors.solve_obstacle_into(&s.rhs, &s.obstacle, &mut swept);
            // A row refusal leaves the sweep in the output.
            if matches!(verdict, Ok(()) | Err(Error::NotComplementary(_))) {
                words(out, &[0, 0]);
                floats(out, &swept);
            }
            words(out, &code(&verdict));
            // The sweep, then policy iteration where the sweep is refused.
            let mut policy = vec![0.0; n];
            let (mut wp, mut wc) = (vec![0.0; n], vec![0.0; n.saturating_sub(1)]);
            let solves = factors.solve_obstacle_policy_into(
                &s.rhs,
                &s.obstacle,
                &mut wp,
                &mut wc,
                &mut policy,
            );
            words(out, &code(&solves));
            policy_outcome = Some(solves);
            if let Ok(solves) = solves {
                words(out, &[solves as u64]);
                floats(out, &policy);
            }
        } else {
            x.copy_from_slice(&s.rhs);
        }
        let residual = matrix_residual(&s.lower, &s.diagonal, &s.upper, &s.rhs, &x);
        if let Some(r) = residual {
            words(out, &code(&r));
            floats(out, &[r.unwrap_or(0.0)]);
        }
    }
    let mut p = vec![0.0; n];
    let mut c = vec![0.0; n.saturating_sub(1)];
    if let Ok(matrix) = DominantTridiagonal::new(&s.lower, &s.diagonal, &s.upper)
        && let Ok(factors) = matrix.factor_into(&mut p, &mut c)
    {
        let certificate = factors.certify(&s.rhs, &x);
        words(out, &code(&certificate));
        let (r, e) = certificate.map_or((0.0, 0.0), |c| (c.max_residual(), c.max_solution_error()));
        floats(out, &[r, e]);
    }
    let mut p = vec![0.0; n];
    let mut c = vec![0.0; n.saturating_sub(1)];
    let mut y = vec![0.0; n];
    let combined = DominantTridiagonal::factor_solve_into(
        &s.lower,
        &s.diagonal,
        &s.upper,
        &mut p,
        &mut c,
        &s.rhs,
        &mut y,
    )
    .map(|f| f.min_abs_pivot());
    words(out, &code(&combined));
    if combined.is_ok() {
        let margin = DominantTridiagonal::new(&s.lower, &s.diagonal, &s.upper)
            .unwrap()
            .dominance_margin();
        floats(out, &[margin]);
        floats(out, &p);
        floats(out, &c);
        floats(out, &y);
    }
    out.push('\n');
    policy_outcome
}

/// The residual certificate needs successful factors in the public API; where
/// the matrix does not factor there is no residual to compare.
fn matrix_residual(
    lower: &[f64],
    diagonal: &[f64],
    upper: &[f64],
    rhs: &[f64],
    x: &[f64],
) -> Option<Result<f64, Error>> {
    let n = diagonal.len();
    let mut p = vec![0.0; n];
    let mut c = vec![0.0; n.saturating_sub(1)];
    let matrix = UnpivotedTridiagonal::new(lower, diagonal, upper).ok()?;
    let factors = matrix.factor_into(&mut p, &mut c).ok()?;
    Some(factors.certify_residual(rhs, x).map(|r| r.max_residual()))
}

/// A finite or special word: boundary binades, zeros and nonfinite values.
fn special(rng: &mut SplitMix64) -> f64 {
    const BINADES: [i32; 10] = [-1074, -1023, -1022, -537, -53, 0, 53, 511, 1022, 1023];
    let pick = rng.next_u64();
    match pick % 16 {
        0 => 0.0,
        1 => -0.0,
        2 => f64::INFINITY,
        3 => f64::NAN,
        4 => f64::MAX,
        _ => {
            let e = BINADES[(pick >> 8) as usize % BINADES.len()];
            let fraction = rng.next_u64() >> 12;
            let magnitude = if e < -1022 {
                1 + (fraction >> 40)
            } else {
                (u64::from((e + 1023).unsigned_abs()) << 52) | fraction
            };
            f64::from_bits(magnitude | ((pick >> 40) << 63))
        }
    }
}

fn unit(rng: &mut SplitMix64) -> f64 {
    (rng.next_u64() >> 11) as f64 * f64::from_bits((1023 - 53) << 52)
}

fn system(rng: &mut SplitMix64) -> System {
    let pick = rng.next_u64();
    let n = (pick % 7) as usize;
    let off = n.saturating_sub(1);
    let family = (pick >> 8) % 5;
    let scale = f64::from_bits((1023 + (pick >> 16) % 2040 - 1020) << 52);
    let link = |rng: &mut SplitMix64| match family {
        // M-matrix and dominant.
        0 | 1 => -unit(rng),
        // Dominant, mixed signs.
        2 => unit(rng) * 2.0 - 1.0,
        // Near the dominance boundary.
        3 => {
            if rng.next_u64() & 1 == 0 {
                1.0
            } else {
                -1.0
            }
        }
        _ => special(rng),
    };
    let lower: Vec<f64> = (0..off).map(|_| link(rng)).collect();
    let upper: Vec<f64> = (0..off).map(|_| link(rng)).collect();
    let diagonal: Vec<f64> = (0..n)
        .map(|_| match family {
            0 | 1 => 2.0 + unit(rng),
            2 => (if rng.next_u64() & 1 == 0 { 2.0 } else { -2.0 }) * (1.0 + unit(rng)),
            3 => 2.0 + f64::from_bits((1023 - 52) << 52) * ((rng.next_u64() % 5) as f64),
            _ => special(rng),
        })
        .collect();
    let scaled = |v: &[f64]| -> Vec<f64> {
        if family < 4 {
            v.iter().map(|x| x * scale).collect()
        } else {
            v.to_vec()
        }
    };
    let rhs: Vec<f64> = (0..n)
        .map(|_| {
            if family == 4 {
                special(rng)
            } else {
                (unit(rng) - 0.5) * scale
            }
        })
        .collect();
    // An obstacle below the solution, above it on the last rows, or anywhere.
    let shape = (pick >> 32) % 4;
    let obstacle: Vec<f64> = (0..n)
        .map(|i| match shape {
            0 => -1e300,
            1 if i >= n / 2 => unit(rng),
            1 => -10.0,
            2 => (unit(rng) - 0.5) * 2.0,
            _ => special(rng),
        })
        .collect();
    System {
        lower: scaled(&lower),
        diagonal: scaled(&diagonal),
        upper: scaled(&upper),
        rhs,
        obstacle,
    }
}

pub(super) fn write(out: &mut String) {
    let mut rng = SplitMix64::new(0x7163_726f_7373_0027);
    // (admitted sweeps, admitted after policy solves, refused, range, most solves)
    let mut coverage = (0, 0, 0, 0, 0);
    for _ in 0..6000 {
        let s = system(&mut rng);
        match emit(out, &s) {
            Some(Ok(0)) => coverage.0 += 1,
            Some(Ok(solves)) => {
                coverage.1 += 1;
                coverage.4 = coverage.4.max(solves);
            }
            Some(Err(Error::NotComplementary(_))) => coverage.2 += 1,
            Some(Err(Error::Range)) => coverage.3 += 1,
            _ => (),
        }
    }
    // A system on which policy iteration reaches a row after its last allowed
    // release (`RELEASE_LIMIT_WITNESS`).
    let [lower, diagonal, upper, rhs, obstacle] = RELEASE_LIMIT_WITNESS;
    let f = |b: &[u64]| b.iter().map(|&b| f64::from_bits(b)).collect::<Vec<f64>>();
    POLICY_RETAKES_REFUSED.with(|count| count.set(0));
    let witness = System {
        lower: f(lower),
        diagonal: f(diagonal),
        upper: f(upper),
        rhs: f(rhs),
        obstacle: f(obstacle),
    };
    assert!(matches!(
        emit(out, &witness),
        Some(Err(Error::NotComplementary(_)))
    ));
    assert!(POLICY_RETAKES_REFUSED.with(|count| count.get()) > 0);
    // The comparison covers policy iteration's every outcome.
    assert!(
        coverage.0 > 1000
            && coverage.1 > 500
            && coverage.2 > 200
            && coverage.3 > 100
            && coverage.4 > 2,
        "{coverage:?}"
    );
}
