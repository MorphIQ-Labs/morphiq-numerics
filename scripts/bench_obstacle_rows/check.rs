use morphiq_numerics::linalg::tridiagonal::UnpivotedTridiagonal as Matrix;
use std::io::{BufWriter, Write};
fn main() {
    let mut w = BufWriter::new(std::io::stdout().lock());
    let mut state: u64 = 22342321;
    let mut rnd = || {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        (state >> 32) as i32 as f64 / (1u64 << 31) as f64
    };
    for n in [0usize, 1, 2, 3, 4, 7, 8, 9, 17, 41, 126, 401] {
        let m = n.saturating_sub(1);
        for rep in 0..128 {
            let scale = match rep % 8 {
                0 => f64::MIN_POSITIVE / 4.,
                1 => f64::from_bits(1990 << 52),
                _ => 1.,
            };
            let a: Vec<_> = (0..m).map(|_| -scale * rnd().abs()).collect();
            let b: Vec<_> = (0..n).map(|_| scale * (2.0 + rnd().abs())).collect();
            let c: Vec<_> = (0..m)
                .map(|_| scale * if rep % 3 == 0 { rnd() } else { -rnd().abs() })
                .collect();
            let mut rhs: Vec<_> = (0..n).map(|_| scale * rnd()).collect();
            let floor: Vec<_> = (0..n)
                .map(|i| match rep % 5 {
                    0 => -3.,
                    1 => {
                        if i < n / 2 {
                            -1.
                        } else {
                            1.
                        }
                    }
                    2 => -0.,
                    _ => rnd(),
                })
                .collect();
            if n > 0 && rep == 11 {
                rhs[n - 1] = f64::NAN
            }
            let mut p = vec![0.; n];
            let mut u = vec![0.; m];
            let f = Matrix::new(&a, &b, &c)
                .unwrap()
                .factor_into(&mut p, &mut u)
                .unwrap();
            let mut v = vec![0.; n];
            let mut t = vec![0.; m];
            for policy in [false, true] {
                let mut x = vec![-0.; n];
                let res = if policy {
                    f.solve_obstacle_policy_into(&rhs, &floor, &mut v, &mut t, &mut x)
                } else {
                    f.solve_obstacle_into(&rhs, &floor, &mut x).map(|()| 0)
                };
                writeln!(
                    w,
                    "{n} {rep} {policy} {res:?} {:?}",
                    x.iter().map(|v| v.to_bits()).collect::<Vec<_>>()
                )
                .unwrap();
            }
        }
    }
}
