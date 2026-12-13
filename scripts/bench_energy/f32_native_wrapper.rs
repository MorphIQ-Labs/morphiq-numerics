//! Unpublished native benchmark bridge. No unsafe Rust or library FFI surface.
//!
//! C owns initialized, aligned Bank/Output objects for the duration of each
//! synchronous call and never aliases an Output with a Bank. Mangled symbols
//! are discovered from this exact build, not hard-coded as a public ABI.
#![forbid(unsafe_code)]

use morphiq_numerics::reduce::RowBatch;

pub const MAX_ROWS: usize = 32;
pub const MAX_COLUMNS: usize = 4096;
pub const STORAGE: usize = 3 * MAX_ROWS * MAX_COLUMNS + 32;

#[repr(C)]
pub struct Bank {
    pub x: [f64; STORAGE],
    pub y: [f64; STORAGE],
    pub rows: usize,
    pub columns: usize,
    pub layout: usize,
}

#[repr(C)]
pub struct Output {
    pub values: [f64; MAX_ROWS],
    pub count: usize,
}

#[repr(C)]
pub struct Layout {
    pub bank_size: usize,
    pub output_size: usize,
    pub x_offset: usize,
    pub y_offset: usize,
    pub rows_offset: usize,
    pub output_count_offset: usize,
}

impl Bank {
    fn validate(&self) {
        assert!(self.rows <= MAX_ROWS && self.columns <= MAX_COLUMNS && self.layout < 4);
    }

    // Construct the views in the gateway's own frame, as a caller building
    // them in place would. Out of line, both views returned through memory and
    // the gateway's copy reloaded them with wider loads: a store-forwarding
    // stall on every call that no view constructor or library check incurs.
    // Construction and validation remain inside the timing.
    #[inline(always)]
    fn views(&self) -> (RowBatch<'_>, RowBatch<'_>) {
        self.validate();
        let n = self.rows * self.columns;
        match self.layout {
            0 => (
                RowBatch::row_major(&self.x[..n], self.rows, self.columns).unwrap(),
                RowBatch::row_major(&self.y[..n], self.rows, self.columns).unwrap(),
            ),
            1 => {
                let data = &self.x[..2 * n];
                let imaginary = if data.is_empty() { data } else { &data[1..] };
                (
                    RowBatch::strided(data, self.rows, self.columns, 2 * self.columns, 2).unwrap(),
                    RowBatch::strided(imaginary, self.rows, self.columns, 2 * self.columns, 2).unwrap(),
                )
            }
            2 => (
                RowBatch::column_major(&self.x[..n], self.rows, self.columns).unwrap(),
                RowBatch::column_major(&self.y[..n], self.rows, self.columns).unwrap(),
            ),
            _ => (
                RowBatch::strided(&self.x[..2 * n], self.rows, self.columns, 2 * self.columns, 2)
                    .unwrap(),
                RowBatch::strided(&self.y[..3 * n], self.rows, self.columns, 3 * self.columns, 3)
                    .unwrap(),
            ),
        }
    }
}

// Fixed non-inlined gateways retain one identical C-ABI call boundary. This
// is not an inline-hint experiment on any numerical kernel.
#[inline(never)]
pub extern "C" fn bench_f32_layout() -> Layout {
    Layout {
        bank_size: core::mem::size_of::<Bank>(),
        output_size: core::mem::size_of::<Output>(),
        x_offset: core::mem::offset_of!(Bank, x),
        y_offset: core::mem::offset_of!(Bank, y),
        rows_offset: core::mem::offset_of!(Bank, rows),
        output_count_offset: core::mem::offset_of!(Output, count),
    }
}

/// The lane backend's name, as reported by the same `dispatch` the measured
/// entries use, so an untimed state check records the backend this process
/// actually selects (compile-time without `std`, run-time with it).
#[repr(C)]
pub struct BackendName {
    pub bytes: [u8; 16],
    pub len: usize,
}

struct Name;

impl morphiq_numerics_arch::WithSimd for Name {
    type Output = &'static str;
    fn with<S: morphiq_numerics_arch::Simd>(self, _: S) -> &'static str {
        S::NAME
    }
}

#[inline(never)]
pub extern "C" fn bench_lane_backend(out: &mut BackendName) {
    let name = morphiq_numerics_arch::dispatch(Name).as_bytes();
    out.bytes = [0; 16];
    out.bytes[..name.len()].copy_from_slice(name);
    out.len = name.len();
}

#[inline(never)]
pub extern "C" fn bench_f32_pair(bank: &Bank, out: &mut Output) {
    bank.validate();
    assert!(bank.rows == 1 && bank.layout == 0);
    let result = morphiq_numerics::fast::reduce::distance_energy(
        &bank.x[..bank.columns], &bank.y[..bank.columns],
    ).unwrap();
    out.values[0] = result.squared_distance;
    out.values[1] = result.reference_energy;
    out.count = 2;
}

#[inline(never)]
pub extern "C" fn bench_ordered_pair(bank: &Bank, out: &mut Output) {
    bank.validate();
    assert!(bank.rows == 1 && bank.layout == 0);
    let result = morphiq_numerics::reduce::distance_energy(
        &bank.x[..bank.columns], &bank.y[..bank.columns],
    ).unwrap();
    out.values[0] = result.squared_distance;
    out.values[1] = result.reference_energy;
    out.count = 2;
}

#[inline(never)]
pub extern "C" fn bench_f32_complex(bank: &Bank, out: &mut Output) {
    let (real, imaginary) = bank.views();
    morphiq_numerics::fast::reduce::complex_energy_rows_into(
        real, imaginary, &mut out.values[..bank.rows],
    ).unwrap();
    out.count = bank.rows;
}

#[inline(never)]
pub extern "C" fn bench_f32_complex_vector(bank: &Bank, out: &mut Output) {
    bank.validate();
    assert!(bank.rows == 1 && bank.layout == 1);
    let flat = &bank.x[..2 * bank.columns];
    let (pairs, remainder) = flat.as_chunks::<2>();
    assert!(remainder.is_empty());
    out.values[0] = morphiq_numerics::fast::reduce::complex_energy(pairs);
    out.count = 1;
}

#[inline(never)]
pub extern "C" fn bench_ordered_complex(bank: &Bank, out: &mut Output) {
    let (real, imaginary) = bank.views();
    morphiq_numerics::reduce::complex_energy_rows_into(
        real, imaginary, &mut out.values[..bank.rows],
    ).unwrap();
    out.count = bank.rows;
}
