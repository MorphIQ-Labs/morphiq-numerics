# Independent ordered row reductions

`reduce::RowBatch` is an immutable checked view of binary64 rows. The five
caller-output operations are:

| Operation | Per-row contract |
| --- | --- |
| `sum_rows_into(rows, out)` | `sum(row)` |
| `dot_rows_into(rows, shared, out)` | `dot(row, shared)` |
| `sum_squares_rows_into(rows, out)` | `sum_squares(row)` |
| `max_abs_rows_into(rows, out)` | `max_abs(row)` |
| `complex_energy_rows_into(real, imaginary, out)` | `complex_energy` over paired row components |

Each result is the corresponding scalar result **bit for bit**. There is
no horizontal/tree reduction, FMA accumulation, implicit compensation,
rescaling, or NaN omission. Input row order, neighbouring rows, grouping
and SIMD width do not change a row's result. No parallel scheduler is provided.

## Checked layout and ownership

For logical row `r` and column `c`, the view selects

```text
data[r * row_stride + c * column_stride]
```

Strides count binary64 elements. Slice the input to choose an origin.
`row_major` uses `(columns, 1)`, `column_major` uses `(1, rows)`, and both
require exactly `rows * columns` input elements, with checked multiplication.
`strided` accepts explicit nonnegative strides and permits unused padding
and trailing storage. A zero stride explicitly repeats a row or component;
immutable read views may overlap. Negative strides are not represented.

For a nonempty view, construction checks both products and their sum in
the last accessed offset:

```text
(rows - 1) * row_stride + (columns - 1) * column_stride < data.len()
```

Every earlier offset is no larger, so this establishes addressability and
absence of integer overflow for evaluation. Empty dimensions access no
elements, irrespective of the strides. An immutable borrow keeps the storage
and validation tied together. Rust prevents a simultaneous mutable output
borrow from overlapping the input; there is no unsafe aliasing escape hatch.

Every output has exactly `rows` elements. The shared dot vector has exactly
`columns` elements. Complex views have equal logical shapes but may use
different strides and storage. These checks occur before any output write,
including on empty batches. Invalid dimensions/extents return
`ReductionError::Shape`, leaving the complete output unchanged.

The view is reusable: construction is O(1) and does not inspect numerical
values. Evaluation is O(rows * columns + rows), with bounded O(ISA width)
stack storage and no heap allocation, packing, or full-size temporary.
The caller owns output allocation and any conversion of its original storage.

## Complex storage

Two component views support split real/imaginary storage and scalar
interleaving without a new complex type. Native `[[f64; 2]]` arrays can be
borrowed using safe `as_flattened()`, with a component stride of two:

```rust
use morphiq_numerics::reduce::{RowBatch, complex_energy_rows_into};
let pairs = [[3.0, 4.0], [0.0, 0.0], [5.0, 12.0], [0.0, 0.0]];
let flat = pairs.as_flattened();
let re = RowBatch::strided(flat, 2, 2, 4, 2).unwrap();
let im = RowBatch::strided(&flat[1..], 2, 2, 4, 2).unwrap();
let mut out = [0.0; 2];
complex_energy_rows_into(re, im, &mut out).unwrap();
assert_eq!(out, [25.0, 169.0]);
```

For empty interleaved storage use empty component slices; do not take an
out-of-bounds `&flat[1..]` before constructing the empty view. Arbitrary
foreign complex structs are not promised a safe slice reinterpretation.
Their existing single-reduction component iterator remains available.
No purity-dependent accessor callback or extensible numeric trait is needed.

## Arithmetic and exceptional values

Nonempty sum, dot, squares and complex rows initialize from the first term,
then visit columns left to right. A singleton negative-zero sum retains its
sign. Empty rows return positive zero. Maximum takes absolute values and
propagates a NaN if any input is NaN; all-zero maximum is positive zero.

NaN payload precedence is per row and logical column, independent of layout.
For dot, the row operand precedes the shared vector at the same column.
For complex energy, real precedes imaginary. The first original NaN is
returned unchanged, including its sign and signaling payload. Without an
input NaN, an arithmetic-created NaN is the canonical quiet NaN
`0x7ff8000000000000`. NaN results require a cold scan of that row's inputs;
one exceptional lane cannot change any other row's result.

Infinities, product underflow and intermediate overflow follow the selected
scalar recurrence. The bounds and their domains in [reduce.md](reduce.md)
apply independently to sums, dots and sums of squares; maximum is exact on
finite input. [Complex energy's bound](energy-reductions.md) includes its
additive product-underflow term. Batching neither tightens nor weakens these
contracts, and no bound is inferred from sampled agreement.

## SIMD and assurance

Each SIMD lane is one independent row, with the row's original recurrence.
For sums, two independent full packets advance together to overlap the
addition dependency chains. Their accumulators are never merged; each row
still visits columns in order. A remaining single packet and scalar rows
use the same recurrence. Other reductions retain one packet at a time.
Column-major rows load contiguous lane packets. Other strides use bounded
lane gathers directly from the checked storage, never a packed matrix copy.
On aarch64, sum, dot, sum-of-squares, maximum and complex-energy batches whose column stride is one
share a kernel that slices four logical rows up front and advances four
independent row accumulators. The fixed private operation supplies each term
and its original scalar tail kernel; dot uses the checked shared vector at
the logical column, not a row-relative or packet-relative index. After first-term
initialization, two consecutive columns are processed per iteration. Each
accumulator receives the earlier column before the later column; there are
no partial sums to merge. This exposes consecutive loads and lets the compiler
vectorize across rows using ordinary Rust binary64 expressions. Correctness
does not depend on that vectorization.

Complex energy uses this route only when both component views have unit
column stride. Their row strides may still differ. The existing complex term
operation reads the imaginary component at the same logical row and column,
and tail rows pair the two checked row slices without casting or packing.
Mixed/interleaved column strides retain the generic route.

Every row slice has exactly `columns` entries. Their suffixes therefore have
equal numbers of two-element chunks and equal zero-or-one-element tails.
Zipping those chunks visits all remaining columns in order; a final unmatched
column is added once. Padding, overlapping rows and zero
row strides remain supported; the grouping requires neither dense storage nor
alignment. The final zero to three rows reuse the corresponding scalar API. This route
uses constant scratch space and the same first-term initialization, ordered
additions and row-local NaN normalization as the packet route. It is not
selected on x86, whose packet scheduling is unchanged.
On other targets, contiguous maximum rows reuse the existing scalar kernel.
Maximum's scalar combine operation compares the unsigned encodings of
sign-cleared magnitudes. Nonnegative finite encodings are ordered like their
values, infinity follows the largest finite value, and NaNs follow infinity.
Thus any NaN remains a NaN sentinel until the existing row scan restores the
first original input NaN, including its sign and signaling payload. Integer
maximum is exact and associative: compiler regrouping of those selections
does not reassociate floating-point arithmetic or change the selected magnitude.
Explicit SIMD packets retain their NaN-aware floating comparison implementation.
Grouped maximum rows complete their folds before restoring NaNs; the scalar
`max_abs` tail can return at its first NaN. Equal results do not imply equal
exceptional-input timing.
Full packets use the available NEON/SSE2/AVX2/AVX-512 backend; x86 cascades
through narrower available widths before scalar remainders. Zero-sized
batches/rows return without dispatch.

Without the `simd` feature on aarch64, the remaining strided layouts advance
four independent rows together, one logical column at a time. This shares
nearby input cache lines on column-major storage and overlaps row dependencies
without assuming equal component layouts. Every row starts with its own first
term; each of the remaining columns updates that row's accumulator once.
The zero to three remaining rows use the original scalar row recurrence.
This route uses four accumulators, no packing, and the same checked addressing
and post-fold NaN restoration. Other targets retain their scalar-row schedule.

`formal/binary64/ReductionBatch.v` proves the last-offset admission argument,
the exclusive end bound for contiguous row slices and full-packet index bounds
(also instantiated with width four for sliced and strided groups), and lifts the scalar
binary64 contracts pointwise to rows. `paired_column_index_bound` applies
that bound to two-column chunks starting at column one, including dot's shared
vector indexing; `paired_fold_ordered` proves that
two successive steps per iteration equal the original ordered fold for any
step function, including binary64 addition. `interleaved_fold_row` proves that
projecting one row from an interleaved fold gives its original fold, without
assuming associativity or commutativity. The extracted
model reads raw storage using the supplied dimensions and strides; corpus
inputs are not pre-gathered through the implementation. Source bindings,
exact scalar-bit/reference tests, explicit shape/error witnesses and the
determinism corpus support the model-to-execution correspondence. They do
not claim a verified compiler or processor.

`MaximumEncoding.v` uses `UlpOps.v`'s encoding-order results to prove finite
maximum magnitude, infinity, empty positive zero and first-original-NaN
semantics for the unsigned-word fold. Sign-cleared finite words have unique
values, including positive zero, so finite value equality determines their
bits. `peak_first` equates zero initialization with first-term initialization;
integer maximum's associativity permits exact regrouping. The extraction
driver checks this encoding model against the original scalar model on both
scalar and row maximum records before comparing with Rust. It reads logical
rows from the supplied raw storage and strides, without packing through Rust.

Performance qualification must distinguish natural row/column layouts and
any consumer packing cost, short/tail batches, public-call overhead and
dependent-call latency. SIMD structure alone is not a speedup claim.
