# Fixed-grouped fast squared energies

`fast::reduce::distance_energy(x, y)`,
`fast::reduce::complex_energy(pairs)` and
`fast::reduce::complex_energy_rows_into(real, imaginary, out)` opt into a
fixed-grouped reduction with a **piecewise, per-output** numerical contract.
They do not change the existing ordered APIs or their identities.

## Arithmetic and representation

With `RN` denoting binary64 round-to-nearest, ties-to-even, form:

```text
D term: RN(RN(x[i] - y[i])²)
E term: RN(y[i]²)
C term: RN(RN(re[i]²) + RN(im[i]²))
```

Initialize 32 positive-zero partials. Logical term `i` is added to partial
`i mod 32`, in logical input order. Merge adjacent partials in levels with
strides 1, 2, 4, 8 and 16. Tail terms enter their residues before merging.
Products and additions round separately in this graph. The x86 underflow path
below evaluates the same rounded graph in scaled units using specified FMAs;
it does not change any rounded edge. There is no compensation, serial
post-merge tail or feature-dependent grouping.

The implementation seeds each populated partial directly from its first term,
then adds subsequent terms. Unpopulated residues remain positive zero.
`formal/fast/FastReduceFirstTerm.v` proves identical public-result bits to the
zero-initialized graph, including empty inputs and nonfinite owner selection;
intermediate NaN payload propagation is not substituted for original-input
payload restoration.

For a one-element distance/reference-energy input, the two square terms
are evaluated directly. Each non-NaN square is nonnegative, including positive
zero, so merging it with the padded zero residues preserves its bits. The same
per-output selector and nonfinite fallback apply. The public-bit equivalence
is proved by `FastReduceFirstTerm.singleton_pair_bits_unchanged`.

The distance/reference API borrows equal-length slices. Scalar complex energy
borrows `&[[f64; 2]]`, with each element ordered `[real, imaginary]`. The standard
pair slice makes incomplete pairs unrepresentable and borrows original storage
without packing. It shares the selected pair kernels, certificates and ordered
fallback with the row entry, returning identical bits on equivalent inputs.
`FastReduceViews.borrowed_pair_row_entry_equivalent` proves the common input
sequence; the existing seeded-graph and owner theorems apply to both entries.

Complex rows reuse `reduce::RowBatch`;
the two views must have equal logical shapes, but can have independent storage
and strides. Existing safe flattened native-pair views, split storage,
column-major rows, zero strides and overlapping read-only rows are supported.
No input packing or input-sized intermediate is introduced. Shape checks
precede evaluation/output writes, and an invalid shape leaves all output
storage unchanged.

The graph is independent of ISA width, features, alignment and representation.
A row's result does not depend on other rows. The kernels take O(n) work per
reduction and O(1) stack storage (32 partials per output), with no allocation.
The plain distance path for rows longer than 33 terms visits residues 0–15
and then 16–31. Each pass seeds from the first full block, accumulates in
block order and updates just the residues present in the tail. For a tail
of length `t`, the half starting at `L` has `min(16, max(0, t-L))` updates.
Each output's first four adjacent levels are wholly within that half, so the
pass can finish them before starting the other half. Only the root adds
the two results, low before high. This bounds live state to 16 partials per
output without changing any rounding edge. The NEON finish uses three
pairwise levels and one horizontal addition per half
(`FastReduceSimd.distance_half_roots_exact`); other targets use the same
adjacent tree expressed as scalar additions.

On x86-64, `LongDistance` keeps both the leading-vector check and the plain
accumulation inside the selected backend. Dispatching only the check would
leave the ordinary loop compiled for the baseline ISA even on a wider CPU.
The two passes still visit the same disjoint residues. The AVX2 and AVX-512F
wrappers can group four and eight independent updates respectively, without
contracting a product and its accumulation. `scripts/check_lane_codegen.sh`
checks for packed subtraction, multiplication and addition at both widths.
The cold scaled executor reuses the selected token. If it declines the row,
the same plain path evaluates both outputs before per-output selection.

### Exact units for underflowing products

On x86 with FMA, contiguous complex and distance/energy rows can evaluate
this graph in units multiplied by `s = 2^52`. This avoids arithmetic on
subnormal squares and sums. The ordinary graph remains the reference. Let
`m = 2^-1022` and `eta = 2^-1074`. For `abs(x) < 2^-511`, define

```text
f = RN(x*x + m)               // one specified FMA
q = RN(f*2^52 - 2^-970)       // one specified FMA
```

The exact square is in `[0,m)`. Translation by `m` moves its rounding grid to
the normal binade `[m,2m)` without changing the grid spacing `eta`. The offset
is `m/eta = 2^52`, an even integer, so ties-to-even is preserved:
`f = RN(x*x) + m`. The second FMA produces exactly `2^52 * RN(x*x)`.
For other components both bias terms are zero, giving the same scaled result
when finite. The constants are exact powers of two: the threshold is the
square root of the normal boundary; the scale is the minimum power of two
that makes `eta` normal; and `2^-970 = m*2^52` is the corresponding bias.

Scaling by `2^52` preserves the precision and represents every binary64
value on a normal-or-zero grid when finite. For binary64 `a,b`, separately
rounded addition satisfies `RN(s*a+s*b) = s*RN(a+b)` while the scaled
computation stays finite. This follows from exact subnormal addition and
power-of-two invariance of normal rounding. Induction applies it to every
seeded residue, complex pair addition and merge subtree. Multiplying a scaled
partial by `2^-52` recovers the original value exactly, including subnormals.
The Coq module `FastReduceScaled.v` proves bias translation, the square and
complex-term identities, scaled addition and evaluation/unscaling of an
arbitrary tree. These real-rounding theorems use the standard finite IEEE
operation model; they do not claim that a scaled overflow is a valid result.

The initial x86 hint checks the leading vector for a nonzero magnitude at or
below `2^-511`. This hint selects long rows and AVX2 rows of 32 or 33 terms;
other short rows retain ordinary evaluation. Complex rows may switch
back to ordinary units after a block, using the last squared vector's mask as
a continuation hint. That choice cannot change bits because every partial is
unscaled exactly. Distance/energy keeps both projections scaled through their
merges. All squared terms and partial sums are nonnegative: overflow or a NaN
cannot become a finite root through the remaining additions or final scale.
A nonfinite scaled root therefore rejects that evaluation and recomputes the
ordinary graph. The existing per-output ordered fallback and original-input
NaN selection then apply unchanged. Exact cancellation of the positive bias
in round-to-nearest produces positive zero, as does the original square graph.
The path uses bounded stack storage; rejecting a scaled result adds one
ordinary graph traversal and does not weaken the published error bound.

At width four, scaled native-pair packets retain the pairwise-add placement
`[0,2,1,3]` until the merge, then exchange the middle lanes once. Tail masks
use the same placement. `scaled_pair_restored_tree` and
`scaled_pair_tail_present` in `FastReduceSimd.v` prove the restored graph and
present-lane mapping. The underflow witnesses exercise every available backend
token, including tails, transitions between units and rejected scaled overflow.

### Checked component access

Complex rows preserve a minimal borrowed storage span after the existing
checked-view validation. Component strides 1 and 2 use complete logical
32-term blocks; independent stride pairings are supported. Each block borrows
only through its last indexed component, including the terminal block. An
empty tail forms no one-past physical offset; a nonempty tail starts at its
first logical component. Remaining terms enter their residues before merging. Other
strides use bounded iteration; a zero stride repeats its single component.
`formal/fast/FastReduceAccess.v` proves the span/index and chunk/tail mapping
to the same entry/tree, not a different numerical grouping.

## Opt-in fused complex energy

`fast::reduce::complex_energy_fused(pairs)` accepts the same borrowed pairs.
It calls `complex_energy` unless `n = 32q` with `2 <= q <= 32`. On these
complete blocks it also calls `complex_energy` when any of the first eight
components has magnitude in `(0, 2^-511]`. The upper endpoint squares to
the least normal. This enables the original scaled path for leading tiny
values. Eight words cover the widest existing hint. Every backend uses
the same fixed prefix, even when its lanes are narrower. Later tiny values
can still incur hardware assists. All other complete blocks use the fused
graph below. Both choices retain the same piecewise bound. The separate entry lets a caller choose different low bits within
the same C error budget. The native-pair and row bit identity above
continues to apply to `complex_energy`.

Flatten pairs in real-before-imaginary order. For each of the 64 component
positions, start at positive zero and advance in block order by
`s = RN(x*x + s)`, with one rounding of the exact square plus the old
residue. Merge adjacent sums through six levels. The first joins the two
components of each residue. There are `2n` fused updates and 63 additions.
A two-, four- or eight-wide backend completes subtrees of eight vectors
each before adding adjacent roots. The two-block minimum gives at least
one update of an existing residue. At the upper endpoint the input occupies
16 KiB. No tail or padding participates in this graph.

All updates are nonnegative for non-NaN inputs. Overflow persists to the
root, and a NaN input always makes the root NaN. A finite root therefore
certifies finite inputs and intermediates. A nonfinite root selects the
same ordered owner as the original entry, including the original NaN
payload scan. The order of rounding can change which path selects the
result. A finite ordered result carries only the ordered guarantee.

For finite roots, `FastReduceFused.fused_components_bound` proves the
real rounding graph targets the sum of all `64q` exact squares. The graph
has depth `q+6` and `64q` product contributions. Its absolute error is at most
`gamma_(q+6)*C + 64q*lambda*(1+gamma_(q+5))`, precisely the C budget below
since `64q*lambda = n*eta`. The proof models the arithmetic graph.
Implementation checks cover lane ordering and special-value selection.

Without hardware FMA, an exact binary64 square needs at most 106 significant
bits and fits in Q128. For nonzero finite operands, put the larger leading
exponent on a 127-bit grid with room for the sum's carry. Its integer is
even, since at least 21 low bits are zero. Shift the other operand onto
that grid and set the low bit if any discarded bit was nonzero. This
rounding to odd preserves all comparisons against even grid points,
including equality (`FastReduceFused.align_odd_boundaries`). There is no
cancellation. Binary64 midpoints lie on even grid points throughout the
sum's binade or the next, including the coarser subnormal grid and
overflow threshold. Thus exact normalization and Q128 nearest-even
conversion give the fused result. A zero operand needs only the ordinary
square or addition. Nonfinite values feed the owner selection above.

## Certificate and selection

For nonempty length `n`, define

```text
K(n) = 1 + ceil(log2 n)    for n < 32
       ceil(n/32) + 5     otherwise.
```

Zero initial additions and merges with empty partials are exact. Pruning them
in the proof accounts for the short-input depth.

The common length premise is `(K(n)+2)u < 1`, for `u=2^-53`. It holds exactly
through `n=2^58-256`. Under that premise, each **finite computed tree root**
certifies all relevant intermediates and original operands finite. Product
underflow is included in the bound; there is no magnitude-screening window.

Dense distance inputs and native pairs screen eight stored values at a time
during NaN payload selection. Each Boolean predicate skips a block only when
every value is non-NaN. The ordered walk within the first matching block
retains the original payload, including its sign and signaling bits.
For distance, matching component blocks are paired by logical index.
`FastReduceScan.dense_block_scan_exact` and
`dense_paired_block_scan_exact` prove correspondence including the remaining
partial block.

Each output selects its own certified tree result. An output failing its
certificate returns the corresponding existing ordered owner's bits. D and E
share at most one ordered recomputation, but a failed D does not replace a
certified E with ordered E, and conversely. E's selected bits depend only on y
and valid shape/length, not on x or D's certificate. Every complex row selects
independently. Outside the length premise, the ordered owner supplies the result.

A NaN tree output needs no ordered recomputation. Every term is a square, a sum
of two squares, or the positive-zero padding; when not NaN it has a clear sign
bit, and adding two such values never creates a NaN. A NaN root therefore has a
NaN term, the ordered owner's total is NaN as well, and that owner returns its
first original NaN: `x` before `y` at each index for D, `y` alone for E, real
before imaginary for C, or the canonical quiet NaN for D's `inf - inf`. The
implementation selects it with that one scan (for native pairs, over the
interleaved storage). Only an infinite tree output is recomputed by the ordered
owner. `formal/fast/FastReduceScan.v` proves the scan selection equal to the
owner-selection entries above (`pair_scan_entry_eq`, `complex_scan_entry_eq`,
`interleaved_scan`), so every entry theorem applies unchanged.

Checked-view row scans borrow each component's minimal original row span once.
When both component strides are one, the paired block predicate selects the
first block containing a NaN and scans that block in real-before-imaginary
order. `dense_paired_block_scan_exact` proves this equal to the original ordered
scan. Other strides retain logical-column order within the borrowed spans;
padding and neighboring rows never supply a payload.

A NaN at the first reference element of `distance_energy` determines both
outputs before tree evaluation: distance selects the first `x` value if it is
NaN, otherwise the first `y` value; reference energy selects that `y` value.
Shape validation precedes this selection, and original sign, signaling bit and
payload are preserved. `FastReduceScan.first_reference_nan_pair` proves this
shortcut equal to the public selection model for every length and tail.
The public checked entry wraps a private `EnergyPair` result; internal calls
carry no shape-error tag after the equal-length check.


The fast-scoped `EnergyPair` is intentionally distinct from the ordered
`reduce::EnergyPair`: certified reference energy does **not** promise
`reduce::sum_squares(y)`'s bits.

## Bounds, by selected domain

Let `lambda=2^-1075`, `eta=2^-1074`, and `gamma_k=ku/(1-ku)`. Lambda is an
exact-real analysis constant, not a representable binary64 literal. All targets
below use original exact input encodings, before subtraction/product rounding.

| Output | Exact target | Certified fast absolute error |
| --- | --- | --- |
| D | `Σ(x[i]-y[i])²` | `gamma_(K+2)*D + n*lambda*(1+gamma_(K-1))` |
| E | `Σy[i]²` | `gamma_K*E + n*lambda*(1+gamma_(K-1))` |
| C | `Σ(re[i]²+im[i]²)` | `gamma_(K+1)*C + n*eta*(1+gamma_K)` |

For an **ordered fallback**, the corresponding established ordered bound
applies instead, under its own finite-output and length hypotheses:

| Output | Length hypothesis | Ordered absolute error |
| --- | --- | --- |
| D | `(n+2)u < 1` | `gamma_(n+2)*D + n*lambda*(1+gamma_(n-1))` |
| E | `n*u < 1` | `gamma_n*E + n*lambda*(1+gamma_(n-1))` |
| C | `(n+1)u < 1` | `gamma_(n+1)*C + n*eta*(1+gamma_n)` |

These quantitative bounds require the relevant finite originals/result.
Outside those hypotheses, established ordered arithmetic and special-value
semantics remain, but no general quantitative arithmetic budget is established
here. Empty results are exact positive zero. Product underflow can dominate,
so a uniform relative-error or faithful-rounding claim is not made.

**A finite returned value does not imply certification.** A finite-input tree
can overflow while ordered accumulation stays finite. That finite fallback
can lie outside the fast budget. Conversely, a certified finite tree need not
match the ordered overflow behavior. The tighter comparative guarantee is not
a universal guarantee about every finite result of this API.

For example, at n=4096 take `y[0]=next_down(2^512)`, other y values `2^484`,
`x[0]=2^512`, and other x values `next_up(2^484)`. The E tree overflows, while
ordered E remains finite. D is independently certified and retains its tree
bits. Returning the whole ordered pair would incorrectly discard that D.

## Special values and fallback work

Empty/all-zero squared energies are positive zero. Relevant NaN/infinite inputs
cannot satisfy a finite-root certificate. The existing owner restores the first
original NaN by logical index, x before y for D and real before imaginary for C,
preserving sign and signaling payload. E considers only y. Arithmetic-created
NaNs with no relevant original NaN use the existing canonical NaN.

Fallback can add a full ordered pass and the owner's payload scans. There is
no implicit fallback-cost ceiling or claim that this work is free.

## Derivation and reference boundary

The analysis uses the repository's ordinary round-to-nearest error model and
nonnegative summation graphs, based on the notation in Ogita, Rump and Oishi,
“Accurate sum and dot product”, SIAM J. Sci. Comput. 26(6), 1955–1988, 2005,
§2. It does not use a compensated or scaled-norm theorem.

Each product contributes a relative rounding factor and at most lambda of
absolute underflow error. The longest product-to-root path bounds relative
amplification. There are n product leaves for E/D and 2n for C. Rounded
subtraction contributes two relative factors when squared; those precede
product formation and do not shift the product-underflow amplification.

The selected reference arithmetic is the pinned, single-threaded OpenBLAS
`66d8c04a4bf3ca06164204c765e59f0339307634` VORTEXM4/Haswell/SkylakeX direct
self-dot and subtract-then-self-dot compositions. Pair and split representations
use their corresponding direct reductions. Native ABI/addressability,
rounding-environment and finite-intermediate hypotheses stay explicit.
The certified fast budgets are no weaker on the common admitted domains;
this is not a pointwise superiority claim or a claim about ordered fallbacks.

OpenBLAS BSD-3-Clause source was consulted to model those reference arithmetic
graphs. No OpenBLAS runtime implementation is copied into these kernels.
The library implementation uses first-party arithmetic and checked views.
Complex rows select their checked representation and dispatch once per call
through the mandatory architecture crate, independently of the ordered APIs'
`simd` selector. The private whole-batch pair capability requires equal shapes,
component column strides two, equal row strides, matching imaginary origin,
and the real owner's checked extent `(rows-1)*row_stride + 2*n`. Thus every
row's full pair span is borrowed from that original owner, including overlapping,
broadcast and padded rows. The matched executor carries that single span, not
two arbitrary views. Its ordered fallback reads the same original pair row.
On AArch64 the pair loop is inlined into the layout dispatcher, keeping the
checked span and row step local while the individual row kernels remain
separate. The per-row access checks and the finite-root test still apply.
Exactly one logical row instead uses the existing row-local pair capability
at row zero and passes just that full original pair span to the selected
short/long executor. Row strides need not agree in this case: both row offsets
are zero. No whole-batch plan or row-loop handoff is constructed for one result.
This execution boundary applies to every admitted length, not a column cutoff;
the same scalar graph, finite certificate and original-pair fallback apply.
Minimal component spans and independent strides remain valid and use their
borrowed routes, including the existing row-local pair capability where valid.
Unit-stride components retain separate lane squares and addition.
After validating the shapes and admitting the length, the public entry
borrows each logical prefix once for a single row with unit column stride
in both views. This case is disjoint from native pairs, which require
stride two. On AArch64 the entry is inlined so that a caller can pass these
slices directly to the selected kernel without a batch dispatch call.
Those same checked slices feed its grouped arithmetic and, for a NaN
root, its in-order real-before-imaginary scan. The scan excludes padding past
the logical end. For a single contiguous AVX2 row, a four-bit mask marks
columns where either component fails its ordered self-comparison. The lowest
set bit selects the first such column. Reading its original real component
when that component is NaN and its original imaginary component otherwise
preserves signaling bits and payloads. An empty mask advances to the next
block. The scalar scan handles the final zero to three columns.
`FastReduceScan.split_lane_scan_exact` proves this first-marked-column rule
for a block followed by an arbitrary suffix. Infinite roots still go through
the ordered owner.
`FastReduceViews.borrowed_split_scan_entry_equivalent` establishes equivalence
to the original logical row and output selection.

For canonical column-major components (row stride one, column stride equal
to row count), each original matrix extent is checked independently. Packets
place independent rows in SIMD lanes; borrowed column spans supply the terms.
The final packet may hold fewer rows than lanes: its loads are masked to the
rows that exist, its absent lanes load positive zero, and only present lanes
are results. The nonempty remainder of a packet of width $w$ has between
one and $w-1$ rows. At width two the final load therefore reads exactly one
element, even for the last column of a minimally sized input. The dispatcher
selects the short or long loop once per batch so that short packets need no
long-row offset calculations.

Through 33 columns, column 33 adds to residue zero before the
balanced merge, and four eight-column subtrees and their combination use
pointwise additions within each row. Missing columns remain positive-zero
leaves with all tree edges. A longer row accumulates residue `r` from columns
`r, r+32, ...` in order; each quarter of the residues is one pass over its own
columns. Starting at offset `lo` in {0, 8, 16, 24}, each visit consumes
eight columns and skips 24 before the next visit, advancing the original
column iterators by exactly 32. A tail of `t` columns updates just the first
`min(8, max(0, t - lo))` partials, leaving all others untouched. This is
`column_quarter_visit` in `FastReduceSimd.v`. The quarter roots are the eight-leaf subtrees, and their
pointwise combination is the last two merge levels. Each row independently
applies its finite-root certificate and ordered fallback. No packing,
transpose or input-sized scratch is used.
`FastReduceSimd.v` proves the full and final packet access, the row partition,
and the exact projection of the one-block, single-tail and long-row schedules.

Within a single 32-term block, four eight-term subtrees are scheduled early
without changing any rounded edge. Missing leaves are positive zero and every
tree edge remains. Longer rows seed `32/L` vectors at lane width `L`, update
residues in order, preserve absent tail lanes by selection, and only then
merge neighboring vectors with `pairwise_add` and `horizontal_adjacent`.
These operations specify the balanced adjacent tree, not an arbitrary sum.

For two-lane native pairs with at least one complete eight-column group
and fewer than 32 columns, each register holds one pair of component
squares. A first pairwise add forms the terms; the next two levels form
two four-column roots per group. Two more pairwise levels and a horizontal
addition finish the tree (`FastReduceSimd.native_pair_subtrees_exact`).
Only the last incomplete group needs individual presence checks. Absent
pairs supply two positive zeros, and absent groups supply zero roots
(`short_distance_padding` proves the zero products and additions). This
uses the checked `2*n` span only; no neighboring row supplies padding.
Rows shorter than eight use the general short schedule.

Contiguous eight-column split and native-pair rows use one fully occupied
eight-term subtree and the positive-zero roots of the other three. At 33
columns, contiguous split and native-pair paths update only residue zero
with the last term. Width four uses the contiguous seeded schedule described
below; other widths retain the short subtree schedule. The short distance
schedule applies the same update to both outputs. The masked vector update preserves every other
residue. `FastReduceSimd.v` proves the seeded state and the corresponding
short schedules agree for each supported width. The generic strided path
indexes the previously checked per-row spans. `FastReduceAccess.span_lookup`
relates each such access to the original logical element.

Distance/energy subtrees for 32/33-term rows remain in lanes through the final vector merge,
with one horizontal reduction per output. Full 32/33-term width-four rows use
the half placement described below, independently for each output.
`distance_vector_matches_scalar` and `distance_halves_matches_scalar` prove
equality to the scalar subtree schedule, including operand order.

At width four, full 32/33-column complex rows use the same contiguous
loads and seeded residue placement as longer rows. A 33rd term updates only
residue zero before merging. This avoids constructing each vector from two
separated half-width loads. Short distance/energy rows retain the half-width
placement `[2k, 2k+1, 2k+16, 2k+17]`; `halves_tree_exact` and
`halves_one_tail_exact` prove its expression-tree identities for arbitrary
leaves, without associativity.

Width-four native-pair rows of at least 32 columns keep
`[4k, 4k+2, 4k+1, 4k+3]` in vector `k` in both ordinary and scaled units. Switching units preserves this
placement. The tail uses the corresponding `[1, 5, 7, 15]` masks. The first
adjacent merge pairs vectors sixteen leaves apart and places its two-leaf
roots in the half placement; the remaining levels use `halves_root4`.
`pair_halves_tree_exact` proves the complete tree identity, and
`scaled_pair_tail_present` proves the masks. Both apply to either unit; no
arithmetic edge or operand order changes. Split rows retain natural residue
placement while accumulating, then their first adjacent merge also joins
vectors sixteen leaves apart into the same half placement.
`natural_halves_tree_exact` proves that merge's exact expression tree. These
identities apply to arbitrary accumulated leaves, including the masked tail
update; the existing seeded-state proofs establish those leaves.

Independent component strides use lane packets within each row. Stride one
loads contiguously; stride two selects the even lanes of two contiguous loads
only when both loads fit the original span. Other strides, and minimal final
spans, use checked scalar loads assembled into a vector. Zero strides repeat
the same logical element. The stride classes are selected once per row.
`stride_two_deinterleave` and `strided_packet_access` establish the logical
indices and bounds; the existing seeded vector-feed and adjacent-tree theorems
establish the reduction order. Debug builds outline the stride variants to
bound their unoptimized stack frames; optimized builds inline them into the
backend feature envelope.

The short subtree's full/partial term selection is a named always-inlined
generic function, not a captured arithmetic callback: it must remain inside
the selected backend's target-feature envelope. The complete release-library
test binary is checked by `scripts/check_lane_codegen.sh`, including outlined
helpers rather than only the selected top-level vector wrappers.

The row entries (`lanes::short_entry`, `lanes::long_entry` and the
independent-component row adapter) pass only slices, scalars and the backend
token, and each enters `Simd::vectorize` itself. Where the backend is fixed at
compile time they stay outlined. With runtime detection (x86-64 with `std`)
an outlined entry is compiled for the baseline ISA, so each row would leave
the batch's AVX2 or AVX-512F envelope and re-enter it through a thunk. There
they inline into the caller, which already runs inside the selected backend.
Distance/reference energy uses four adjacent eight-leaf subtrees for lengths
through 32. The distance and reference-energy lanes form their separate rounded
terms from the same pair of input loads. Below 32 terms, each subtree reduces
to two scalar roots before the last two levels; the full 32/33-term schedules
retain vector roots as described above. For a partial row, only its incomplete chunk
uses two eight-element inputs padded with positive zeros. Wholly absent chunks
supply positive-zero roots, the exact result of all their zero-leaf additions.
Longer rows use the seeded residue accumulators. The Coq results
`short_distance_schedule_exact` and `short_distance_padding` in
`FastReduceSimd.v` establish the same tree for either projection at all lane
widths and the exact bits of the padded leaves and zero-only roots.
The scalar fallback for component strides uses direct checked logical-column
lookup, including zero strides. The first 32 present terms seed their residues, absent seeds stay
positive zero, and later columns update `column % 32` in order. No cycling
producer or zip truncation is part of that access rule. The indexed-prefix
correspondence is proved in `formal/fast/FastReduceIndexed.v`; original view
extent checks justify every lookup without a padding assumption.
Reference-source/codegen/model evidence does not establish native x86 execution,
and neither proof nor sampled accuracy establishes speed. Performance evidence
and qualification scope are recorded in the owning issue, not inferred here.
