# What the guarantees rest on

The [capability inventory](capabilities.md) and the assurance tables in
the contract documents use these labels:

| Label | Meaning |
| --- | --- |
| **proved** | A Coq theorem over a model of the code, in the kernel axiom audit. The assumptions below and those in the row apply. |
| **computed** | An exhaustive computation over every affected input. |
| **cited** | Published mathematics or a published computation, taken as an explicit hypothesis of the theorem and not rechecked here. |
| **tested** | Tests and comparisons only. Not a proof, and not described as one. |

## Assumed by every proof

- **The model represents the implementation.** Source bindings tie proof
  artifacts to the code and derivations (`formal/*/binding.sha256`). For
  executable transcriptions, the formal job compares extracted results with
  Rust bit for bit on a finite corpus. Other theorems cover a mathematical
  model, such as the [fused complex energy graph](fast-reductions.md#opt-in-fused-complex-energy);
  tests check how the implementation selects and evaluates that graph.
  Neither approach verifies the translation or compilation of Rust.
- **The machine does IEEE 754.** The compiler and processor perform binary64
  operations as written, round to nearest even, with gradual underflow; no
  contraction is introduced.
- **The vector instructions are the lane operations.** Each intrinsic the lane
  kernels use does per lane what [arch.md](arch.md) states, by the vendors'
  instruction semantics.
- **Coq's real numbers**, and the axioms listed in `formal/axioms*.expected`.

## Slices

Each elementwise lane kernel is proved to return the scalar results for
one chunk. `formal/binary64/LaneDriver.v` extends that to a slice under every
segmentation into chunks, padded tails and scalar elements. **Tested, not
proved:** that each Rust slice driver is such a segmentation — that it writes
each output from its own input, for every length — which the formal job checks
by comparing the public slice functions with the extracted driver, and the tests
run for every short length at several offsets. A slice function adds no
numerical claim of its own.

## Behaviour that is tested

Unless a document's table says otherwise, these are tested and not proved:
panics on mismatched lengths; which error and which index an invalid input
reports; that output buffers are unchanged on failure; freedom from allocation;
which backend or chunk width handles which element; and every timing.
