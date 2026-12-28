"""Common fresh-process ABBA protocol for the tridiagonal comparisons."""

import sys


def measure_pair(writer, kind, n, rhs, labels, sample):
    """sample(side_index, calls) returns the measured duration in ns."""
    label = ":".join(labels)
    # Calibrate 16 calls to approximately 10 ms per side, as in --batches.
    counts = [max(1, 160_000_000 // max(1, sample(i, 16))) for i in (0, 1)]
    order = (0, 1, 1, 0)
    for i in order:
        sample(i, counts[i])
    for r in range(21):
        for position, i in enumerate(order):
            elapsed = sample(i, counts[i])
            writer.writerow((kind, n, rhs, label, labels[i], r, position, counts[i], elapsed))
    sys.stdout.flush()
