#!/usr/bin/env python3
"""Named tridiagonal admission, pivot-minimum and single-pass rejection controls; retain receipts.

The pivot minimum is one private scan shared by the unpivoted and dominant
factors; each public delegation has its own mutation.

Usage: check_tridiagonal_unpivoted_mutations.py OUTPUT_DIRECTORY
The isolated source snapshot is deleted on success or failure; build output uses
CARGO_TARGET_DIR when supplied. A compiler error or zero tests is never a kill.
"""
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
output = Path(sys.argv[1]).resolve()
output.mkdir(parents=True, exist_ok=True)
with tempfile.TemporaryDirectory(prefix='source-', dir=output) as directory:
    work = Path(directory)
    names = subprocess.check_output(['git', 'ls-files', '--cached', '--others', '--exclude-standard', '-z'], cwd=root).decode().split('\0')
    for name in names:
        if name and (root / name).is_file():
            dest = work / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(root / name, dest)
    path = work / 'crates/morphiq-numerics/src/linalg/tridiagonal.rs'
    original = path.read_text()
    start = original.index("impl<'a> UnpivotedTridiagonal<'a>")
    end = original.index('/// Factors tied to one immutable matrix', start)
    sections = {
        'unpivoted': (start, end),
        'dominant': (original.index("impl ThomasFactors<'_, '_>"),
                     original.index('/// Factors for the sign domain')),
        'shared': (original.index("impl Factors<'_, '_>"),
                   original.index('    pub fn solve_into', original.index("impl Factors<'_, '_>"))),
        'admission': (original.index("impl<'a> DominantTridiagonal<'a>"),
                      original.index('    /// Matrix order.', original.index("impl<'a> DominantTridiagonal<'a>"))),
        'step': (original.index('fn step_down('), original.index('fn row_bound(')),
        'combined': (original.index('    fn factor_solve('),
                     original.index("    fn factor_into<'w>(", original.index('    fn factor_solve('))),
    }
    scan_mutations = {
        'finite-reduction-disjunction': 'finite | x.is_finite()',
        'finite-reduction-last-element': 'x.is_finite()',
    }
    mutations = [
        *[(name, 'finite & x.is_finite()', replacement) for name, replacement in scan_mutations.items()],
        ('finite-check', '!all_finite(lower) || !all_finite(diagonal) || !all_finite(upper)', 'false'),
        ('lower-shape', 'lower.len() != n.saturating_sub(1)', 'false'),
        ('upper-shape', 'upper.len() != n.saturating_sub(1)', 'false'),
    ]
    scoped_mutations = [
        ('shared', 'minimum-is-maximum', '.reduce(|a, b| if a < b { a } else { b })', '.reduce(|a, b| if a > b { a } else { b })'),
        ('shared', 'signed-minimum', '.map(|p| p.abs())', '.map(|p| *p)'),
        ('shared', 'minimum-missing', 'self.pivots\n            .iter()\n            .map(|p| p.abs())\n            .reduce(|a, b| if a < b { a } else { b })', 'None'),
        ('unpivoted', 'unpivoted-minimum-missing', 'self.factors.min_abs_pivot()', 'None'),
        ('dominant', 'dominant-minimum-missing', 'self.factors.min_abs_pivot()', 'None'),
        ('admission', 'admission-accepts-refused-rows', 'if !dominant {', 'if false {'),
        ('admission', 'admission-reports-last-refused-row', 'first.is_none() && (row <= 0.0 || row.is_nan())', '(row <= 0.0 || row.is_nan())'),
        ('step', 'predecessor-wrong-direction', 'bits - 1', 'bits + 1'),
        ('combined', 'combined-skips-dominance', 'if !dominant || check != 0.0 {', 'if check != 0.0 {'),
        ('combined', 'combined-ignores-nonfinite-steps', 'if !dominant || check != 0.0 {', 'if !dominant {'),
        ('combined', 'combined-unchecked-pivots', 'check += pivot * 0.0;', ''),
        ('combined', 'combined-unchecked-first-diagonal', '!first.is_finite() || first == 0.0', 'first == 0.0'),
        ('combined', 'combined-skips-back-substitution', 'factors.backward(out.iter_mut()).ok()?;', 'let _ = &factors;'),
        ('combined', 'combined-margin-maximum', 'margin = margin.min(bound.to_bits());', 'margin = margin.max(bound.to_bits());'),
    ]
    scopes = {name: scope for scope, name, _, _ in scoped_mutations}
    mutations += [(name, old, new) for _, name, old, new in scoped_mutations]
    results = []
    for name, old, new in [('baseline', '', '')] + mutations:
        if name == 'baseline':
            path.write_text(original)
        elif name in scan_mutations:
            assert original.count(old) == 1, (name, original.count(old))
            path.write_text(original.replace(old, new))
        else:
            low, high = sections[scopes.get(name, 'unpivoted')]
            part = original[low:high]
            assert part.count(old) == 1, (name, part.count(old))
            path.write_text(original[:low] + part.replace(old, new) + original[high:])
        log = output / (name + '.log')
        with log.open('w') as stream:
            run = subprocess.run(['cargo', 'test', '--locked', '-p', 'morphiq-numerics', '--all-features', '--lib', 'linalg::tridiagonal::tests::'], cwd=work, env=os.environ, stdout=stream, stderr=subprocess.STDOUT, timeout=180)
        content = log.read_text()
        executed = re.search(r'test result: ok\. (\d+) passed;', content)
        passed = bool(executed and int(executed[1]) > 0 and run.returncode == 0
                      and 'finite_preflight_covers_vector_tails_and_preserves_outputs ... ok' in content)
        killed = 'test result: FAILED.' in content and 'linalg::tridiagonal::tests::' in content and run.returncode == 101
        expected = passed if name == 'baseline' else killed
        results.append(dict(name=name, exit_status=run.returncode, expected=expected))
        (output / 'receipt.json').write_text(json.dumps(results, indent=2) + '\n')
        print(name, 'PASS' if expected else 'FAIL', flush=True)
        assert expected, name
