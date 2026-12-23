# ToralFSN — Lean 4 formalization

This directory contains the Lean 4.36.0 formalization and standalone Mathlib-only Challenge/Solution pair for **Theorem 2.2**, equation (2.2), and §2.1 coordinate normalization of Haibo Lu’s paper *Invariant tori at a folded saddle-node of periodic orbits* ([frozen paper](https://github.com/h-lu/invariant-tori-folded-saddle-node/blob/987b4318114ffabc9d88e09bac8d8cf6528e9a8b/toral-fsn-g3.pdf)). See `REUSE.md` for attribution. Apache-2.0 applies only to the Lean source and its documentation; the paper retains its original terms.

## Challenge / Solution layout

- `Challenge.lean` (620 lines, 34,842 bytes; below Palomar's 1,000-line / 100-KiB hard cap, above the non-blocking 300-line / 32-KiB soft warning): standalone Mathlib-only statement file using 11 minimal `public import Mathlib.*` imports. Its entire definitions prefix matches `ToralFSN/PalomarStatement.lean` byte-for-byte with zero placeholder holes, followed only by the three compared theorems (`ToralFSN.Palomar.fastCycle_div_integral`, `ToralFSN.Palomar.canonical_normalization`, `ToralFSN.Palomar.theorem_2_2`).
- `Solution.lean` imports `ToralFSN.PalomarBridge` and all proved modules (`ToralFSN.*`, `I41.*`, `PaperLib.*`) and proves all three compared theorems (plus `ToralFSN.Palomar.theorem_2_2_from_cycle_bridge` connecting `ToralFSN.CycleSimpleII`) with zero `sorry` placeholders and only `[propext, Classical.choice, Quot.sound]`. `Solution` never imports `Challenge`.
- `comparator.json` configures the exact three `ToralFSN.Palomar.*` theorem targets and the three permitted standard axioms.
- `Audit.lean` runs `#print axioms` on all 97 audited declarations (the 93 internal declarations plus the 4 `ToralFSN.Palomar.*` declarations).

## Reproducing checks

From this directory with Lean 4.36.0 and Python 3, in a fresh writable checkout run `lake exe cache get && python3 check.py` without updating `lake-manifest.json`. Offline with a clean matching read-only package cache `$READONLY_PACKAGES`:

```sh
mkdir -p .lake
ln -s "$READONLY_PACKAGES" .lake/packages
LEAN_NUM_THREADS=2 nice -n 12 python3 check.py --readonly
LEAN_NUM_THREADS=2 nice -n 12 bash compare.sh
LEAN_NUM_THREADS=2 nice -n 12 bash compare.sh --audit
```

Use an absolute path for `READONLY_PACKAGES`; do not run `ln -s` if `.lake/packages` already exists. `check.py --readonly` checks package pins, tracked changes, read-only permissions, line limits, `module` headers, forbidden tokens, verbatim `PalomarStatement.lean` prefix matching, builds `Challenge` and `Solution`, and verifies all 97 `#print axioms`. `compare.sh` exports NDJSON files for the three `comparator.json` targets, runs `leanchecker --silent --from-export`, `con-ron`, and `lake comparator --challenge-from-export ... --solution-from-export ...`. A standalone official comparison needs materialized `.lake/packages` reachable within the sandbox; symlinks pointing outside the workspace may fail. The local export-based comparison and independent kernel checks passed; official Palomar verification remains separate.
