# ToralFSN · local Lean project

This directory contains the Lean 4.36.0 formalization and Palomar-compatible Challenge/Solution pair for **Theorem 2.2** (plus eq. (2.2) and §2.1 coordinate normalization) of Haibo Lu's paper *"Invariant tori at a folded saddle-node of periodic orbits"* (frozen commit `987b4318114ffabc9d88e09bac8d8cf6528e9a8b`, branch `lean-main-theorems-20261222`). It is a local preparation snapshot, not a Palomar submission or remote release. See `../FORMALIZATION-REPORT.md` for the full paper/Challenge/Solution correspondence table, verification matrix, standalone code-only snapshot recommendation, and official Palomar precheck checklist; `../FORMALIZATION-PROGRESS.md` for milestone history; and `REUSE.md` for attribution. The root Apache-2.0 `LICENSE` covers only the new Lean formalization and its documentation; the frozen paper and ancillary files keep their existing terms.

## Challenge / Solution layout

- `Challenge.lean` (671 lines, 38,332 bytes; below Palomar's 1,000-line / 100-KiB hard cap, above the non-blocking 300-line / 32-KiB soft warning): standalone Mathlib-only statement file using 11 minimal `public import Mathlib.*` imports. Its entire definitions prefix matches `ToralFSN/PalomarStatement.lean` (582 lines, 32,052 bytes) byte-for-byte with zero placeholder holes, followed only by the three compared theorems (`ToralFSN.Palomar.fastCycle_div_integral`, `ToralFSN.Palomar.canonical_normalization`, `ToralFSN.Palomar.theorem_2_2`).
- `Solution.lean` imports `ToralFSN.PalomarBridge` and all proved modules (`ToralFSN.*`, `I41.*`, `PaperLib.*`) and proves all three compared theorems (plus `ToralFSN.Palomar.theorem_2_2_from_cycle_bridge` connecting `ToralFSN.CycleSimpleII`) with zero `sorry` placeholders and only `[propext, Classical.choice, Quot.sound]`. `Solution` never imports `Challenge`.
- `comparator.json` configures the exact three `ToralFSN.Palomar.*` theorem targets and the three permitted standard axioms.
- `Audit.lean` runs `#print axioms` on all 98 audited declarations (the 94 internal declarations including `ToralFSN.canonRaw_observedAllReturns`, plus the 4 `ToralFSN.Palomar.*` declarations).

## Reproducing checks

From this directory with Lean 4.36.0 and Python 3, in a fresh writable checkout run `lake exe cache get && python3 check.py` without updating `lake-manifest.json`. Offline with a clean matching read-only package cache `$READONLY_PACKAGES`:

```sh
mkdir -p .lake
ln -s "$READONLY_PACKAGES" .lake/packages
LEAN_NUM_THREADS=2 nice -n 12 python3 check.py --readonly
LEAN_NUM_THREADS=2 nice -n 12 bash compare.sh
LEAN_NUM_THREADS=2 nice -n 12 bash compare.sh --audit
```

Use an absolute path for `READONLY_PACKAGES`; do not run `ln -s` if `.lake/packages` already exists. `check.py --readonly` checks package pins, tracked changes, read-only permissions, line limits, `module` headers, forbidden tokens, verbatim `PalomarStatement.lean` prefix matching, builds `Challenge` and `Solution`, and verifies all 98 `#print axioms`. `compare.sh` exports NDJSON files for the three `comparator.json` targets, runs `leanchecker --silent --from-export`, `con-ron`, and `lake comparator --challenge-from-export ... --solution-from-export ...`. Plain `lake comparator` (without `--*-from-export`) inside `bwrap` masks `/home/...` and cannot follow a symlinked `.lake/packages` pointing into a home directory; in a standalone checkout with materialized `.lake/packages`, plain sandboxed `lake comparator` operates directly without disabling the sandbox.
