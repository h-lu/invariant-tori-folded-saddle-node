# ToralFSN · local Lean project

This directory contains the Lean 4.36.0 formalization of **Theorem 2.2** of Haibo Lu's paper *"Invariant tori at a folded saddle-node of periodic orbits"* (frozen commit `987b4318114ffabc9d88e09bac8d8cf6528e9a8b`, paper snapshot). The source snapshot is provided for reproduction; it is not a Palomar registration. See the main theorem file for the formal statement and `REUSE.md` for attribution. The Apache-2.0 license in this directory covers the Lean formalization; the previously published paper and ancillary files keep their existing terms.

From this directory with Lean 4.36.0 and Python 3, fetch the dependencies pinned by `lake-manifest.json` in a fresh writable checkout using `lake exe cache get`, then run `python3 check.py`. Do not update the pins. Offline, use an existing clean, matching cache with the nine package checkouts and their compiled Mathlib objects, **without pointing at another project's proof objects**:

```sh
mkdir -p .lake
ln -s "$READONLY_PACKAGES" .lake/packages
LEAN_NUM_THREADS=2 nice -n 12 python3 check.py --readonly
```

Use an absolute path for `READONLY_PACKAGES`; do not run the link command if `.lake/packages` already exists. The `--readonly` mode checks package revisions, tracked changes and directory writability before compiling. For an independent project rebuild, copy the source without `.lake` or `.work` into a fresh directory and repeat. This is not a from-source build of Mathlib.

`bash compare.sh` produces separate NDJSON exports of the configured declarations in `comparator.json` plus Lean 4.36's built-in targets (`Lake/CLI/Check.lean`), runs `leanchecker --silent --from-export` and `con-ron` on the solution export, then runs `lake comparator` on both exports. On systems where nested bubblewrap namespaces are unavailable, `lake comparator` can fail even after both stand-alone checks succeed; do not disable the sandbox. No local invocation amounts to Palomar's protected build or review.

`Challenge.lean` is a standalone Mathlib-only snapshot covering the 5 local return-map comparison targets in `comparator.json` (`foldDet`, `SectionJet.branch`, `Layer.jet`, `Layer.ordinary`, `SectionJet.realIsolation`). To avoid any placeholder even in the challenge, it includes proofs. `Solution` never imports `Challenge`.

`bash compare.sh --audit` independently exports and replays all 93 declarations named in `Audit.lean` via `leanchecker` and `con-ron`. This mode does not invoke `lake comparator` and cannot by itself certify mathematical equivalence to the paper prose. The main unified entry points in namespace `ToralFSN` are `theorem_2_2` and `theorem_2_2_from_cycle` (built from `CycleSimpleII.exists_simpleII`, `SimpleII.divIntegral`, `SimpleII.continuation`, `SimpleII.realCase`, `SimpleII.oscillatory`, `SimpleII.lyapunov`, `SimpleII.wedgeCircles`, `SimpleII.wedgeTori`, and `SimpleII.localCount`).
