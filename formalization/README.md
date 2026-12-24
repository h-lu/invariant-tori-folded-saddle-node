# ToralFSN · Lean 4 formalization of Theorem 2.2

This repository contains the standalone Lean 4.36.0 formalization and Palomar-compatible Challenge/Solution pair for **Theorem 2.2** together with the **fast divergence identity of eq. (2.2)** and the **§2.1 coordinate normalization** of Haibo Lu, *"Invariant tori at a folded saddle-node of periodic orbits"* (pinned paper commit `987b4318114ffabc9d88e09bac8d8cf6528e9a8b`, `paper/cycles.tex`, lines 10–66, 78–85, 115–117, and 132–190; [frozen PDF](https://github.com/h-lu/invariant-tori-folded-saddle-node/blob/987b4318114ffabc9d88e09bac8d8cf6528e9a8b/toral-fsn-g3.pdf)).

The root Apache-2.0 [`LICENSE`](LICENSE) covers this Lean formalization repository; the external paper retains its own terms. Source attribution and dependency pins are recorded in [`REUSE.md`](REUSE.md) and [`lake-manifest.json`](lake-manifest.json); structured submission metadata is in [`formalization.yaml`](formalization.yaml).

[Palomar Registry · PALOMAR-2026-12-24-000030 (v1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000030&version=1) records the successful verification of all three comparison targets, including Theorem 2.2.

## Compared scope (three independent Comparator targets)

Only the three declarations listed in [`comparator.json`](comparator.json) are configured as Comparator targets. They are quantified independently (the shared local return and fixed-point branch live inside the third target, `ToralFSN.Palomar.theorem_2_2`):

1. **`ToralFSN.Palomar.fastCycle_div_integral`** — **First equation of (2.2)** (`paper/cycles.tex`, lines 26–35): along a fast periodic orbit of period `T > 0` with transverse scalar section and displacement `D`, proves `1 + D_r(r₀) = exp(∫₀ᵀ div_X f)` and `log(1 + D_r(r₀)) = ∫₀ᵀ div_X f`. The second equation of (2.2) (`B = ∫₀ᵀ g dt` on cycles) is not a conclusion of this first target; it is encoded as an observational condition on the cycle locus `D = 0` inside `FastData.observed` (imposing no smoothness or off-locus values on `raw.integral`, matching `paper/cycles.tex`, lines 26–35, 51–66, and 115–117).
2. **`ToralFSN.Palomar.canonical_normalization`** — **Section 2.1 coordinate existence and three-stage conditional normalization** (`paper/cycles.tex`, lines 10–66, with conditional packaging into Definition 2.1 at lines 78–85):
   - *Stage 1 (unconditional for every reference `Cycle`)*: constructs a canonical orthogonal section chart with smooth `B` (`SmoothNear raw₀.integral 0`) satisfying `ObservedAllReturns` (agreement with `∫₀ᵀ g dt` at every nearby fast-layer return, not only on `D = 0`).
   - *Stage 2 (given `CanonicalFold`: balanced nondegenerate fold (2.1) with smooth `raw.integral`)*: constructs the base normalization to (2.1)–(2.3) with `log(1 + D_r) = x` and `m_{xx}(0) = -1`, preserving `ObservedAllReturns` if held by the input.
   - *Stage 3a (if additionally `U_x(0) ≠ 0`)*: applies the explicit shear `z' = z - (V_x(0)/U_x(0)) y` relating the base chart `(chart_b, raw_b, m_b)` to the sheared chart `(chart_n, raw_n, m_n)`, preserving (2.1)–(2.3) and `ObservedAllReturns`, and yielding the first- and second-order drift data of eq. (2.4).
   - *Stage 3b (only if the resulting coefficients additionally satisfy `cf.simple`, i.e., eq. (2.6): `a e β ≠ 0` and `ρ ≠ 0`)*: packages the result into `SimpleII` (Definition 2.1).
3. **`ToralFSN.Palomar.theorem_2_2`** — **Theorem 2.2** (`paper/cycles.tex`, lines 132–190): given `SimpleII` (Definition 2.1), proves the existence of **one shared smooth local first return `ret` and one shared smooth fixed-point branch `branch`** satisfying:
   - the fast divergence identity of eq. (2.2) on the cycle sheet, ordinary-branch asymptotics (2.7), and smoothness of `S = log det DP` (2.10);
   - for `a < 0` and all sufficiently small `ε > 0` with `(μ, ε)` sufficiently near `(0, 0)`, three real multipliers and uniqueness of the periodic orbit through `u_*` among nonempty compact invariant sets in a fixed flow tube;
   - for `a > 0` and all sufficiently small `ε > 0` with `(μ, ε)` sufficiently near `(0, 0)`, unique conjugate-pair crossing (2.11), orbit and period bounds, spectral asymptotics (2.12), and first Lyapunov coefficient asymptotic (2.13) without assuming `L ≠ 0`;
   - for `a > 0` and `L ≠ 0`, embedded `C²` invariant two-tori throughout wedge (2.14) with shrinking section bounds; for each such `ε` and arbitrarily close to `μ_*(ε)` inside the wedge, parameter values with a periodic orbit on the torus and other parameter values where every orbit on the torus is dense; and the exact local count of embedded invariant `C¹` two-tori in the scaled box (2.15) throughout the narrow parameter band `0 < ε < ε₀`, `|μ - μ_*(ε)| < c₀ ε` (exactly one when `ρ L (μ - μ_*(ε)) < 0` and none when `ρ L (μ - μ_*(ε)) ≥ 0`, including `μ = μ_*(ε)`).

   *Normal hyperbolicity and internal geometric witnesses*: `TorusNormalHyperbolicity` encodes one-return 4D variational transport along the torus section trace in an adapted continuous `2π`-periodic invariant splitting `ℝ⁴ = N(θ) ⊕ T(θ)` with two-sided tangent bounds `(1 - ν/4)‖w‖ ≤ ‖B(θ)w‖ ≤ (1 + ν/4)‖w‖` strictly dominated by normal contraction `≤ 1 - ν/2` and expansion `≥ 1 + ν/2` (counts matching `(L, β)`), over uniform positive return durations `τ(θ) ∈ [τLo, τHi]`. By compactness of the torus and uniform return-time bounds, this implies full-time dominated normal hyperbolicity for each fixed wedge parameter. Additional geometric regularity of the circle parametrization `γ`, `Θ` (`γ` injective modulo `2π` and regular; `Θ` a `C²` degree-1 lift with `Θ' ≥ 1/2`) and local section-ball validity (`hpar_sec`, `htrace` / `Covers`) are established in the internal proof witnesses `ToralFSN.WedgeCircleData` (`ToralFSN/WedgeCircles.lean`, lines 6255–6276) and `ToralFSN.WedgeTorusData` (`ToralFSN/TorusSuspension.lean`, lines 3067–3075) rather than re-exported as extra fields of `NondegenerateToriConclusion`.

## Paper scope boundaries

Only the three declarations in `comparator.json` are configured as Comparator targets; the rest of the paper is **not** claimed as fully formalized:

- **Not formalized**:
  - §2.2 eq. (2.5) (desingularized slow equations and time orientation), the unnumbered folded-branch expansion preceding eq. (2.7) (`paper/cycles.tex`, line 87; eq. (2.7) itself is the ordinary branch, covered by `theorem_2_2`), eq. (2.8) (centre-graph stability exchange and converse equivalences), the general chart-change invariance proof for `L` and `ρ` across arbitrary normalized slow charts (`paper/cycles.tex`, lines 110–117; formula (2.9) for `L` itself is encoded in `Coeff.cubic` and used in (2.13)), §2.3 `L ≠ 0` genericity remark (`paper/cycles.tex`, lines 192–201), and parameter-shift reparameterization (`paper/cycles.tex`, lines 203–208).
  - §3 **Proposition 3.1** (analytic counterexample to Vo's conjecture) and the surrounding §3 analysis (eqs. (3.1)–(3.7)).
  - §4 eq. (4.4a) (4D divergence integral for `S`) and the full variational trace algorithm of eq. (4.4).
  - §6.5 **Proposition 6.4** (degenerate `L = 0, γ ≠ 0` quintic branch, coexistence, and exclusion) and the surrounding §6.5 analysis (eqs. (6.16)–(6.21)).
  - §7 **Corollary 7.1** and **Proposition 7.2** (averaged-flow Hopf comparisons, finite-order polynomial matching flows, and flat-perturbation boundary examples, eqs. (7.1)–(7.7)).
  - §§8–9 concrete oscillator and calcium-model systems, **Proposition 9.1**, and **Appendices A–B** (oscillator feedback expansion and interval-arithmetic validation, Table 1).
- **Partially covered in internal proof modules (not full-generality Comparator targets)**:
  - §5 **Lemma 5.2**: the map `Q`, conjugacy, and remainder are `C^∞`, while the equivariant coefficients `A, C₁, B₁` are proved at `C⁶` regularity in `ToralFSN/NormalForm.lean`.
  - §6.2 **Proposition 6.2**: specialized in `ToralFSN/WedgeCircles.lean` to the nondegenerate `L ≠ 0` wedge (the degenerate `L = 0, τ ≠ 0` thin wedge `0 < |Δ| < c₂ ε τ²` is not formalized).
  - §6.4 **Lemma 6.3**: specialized in `ToralFSN/LocalCount.lean` to `L ≠ 0`, where it is applied on both sides of the narrow parameter band `0 < ε < ε₀`, `|μ - μ_*(ε)| < c₀ ε` (both wedge uniqueness and non-wedge exclusion); the general `a > 0` lemma allowing `L = 0` is not formalized.

## Challenge / Solution / Audit layout

- `Challenge.lean` (696 lines, 40,582 bytes; below Palomar's 1,000-line / 100-KiB hard cap, above the non-blocking 300-line / 32-KiB soft warning): standalone Mathlib-only statement file using 11 direct `public import Mathlib.*` imports (no project-local proof or helper imports). Its definitions prefix (596 lines, 33,389 bytes) matches `ToralFSN/PalomarStatement.lean` (597 lines, 33,410 bytes, excluding its trailing `end ToralFSN.Palomar` line) byte-for-byte with zero placeholder holes, followed only by the three compared theorems.
- `Solution.lean` publicly imports `ToralFSN.PalomarBridge` (where the three compared theorems and the additional audited bridge `ToralFSN.Palomar.theorem_2_2_from_cycle_bridge` connecting `ToralFSN.CycleSimpleII` are proved) together with the internal proof modules (`ToralFSN.*`, `I41.*`, `PaperLib.*`), and directly declares only the auxiliary algebraic lemma `ToralFSN.foldDet`. `Solution` never imports `Challenge`; all proved declarations have zero placeholder holes and depend only on `[propext, Classical.choice, Quot.sound]`.
- `comparator.json` configures the exact three `ToralFSN.Palomar.*` theorem targets and the three permitted standard axioms.
- `Audit.lean` is an axiom-audit script running `#print axioms` on 98 declarations (94 internal declarations plus 4 `ToralFSN.Palomar.*` declarations); it is not a 98-target Comparator configuration.

## Reproducing checks

From this directory with Lean 4.36.0 and Python 3, in a fresh writable checkout run `lake exe cache get && python3 check.py` without updating `lake-manifest.json`. Offline with a clean matching read-only package cache `$READONLY_PACKAGES`:

```sh
mkdir -p .lake
ln -s "$READONLY_PACKAGES" .lake/packages
LEAN_NUM_THREADS=2 nice -n 12 python3 check.py --readonly
LEAN_NUM_THREADS=2 nice -n 12 bash compare.sh
LEAN_NUM_THREADS=2 nice -n 12 bash compare.sh --audit
```

Use an absolute path for `READONLY_PACKAGES`; do not run `ln -s` if `.lake/packages` already exists.

- `check.py --readonly` checks package pins, tracked changes, read-only permissions, line limits, `module` headers, forbidden tokens, verbatim `PalomarStatement.lean` prefix matching, builds `Challenge` and `Solution`, and verifies all 98 `#print axioms` entries in `Audit.lean`.
- `compare.sh` exports NDJSON files for the three `comparator.json` targets, runs `leanchecker --silent --from-export`, `con-ron`, and `lake comparator --challenge-from-export ... --solution-from-export ...`.
- `compare.sh --audit` exports the 98 audited declarations from `Solution` and runs `leanchecker --silent --from-export` and `con-ron`, exiting without running a Challenge comparison.

The build and export steps (`check.py`, `compare.sh`, and plain `lake comparator` without `--*-from-export`) require readable package paths (and plain `lake comparator` inside `bwrap` requires materialized `.lake/packages` rather than a symlink into a masked home path); when both pre-built NDJSON exports are passed via `--challenge-from-export` and `--solution-from-export`, `lake comparator` skips project loading and building. In all cases, standard sandboxed `lake comparator` requires an environment that permits `bwrap` user-namespace creation; inside nested sandboxes that deny `bwrap` user namespaces, standard sandboxed `lake comparator` cannot complete. These local checks do not constitute an official protected Palomar precheck or independent human mathematical peer review.
