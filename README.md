# Invariant Tori at a Folded Saddle-Node of Periodic Orbits

[![Lean formal verification](https://github.com/h-lu/invariant-tori-folded-saddle-node/actions/workflows/lean.yml/badge.svg?branch=lean%2Fmain-theorem-20261223)](https://github.com/h-lu/invariant-tori-folded-saddle-node/actions/workflows/lean.yml?query=branch%3Alean%2Fmain-theorem-20261223)

**Haibo Lu** · Shanghai Institute of Technology

[Read the paper (PDF, 36 pages)](toral-fsn-g3.pdf) · [Complete source and supplementary materials](toral-fsn-author-source.zip)

## The question

A fast oscillation with a slowly varying periodic envelope has two natural phases. When do those phases form an invariant two-dimensional torus in the *original*, four-dimensional fast–slow system?

At a fold of fast periodic orbits, an attracting and a repelling family coalesce. A type-II folded saddle-node occurs when an ordinary zero of the slow drift crosses the fold. In [Generic Torus Canards (2017), §9.3 of the preprint](https://arxiv.org/abs/1606.02366), Theodore Vo conjectured that such a crossing persists as a singular torus bifurcation at a parameter distance of order ε from the folded saddle-node.

![Fold of fast periodic orbits and a type-II crossing](figures/cycle-fold.png)

*Figure 1 (schematic).* At ε = 0 the fast cycles form two sheets: attracting and repelling. At a simple type-II crossing, the ordinary equilibrium branch meets the folded branch as the control parameter varies.

## Main results

We establish a sign classification for the original smooth autonomous flow with two fast and two slow variables, near a nondegenerate fold and a simple type-II exchange. The nonzero eigenvalue of the desingularized slow flow is oriented to agree with slow time on the attracting sheet.

- **Positive eigenvalue:** the nearby periodic orbit has three real multipliers and is the only nonempty compact invariant set in a fixed tube, for sufficiently small positive ε and nearby parameters. In particular, there is no invariant torus there.
- **Negative eigenvalue:** the periodic orbit has a unique nearby crossing of the unit circle by a conjugate multiplier pair at μ = μ₁ε + O(ε²). A generic nonvanishing cubic coefficient, computable from derivatives of the integrated slow drift, gives a nondegenerate torus bifurcation in the original flow.
- **A quantified neighbourhood of existence and uniqueness:** on the appropriate side of the bifurcation, throughout a parameter interval of length cε, there is exactly one invariant C² two-torus whose entire return section lies in the prescribed shrinking neighbourhood.

This identifies when the conjectured singular torus bifurcation occurs and when it is excluded, rather than relying on an averaged Hopf bifurcation alone. The manuscript states the precise hypotheses and the scope of the uniqueness result.

## How the proof works

We construct and analyse the three-dimensional first-return map of the original four-dimensional system, retaining the fast phase through a return section. The integrated slow drift is computed over the actual fast cycles; that weighting is important near the fold. On the oscillatory side, the return-map spectrum determines the unit-circle crossing and the leading parameter shift. A cubic radial coefficient gives the nondegeneracy criterion, and estimates for the return map establish the local invariant circle and uniqueness. Sweeping the circle under the original flow for one return constructs the invariant torus.

![Lifting an invariant circle to an invariant torus](figures/circle-lift.png)

*Figure 2 (schematic).* An invariant circle in the three-dimensional return section is transported by the flow through a full fast cycle; identifying the ends gives the two-torus.

## Lean 4 formalization

Theorem 2.2 is formalized in Lean 4.36.0 in [`formalization/`](formalization/), with Mathlib pinned to an immutable revision. The proof covers the normalized simple type-II crossing, the real and oscillatory cases, the nondegenerate torus bifurcation, and the stated local uniqueness/count of invariant tori.

- [`ToralFSN.theorem_2_2`](formalization/ToralFSN/MainTheorem.lean): unified theorem from normalized crossing data.
- [`ToralFSN.theorem_2_2_from_cycle`](formalization/ToralFSN/MainTheorem.lean): obtains the normalized hypotheses from a reference fast cycle and proves the unified theorem.
- The local independent rebuild and Comparator comparison of the complete theorem succeeded. The standalone Mathlib-only Challenge compares three targets: equation (2.2), the coordinate normalization of Section 2.1, and the full Theorem 2.2. All 97 audited declarations use only standard Lean axioms. The complete comparison passed Lean and con-ron (51,841 declarations), and nanoda checked 53,962 declarations. Official Palomar preflight and registration are separate; no independent human mathematical review is claimed.
- Build and audit instructions, precise scope, and source attribution: [formalization README](formalization/README.md) and [reuse ledger](formalization/REUSE.md). The formalization sources are licensed Apache-2.0; the original paper retains its existing terms.

```sh
cd formalization
lake exe cache get
python3 check.py
```

## Files and reproducibility

- `toral-fsn-g3.pdf`: final author manuscript.
- `paper/`: LaTeX source and figure source / numerical figure.
- `checks/`: symbolic, numerical and interval verification programs.
- `records/`: corresponding computational records.
- `toral-fsn-author-source.zip`: self-contained manuscript source and accompanying materials.

With TeX Live/latexmk, GNU Make and Poppler, run `make check` to rebuild and compare the PDF. Python dependencies are listed in `requirements.txt`. `make analytic`, `make numerical` and `make intervals` reproduce the respective calculation groups; `make reproduce` runs the complete set. The paper's appendix describes the numerical and interval computations and their precise role in the proof.

Paper: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The accompanying source and scripts are provided for inspection and reproduction; third-party dependencies retain their respective licenses.
