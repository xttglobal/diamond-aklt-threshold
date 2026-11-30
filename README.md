# Néel order begins at two singlets per bond in the diamond AKLT model

Paper: *Néel order begins at two singlets per bond in the diamond AKLT model* ([doi:10.5281/zenodo.24700024](https://doi.org/10.5281/zenodo.24700024)).

Julius Chandler, XTT. The results, proofs and Lean formalisation in the paper and in this repository were produced by AI systems in research directed by the author at XTT.

Lean 4 proofs of both parts of Theorem 1: at one singlet per bond every frustration-free state has staggered mean square at most C/L on cubes of side L and is spin-rotation invariant when it is periodic under a finite-index group of cell translations, and for each integer multiplicity M ≥ 2 there is a frustration-free state, invariant under all cell translations, satisfying (1).

## Build

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
```

`Axioms.lean` is not part of the default target; it checks that the two parts of Theorem 1 have the stated types and prints the axioms used by each theorem in the table below. To replay the proofs in the Lean kernel after the build, run `LEAN_NUM_THREADS=1 lake env leanchecker -v AKLT Foundations`. `VERIFY.md` records the verification of this repository: build, axioms and kernel replay.

## Results

| Result in the paper | Lean declaration | File |
| --- | --- | --- |
| Theorem 1, M = 1: ω(Q_L²) ≤ C/L, and SU(2) invariance under finite-index periodicity | `AKLT.DiamondPeriodicRotation.spinTwoDisorder` : `AKLT.DiamondState.SpinTwoDisorder` | `AKLT/DiamondPeriodicRotation.lean` (statement in `AKLT/DiamondState.lean`) |
| Theorem 1, M ≥ 2: ordered translation-invariant states, (1) | `AKLT.DiamondPhysicalOrder.orderedStates` : `AKLT.DiamondState.OrderedStates` | `AKLT/DiamondPhysicalOrder.lean` (statement in `AKLT/DiamondState.lean`) |
| Lemma 2 (§3, pressure bound at positive field) | `AKLT.DiamondFinitePressure.domination` | `AKLT/DiamondFinitePressure.lean` |

The `Foundations` directory holds the modules of a supporting spin-representation library that these proofs import.

## Scope

The decimal value 2.66 quoted after Theorem 1, a rounding of the lower bound on 5m₂, uses the literature value of the diamond Watson integral and is not formalised.

## Versions

- Lean toolchain: `leanprover/lean4:v4.32.0`
- mathlib: commit `81a5d257c8e410db227a6665ed08f64fea08e997`

## Licence

Apache 2.0; see `LICENSE`.
