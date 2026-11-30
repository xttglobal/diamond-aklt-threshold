# Verification record

Checked on 30 November 2026 from a clean copy of this repository (no build cache), with Lean 4.32.0 and mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`.

## Sources

SHA-256 of the sorted list of SHA-256 sums of every `.lean` file, the lakefile, `lake-manifest.json` and `lean-toolchain`: `6eea37ee5704e21571cd0f350ccfe0bdde5aa9978da700cb871eccf042f0cee9`. To reproduce, run this at the repository root:

```sh
find . -path ./.lake -prune -o -type f \( -name '*.lean' -o -name 'lakefile.*' -o -name 'lake-manifest.json' -o -name 'lean-toolchain' \) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

## Build

`lake build` succeeded (4049 jobs, including the dependencies).

## Axioms

`lake env lean Axioms.lean` reports that all 3 declarations listed there depend only on `propext`, `Classical.choice` and `Quot.sound`:

```
'AKLT.DiamondPeriodicRotation.spinTwoDisorder' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.DiamondPhysicalOrder.orderedStates' depends on axioms: [propext, Classical.choice, Quot.sound]
'AKLT.DiamondFinitePressure.domination' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Kernel replay

`lake env leanchecker -v AKLT Foundations` replayed all 226 project modules in the Lean kernel, exit code 0.

## Source scan

Outside comments, the project sources contain no `sorry`, `admit`, `axiom` declaration, `native_decide`, `implemented_by` or `@[extern]`.
