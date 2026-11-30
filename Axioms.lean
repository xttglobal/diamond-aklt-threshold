/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT

/-! Axiom report for the results of the paper. Run with `lake env lean Axioms.lean`. -/

-- Theorem 1, case M = 1: the C/L bound on the staggered mean square and
-- spin-rotation invariance under a finite-index group of cell translations.
example : AKLT.DiamondState.SpinTwoDisorder := AKLT.DiamondPeriodicRotation.spinTwoDisorder
#print axioms AKLT.DiamondPeriodicRotation.spinTwoDisorder

-- Theorem 1, case M ≥ 2: ordered translation-invariant frustration-free states, (1).
example : AKLT.DiamondState.OrderedStates := AKLT.DiamondPhysicalOrder.orderedStates
#print axioms AKLT.DiamondPhysicalOrder.orderedStates

-- Lemma 2: one error sequence bounds the source pressure for every source array.
#print axioms AKLT.DiamondFinitePressure.domination
