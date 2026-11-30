/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.BracketKernel
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Graph bracket factors in the full polynomial ring. -/
noncomputable section
namespace AKLT
open MvPolynomial
variable {V : Type*}

/-- The invariant alternating bracket of two distinct physical sites. -/
def graphSpinBracket (i j : V) : MvPolynomial (V × Fin 2) ℂ :=
  X (i, 0) * X (j, 1) - X (i, 1) * X (j, 0)

/-- Each edge between distinct sites contributes an irreducible factor even in the full
many-site polynomial ring, not just in a two-site subring. -/
theorem graphSpinBracket_irreducible (i j : V) (distinct : i ≠ j) :
    Irreducible (graphSpinBracket i j) := by
  classical
  have heq : graphSpinBracket i j =
      X (j, 1) * X (i, 0) + (-(X (i, 1) : MvPolynomial (V × Fin 2) ℂ) * X (j, 0)) := by
    unfold graphSpinBracket
    ring
  rw [heq]
  apply irreducible_mul_X_add
  · exact X_ne_zero _
  · simp [distinct]
  · intro h
    have hh := vars_mul (-(X (i, 1) : MvPolynomial (V × Fin 2) ℂ)) (X (j, 0)) h
    simp [distinct] at hh
  · apply (X_prime (R := ℂ) (i := (j, (1 : Fin 2)))).irreducible.isRelPrime_iff_not_dvd.mpr
    intro h
    have hn : (X (j, 1) : MvPolynomial (V × Fin 2) ℂ) ∣ X (i, 1) * X (j, 0) := by
      simpa only [neg_mul, dvd_neg] using h
    rcases (X_prime (R := ℂ) (i := (j, 1))).dvd_mul.mp hn with h | h
    · have he : j = i := by simpa using h
      exact distinct he.symm
    · simp at h

/-- Irreducible edge brackets are prime in this polynomial domain. -/
theorem graphSpinBracket_prime (i j : V) (distinct : i ≠ j) :
    Prime (graphSpinBracket i j) :=
  (graphSpinBracket_irreducible i j distinct).prime

/-- In particular no bracket of two distinct sites vanishes. -/
theorem graphSpinBracket_ne_zero (i j : V) (distinct : i ≠ j) :
    graphSpinBracket i j ≠ 0 := (graphSpinBracket_prime i j distinct).ne_zero

/-- The finite valence-bond polynomial before imposing residual site degrees. -/
def graphBracketProduct [DecidableEq V] (edges : Finset (V × V)) :
    MvPolynomial (V × Fin 2) ℂ := ∏ e ∈ edges, graphSpinBracket e.1 e.2

/-- The edge product never vanishes, including the empty graph. -/
theorem graphBracketProduct_ne_zero [DecidableEq V] (edges : Finset (V × V))
    (simple : ∀ e ∈ edges, e.1 ≠ e.2) : graphBracketProduct edges ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro e he
  exact graphSpinBracket_ne_zero _ _ (simple e he)

end AKLT
