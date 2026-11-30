/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.BidegreeAction

/-! # The invariant bracket polynomial

The bracket x₁y₂−y₁x₂ is a polynomial
of bidegree (1,1). Its invariance follows from determinant one, and its
multiplication maps are injective because the polynomial ring is a domain.
-/

noncomputable section
namespace Foundations.Spin

/-- The alternating bracket between the two variable pairs. -/
def spinBracket : MvPolynomial SpinBiVariable ℂ :=
  MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
    MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)

/-- The bracket transforms by the determinant under diagonal substitution. -/
theorem spinBiPolynomialAction_bracket (g : Matrix (Fin 2) (Fin 2) ℂ) :
    spinBiPolynomialAction g spinBracket = g.det • spinBracket := by
  simp [spinBracket, Matrix.det_fin_two, Fin.sum_univ_two, Algebra.smul_def]
  ring

/-- SU(2) invariance of the bracket. -/
theorem spinBracket_invariant (g : SU2) : spinBiPolynomialAction g.val spinBracket = spinBracket := by
  rw [spinBiPolynomialAction_bracket, (Matrix.mem_specialUnitaryGroup_iff.mp g.property).2, one_smul]

/-- The bracket has exactly bidegree (1,1). -/
theorem spinBracket_bidegree : spinBracket.IsWeightedHomogeneous spinBiWeight (1, 1) := by
  have h0 : (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) : MvPolynomial SpinBiVariable ℂ).IsWeightedHomogeneous spinBiWeight (1, 1) := by
    simpa [spinBiWeight] using (MvPolynomial.isWeightedHomogeneous_X ℂ spinBiWeight (0, 0)).mul
      (MvPolynomial.isWeightedHomogeneous_X ℂ spinBiWeight (1, 1))
  have h1 : (MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) : MvPolynomial SpinBiVariable ℂ).IsWeightedHomogeneous spinBiWeight (1, 1) := by
    simpa [spinBiWeight] using (MvPolynomial.isWeightedHomogeneous_X ℂ spinBiWeight (0, 1)).mul
      (MvPolynomial.isWeightedHomogeneous_X ℂ spinBiWeight (1, 0))
  exact (BiPolySpin 1 1).sub_mem h0 h1

/-- A concrete evaluation witnesses that the bracket is nonzero. -/
theorem spinBracket_ne_zero : spinBracket ≠ 0 := by
  intro h
  have hh := congrArg (MvPolynomial.eval (fun i : SpinBiVariable =>
    if i = (0, 0) ∨ i = (1, 1) then (1 : ℂ) else 0)) h
  norm_num [spinBracket] at hh

/-- Every bracket power has the expected bidegree, including power zero. -/
theorem spinBracket_pow_bidegree (r : ℕ) :
    (spinBracket ^ r).IsWeightedHomogeneous spinBiWeight (r, r) := by
  simpa using spinBracket_bidegree.pow r

/-- Multiplication by bracket^r between the bidegree submodules. -/
def spinBracketMultiply (n m r : ℕ) : BiPolySpin n m →ₗ[ℂ] BiPolySpin (n + r) (m + r) where
  toFun p := ⟨spinBracket ^ r * p.val, by
    simpa [Nat.add_comm] using (spinBracket_pow_bidegree r).mul p.property⟩
  map_add' p q := by apply Subtype.ext; simp [mul_add]
  map_smul' c p := by apply Subtype.ext; simp

/-- Bracket multiplication is injective in every bidegree and at every power. -/
theorem spinBracketMultiply_injective (n m r : ℕ) : Function.Injective (spinBracketMultiply n m r) := by
  intro p q h
  apply Subtype.ext
  exact mul_left_cancel₀ (pow_ne_zero r spinBracket_ne_zero) (congrArg Subtype.val h)

/-- Each bracket-power multiplication is SU(2)-equivariant. -/
theorem spinBracketMultiply_intertwines (n m r : ℕ) (g : SU2) (p : BiPolySpin n m) :
    spinBracketMultiply n m r (biPolySpinRep n m g p) =
      biPolySpinRep (n + r) (m + r) g (spinBracketMultiply n m r p) := by
  apply Subtype.ext
  change spinBracket ^ r * spinBiPolynomialAction g.val p.val =
    spinBiPolynomialAction g.val (spinBracket ^ r * p.val)
  rw [map_mul, map_pow, spinBracket_invariant]

end Foundations.Spin
