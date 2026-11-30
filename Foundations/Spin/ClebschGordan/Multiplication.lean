/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.BracketKernel
import Foundations.Spin.ClebschGordan.CoefficientOrthogonality

/-! # Homogeneous multiplication of two physical spins

Polynomial multiplication gives a map
from the physical tensor product to the highest spin. Its basis formula
provides the binomial square-root weights of the maximal-spin component.
-/

noncomputable section
open scoped TensorProduct
namespace Foundations.Spin

/-- Bilinear multiplication of the normalized physical polynomial models. -/
def spinPairMultiplyBilinear (n m : ℕ) : SpinSpace n →ₗ[ℂ] SpinSpace m →ₗ[ℂ] SpinSpace (n + m) where
  toFun v := (polynomialModel (n + m)).symm.toLinearMap.comp
    ((polySpinMul n m (polynomialModel n v)).comp (polynomialModel m).toLinearMap)
  map_add' v w := by
    apply LinearMap.ext
    intro u
    simp
  map_smul' c v := by
    apply LinearMap.ext
    intro u
    simp

/-- The homogeneous multiplication map on the physical Hilbert tensor product. -/
def spinPairMultiply (n m : ℕ) : SpinPair n m →ₗ[ℂ] SpinSpace (n + m) :=
  TensorProduct.lift (spinPairMultiplyBilinear n m)

/-- Exact polynomial formula for multiplication on every physical pure tensor. -/
theorem spinPairMultiply_model_tmul (n m : ℕ) (v : SpinSpace n) (w : SpinSpace m) :
    polynomialModel (n + m) (spinPairMultiply n m (v ⊗ₜ[ℂ] w)) =
      polySpinMul n m (polynomialModel n v) (polynomialModel m w) := by
  exact (polynomialModel (n + m)).apply_symm_apply _

/-- The multiplication map intertwines the SU(2) representations. -/
theorem spinPairMultiply_intertwines (n m : ℕ) (g : SU2) (v : SpinPair n m) :
    spinPairMultiply n m (spinPairRep n m g v) = spinRep (n + m) g (spinPairMultiply n m v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul v w =>
    apply (polynomialModel (n + m)).injective
    change polynomialModel (n + m) (spinPairMultiply n m (spinRep n g v ⊗ₜ[ℂ] spinRep m g w)) = _
    rw [spinPairMultiply_model_tmul, polynomialModel_intertwines,
      polynomialModel_intertwines, polynomialModel_intertwines, spinPairMultiply_model_tmul]
    exact (polySpinAction_mul_polynomial n m g.val (polynomialModel n v) (polynomialModel m w)).symm
  | add v w hv hw => simp only [map_add, hv, hw]

/-- The admissible sum of product-basis weight indices. -/
def spinPairTotalIndex (n m : ℕ) (a : Fin (n + 1) × Fin (m + 1)) : Fin (n + m + 1) :=
  ⟨a.1.val + a.2.val, by have h0 := a.1.isLt; have h1 := a.2.isLt; omega⟩

/-- Positive square-root binomial weight of the physical multiplication map. -/
def highestSpinWeight (n m : ℕ) (a : Fin (n + 1) × Fin (m + 1)) : ℝ :=
  spinNormalization n a.1 * spinNormalization m a.2 /
    spinNormalization (n + m) (spinPairTotalIndex n m a)

/-- Every physical multiplication coefficient is strictly positive. -/
theorem highestSpinWeight_pos (n m : ℕ) (a : Fin (n + 1) × Fin (m + 1)) : 0 < highestSpinWeight n m a :=
  div_pos (mul_pos (spinNormalization_pos n a.1) (spinNormalization_pos m a.2))
    (spinNormalization_pos (n + m) (spinPairTotalIndex n m a))

/-- Exact squared binomial weight of the physical multiplication coefficient. -/
theorem highestSpinWeight_sq (n m : ℕ) (a : Fin (n + 1) × Fin (m + 1)) :
    highestSpinWeight n m a ^ 2 =
      (n.choose a.1.val : ℝ) * (m.choose a.2.val : ℝ) / (n + m).choose (a.1.val + a.2.val) := by
  simp only [highestSpinWeight, div_pow, mul_pow, spinNormalization_sq, spinPairTotalIndex]

end Foundations.Spin
