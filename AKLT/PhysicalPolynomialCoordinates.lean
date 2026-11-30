/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.EdgeBracketColumns

/-! Exact inverse polynomial coordinates and their physical kernels. -/
noncomputable section
namespace AKLT
open Matrix Foundations.Spin
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An ordinary monomial is the inverse-binomial physical product vector. -/
theorem manyPolynomialModel_symm_monomial (d : V → ℕ) (s : SpinConfiguration d) :
    (manyPolynomialModel d).symm (manySpinMonomialBasis d s) =
      (spinConfigurationScale d s : ℂ)⁻¹ • spinManyBasis d s := by
  apply (manyPolynomialModel d).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, manyPolynomialModel_basis, smul_smul]
  have nonzero : (spinConfigurationScale d s : ℂ) ≠ 0 := by
    exact_mod_cast (spinConfigurationScale_pos d s).ne'
  rw [inv_mul_cancel₀ nonzero, one_smul]

theorem spinManyMatrixOperator_zero_iff (d : V → ℕ)
    (A : Matrix (SpinConfiguration d) (SpinConfiguration d) ℂ) (v : SpinMany d) :
    spinManyMatrixOperator d A v = 0 ↔ A *ᵥ (spinManyBasis d).repr v = 0 := by
  have h := LinearMap.toMatrix_mulVec_repr (spinManyBasis d) (spinManyBasis d)
    (spinManyMatrixOperator d A) v
  rw [spinManyMatrixOperator_toMatrix] at h
  rw [h]
  constructor
  · intro zero
    rw [zero, map_zero]
    rfl
  · intro zero
    apply (spinManyBasis d).repr.injective
    ext i
    simpa only [map_zero, Finsupp.zero_apply, Pi.zero_apply] using congrFun zero i

/-- The local physical projector annihilates the polynomial difference
of two ordinary monomials with equal pair charge and equal spectators. -/
theorem highestSpinLocal_polynomial_difference_kernel (d : V → ℕ) (i j : V)
    (distinct : i ≠ j) (t₁ t₂ : SpinConfiguration d)
    (spectators : ∀ k, k ≠ i → k ≠ j → t₁ k = t₂ k)
    (charge : (t₁ i).val + (t₁ j).val = (t₂ i).val + (t₂ j).val) :
    spinManyMatrixOperator d (spinPairLocalMatrix d i j (highestSpinProjectionMatrix (d i) (d j)))
      ((manyPolynomialModel d).symm (manySpinMonomialBasis d t₁ - manySpinMonomialBasis d t₂)) = 0 := by
  rw [map_sub, manyPolynomialModel_symm_monomial, manyPolynomialModel_symm_monomial,
    spinManyMatrixOperator_zero_iff]
  have coordinates (s : SpinConfiguration d) :
      (fun a => (spinManyBasis d).repr ((spinConfigurationScale d s : ℂ)⁻¹ •
        spinManyBasis d s) a) = (spinConfigurationScale d s : ℂ)⁻¹ • Pi.single s (1 : ℂ) := by
    ext a
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, eq_comm]
  change _ *ᵥ (fun a => (spinManyBasis d).repr
    ((spinConfigurationScale d t₁ : ℂ)⁻¹ • spinManyBasis d t₁ -
      (spinConfigurationScale d t₂ : ℂ)⁻¹ • spinManyBasis d t₂) a) = 0
  simp only [map_sub, Finsupp.sub_apply]
  change _ *ᵥ ((fun a => (spinManyBasis d).repr
      ((spinConfigurationScale d t₁ : ℂ)⁻¹ • spinManyBasis d t₁) a) -
    (fun a => (spinManyBasis d).repr
      ((spinConfigurationScale d t₂ : ℂ)⁻¹ • spinManyBasis d t₂) a)) = 0
  rw [coordinates, coordinates]
  exact highestSpinLocal_monomial_difference_kernel d i j distinct t₁ t₂ spectators charge
end AKLT
