/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.MatrixEntries

/-! # Binomial-scaled coordinates and their weighted physical metric

The binomial-scaled basis is binomial times the ordinary
monomial, so its product-basis squared norm is the product binomial
weight. Its change to physical orthonormal coordinates is positive diagonal.
In this basis the highest-spin projections have rational entries. Lean
names containing `Checker` refer to this basis.
-/

noncomputable section
open Module
namespace Foundations.Spin

/-- The positive physical coordinate scale squares to the exact binomial weight. -/
theorem spinBiNormalization_sq (n m : ℕ) (a : Fin (n + 1) × Fin (m + 1)) :
    spinBiNormalization n m a ^ 2 = (spinPairWeight n m a : ℝ) := by
  simp [spinBiNormalization, mul_pow, spinNormalization_sq, spinPairWeight]

/-- Exact squared coordinate scale in the physical complex coefficient field. -/
theorem spinBiNormalization_complex_sq (n m : ℕ) (a : Fin (n + 1) × Fin (m + 1)) :
    (spinBiNormalization n m a : ℂ) ^ 2 = (spinPairWeight n m a : ℂ) := by
  exact_mod_cast spinBiNormalization_sq n m a

/-- The coordinate scale is the positive square root of the binomial weight. -/
theorem spinBiNormalization_sqrt (n m : ℕ) (a : Fin (n + 1) × Fin (m + 1)) :
    spinBiNormalization n m a = Real.sqrt (spinPairWeight n m a : ℝ) := by
  rw [← spinBiNormalization_sq, Real.sqrt_sq (spinBiNormalization_pos n m a).le]

/-- Nonzero physical coordinate scale in the complex coefficient field. -/
theorem spinBiNormalization_complex_ne_zero (n m : ℕ) (a : Fin (n + 1) × Fin (m + 1)) :
    (spinBiNormalization n m a : ℂ) ≠ 0 := by exact_mod_cast (spinBiNormalization_pos n m a).ne'

/-- The binomial-scaled basis inside the physical tensor product. -/
def spinPairCheckerBasis (n m : ℕ) : Basis (Fin (n + 1) × Fin (m + 1)) ℂ (SpinPair n m) :=
  (spinPairBasis n m).toBasis.unitsSMul fun a =>
    Units.mk0 (spinBiNormalization n m a : ℂ) (spinBiNormalization_complex_ne_zero n m a)

/-- The binomial-scaled basis is the positive diagonal scaling of the physical orthonormal basis. -/
theorem spinPairCheckerBasis_apply (n m : ℕ) (a : Fin (n + 1) × Fin (m + 1)) :
    spinPairCheckerBasis n m a = (spinBiNormalization n m a : ℂ) • spinPairBasis n m a := by
  simp only [spinPairCheckerBasis, Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0,
    OrthonormalBasis.coe_toBasis]

/-- The binomial-scaled basis is product-binomial times the ordinary bidegree monomial. -/
theorem spinPairCheckerBasis_polynomial (n m : ℕ) (a : Fin (n + 1) × Fin (m + 1)) :
    biPolyTensorModel n m (spinPairCheckerBasis n m a) =
      (spinPairWeight n m a : ℂ) • biPolySpinMonomialBasis n m a := by
  rw [spinPairCheckerBasis_apply, map_smul, biPolyTensorModel_basis]
  simp only [biPolySpinNormalizedBasis, Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0,
    smul_smul, ← pow_two, spinBiNormalization_complex_sq]

/-- The Gram metric in binomial-scaled coordinates is diagonal with product-binomial weights. -/
theorem spinPairCheckerBasis_inner (n m : ℕ) (a b : Fin (n + 1) × Fin (m + 1)) :
    inner ℂ (spinPairCheckerBasis n m a) (spinPairCheckerBasis n m b) =
      if a = b then (spinPairWeight n m a : ℂ) else 0 := by
  rw [spinPairCheckerBasis_apply, spinPairCheckerBasis_apply,
    spinPair_inner_smul_left n m, spinPair_inner_smul_right n m]
  rw [orthonormal_iff_ite.mp (spinPairBasis n m).orthonormal a b]
  by_cases h : a = b
  · subst b
    simp only [ite_true, Complex.conj_ofReal, mul_one, ← pow_two, spinBiNormalization_complex_sq]
  · simp only [if_neg h, mul_zero]

/-- Exact coordinate transformation from the physical orthonormal basis to the binomial-scaled basis. -/
theorem spinPairCheckerBasis_repr (n m : ℕ) (v : SpinPair n m)
    (a : Fin (n + 1) × Fin (m + 1)) :
    (spinPairCheckerBasis n m).repr v a =
      (spinBiNormalization n m a : ℂ)⁻¹ * (spinPairBasis n m).repr v a := by
  rw [spinPairCheckerBasis, Basis.repr_unitsSMul]
  simp only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0,
    OrthonormalBasis.coe_toBasis_repr_apply, smul_eq_mul]

end Foundations.Spin
