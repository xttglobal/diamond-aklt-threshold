/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.Multiplication

/-! # Exact binomial coefficients of physical homogeneous multiplication

The formula comes from the normalized
monomial models on both factors and the highest-spin target.
-/

noncomputable section
open scoped TensorProduct
namespace Foundations.Spin

/-- Homogeneous multiplication on each physical product-basis vector. -/
theorem spinPairMultiply_basis (n m : ℕ) (a : Fin (n + 1) × Fin (m + 1)) :
    spinPairMultiply n m (spinPairBasis n m a) =
      (highestSpinWeight n m a : ℂ) • EuclideanSpace.single (spinPairTotalIndex n m a) 1 := by
  apply (polynomialModel (n + m)).injective
  rw [spinPairBasis_apply, spinPairMultiply_model_tmul, map_smul]
  apply Subtype.ext
  change (polynomialModel n (EuclideanSpace.single a.1 1) : MvPolynomial (Fin 2) ℂ) *
    (polynomialModel m (EuclideanSpace.single a.2 1) : MvPolynomial (Fin 2) ℂ) =
      (highestSpinWeight n m a : ℂ) •
        (polynomialModel (n + m) (EuclideanSpace.single (spinPairTotalIndex n m a) 1) : MvPolynomial (Fin 2) ℂ)
  rw [polynomialModel_single_coe, polynomialModel_single_coe, polynomialModel_single_coe]
  have hs : (highestSpinWeight n m a : ℂ) *
      (spinNormalization (n + m) (spinPairTotalIndex n m a) : ℂ) =
      (spinNormalization n a.1 : ℂ) * (spinNormalization m a.2 : ℂ) := by
    rw [highestSpinWeight, Complex.ofReal_div, Complex.ofReal_mul]
    exact div_mul_cancel₀ _ (by exact_mod_cast (spinNormalization_pos (n + m) (spinPairTotalIndex n m a)).ne')
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hs]
  congr 1 <;> try ring
  have he : n + m - (a.1.val + a.2.val) = (n - a.1.val) + (m - a.2.val) := by
    have h0 := a.1.isLt
    have h1 := a.2.isLt
    omega
  simp only [spinPairTotalIndex, he, pow_add]
  ring

/-- The positive physical coefficient is the required square root of the product binomial weight. -/
theorem highestSpinWeight_sqrt (n m : ℕ) (a : Fin (n + 1) × Fin (m + 1)) :
    highestSpinWeight n m a =
      Real.sqrt ((n.choose a.1.val : ℝ) * (m.choose a.2.val : ℝ)) /
        Real.sqrt ((n + m).choose (a.1.val + a.2.val) : ℝ) := by
  simp only [highestSpinWeight, spinNormalization, spinPairTotalIndex]
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]

end Foundations.Spin
