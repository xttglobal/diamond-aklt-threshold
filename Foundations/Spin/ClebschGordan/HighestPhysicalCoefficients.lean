/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.HighestCoefficients

/-! # Physical highest-vector coefficients

The binomial bracket expansion is transported
through the polynomial Hilbert isometry. Its positive normalizing
factors give the explicit alternating highest-vector coefficients.
-/

noncomputable section
namespace Foundations.Spin

/-- Explicit coefficient of the normalized bracket highest vector. -/
def cgHighestCoefficient (a b r : ℕ) (t : Fin (r + 1)) : ℂ :=
  ((-1 : ℂ) ^ t.val * (r.choose t.val : ℂ)) /
    ((cgHighestNorm a b r : ℂ) * spinBiNormalization (a + r) (b + r) (cgHighestIndex a b r t))

/-- Physical expansion of the constructed normalized highest vector. -/
theorem cgTensorIsometry_highest_expansion (a b r : ℕ) :
    cgTensorIsometry a b r (EuclideanSpace.single (0 : Fin (a + b + 1)) 1) =
      ∑ t : Fin (r + 1), cgHighestCoefficient a b r t •
        spinPairBasis (a + r) (b + r) (cgHighestIndex a b r t) := by
  apply (biPolyTensorModel (a + r) (b + r)).injective
  change biPolyTensorModel (a + r) (b + r)
    ((biPolyTensorModel (a + r) (b + r)).symm
      (cgPolynomialIsometry a b r (EuclideanSpace.single 0 1))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, map_sum]
  apply Subtype.ext
  rw [cgPolynomialIsometry_highest, spinBracket_highest_expansion, Finset.smul_sum]
  simp only [map_smul, biPolyTensorModel_basis, biPolySpinNormalizedBasis,
    Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0,
    Submodule.coe_sum, Submodule.coe_smul, smul_smul]
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  unfold cgHighestCoefficient
  have hn := spinBiNormalization_complex_ne_zero (a + r) (b + r) (cgHighestIndex a b r t)
  have hh : (cgHighestNorm a b r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (cgHighestNorm_pos a b r).ne'
  field_simp

/-- The finite formula is the physical inner-product coefficient at each bracket index. -/
theorem cgTensorIsometry_highest_coefficient (a b r : ℕ) (t : Fin (r + 1)) :
    inner ℂ (spinPairBasis (a + r) (b + r) (cgHighestIndex a b r t))
      (cgTensorIsometry a b r (EuclideanSpace.single (0 : Fin (a + b + 1)) 1)) =
        cgHighestCoefficient a b r t := by
  rw [cgTensorIsometry_highest_expansion, inner_sum]
  simp only [spinPair_inner_smul_right, orthonormal_iff_ite.mp (spinPairBasis (a + r) (b + r)).orthonormal,
    (cgHighestIndex_injective a b r).eq_iff, mul_ite, mul_one, mul_zero]
  simp

/-- The highest-vector coefficients are real with the prescribed alternating sign. -/
theorem cgHighestCoefficient_real (a b r : ℕ) (t : Fin (r + 1)) :
    cgHighestCoefficient a b r t =
      (((-1 : ℝ) ^ t.val * (r.choose t.val : ℝ) /
        (cgHighestNorm a b r * spinBiNormalization (a + r) (b + r) (cgHighestIndex a b r t))) : ℂ) := by
  simp [cgHighestCoefficient]

/-- Removing the specified alternating phase leaves a strictly positive coefficient. -/
theorem cgHighestCoefficient_phase_pos (a b r : ℕ) (t : Fin (r + 1)) :
    0 < ((-1 : ℂ) ^ t.val * cgHighestCoefficient a b r t).re := by
  rw [cgHighestCoefficient_real]
  have he : (-1 : ℝ) ^ t.val * ((-1 : ℝ) ^ t.val * (r.choose t.val : ℝ) /
      (cgHighestNorm a b r * spinBiNormalization (a + r) (b + r) (cgHighestIndex a b r t))) =
      (r.choose t.val : ℝ) /
        (cgHighestNorm a b r * spinBiNormalization (a + r) (b + r) (cgHighestIndex a b r t)) := by
    rw [mul_div_assoc, ← mul_assoc, ← mul_pow]
    norm_num
  have hc : 0 < (r.choose t.val : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : t.val ≤ r)
  have hp := div_pos hc (mul_pos (cgHighestNorm_pos a b r)
    (spinBiNormalization_pos (a + r) (b + r) (cgHighestIndex a b r t)))
  simpa only [← Complex.ofReal_neg, ← Complex.ofReal_one, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re, he] using hp

/-- The highest-vector squared coefficients sum to one. -/
theorem cgHighestCoefficient_normalized (a b r : ℕ) :
    ∑ t : Fin (r + 1), ‖cgHighestCoefficient a b r t‖ ^ 2 = 1 := by
  have ho := (spinPairBasis (a + r) (b + r)).orthonormal.comp
    (cgHighestIndex a b r) (cgHighestIndex_injective a b r)
  have hh := ho.inner_sum (cgHighestCoefficient a b r) (cgHighestCoefficient a b r) Finset.univ
  change inner ℂ (∑ t, cgHighestCoefficient a b r t • spinPairBasis (a + r) (b + r) (cgHighestIndex a b r t))
    (∑ t, cgHighestCoefficient a b r t • spinPairBasis (a + r) (b + r) (cgHighestIndex a b r t)) = _ at hh
  rw [← cgTensorIsometry_highest_expansion, (cgTensorIsometry a b r).inner_map_map] at hh
  have hs := congrArg Complex.re hh
  simp only [Complex.sq_norm]
  simpa [map_sum, Complex.mul_re, Complex.normSq_apply] using hs.symm

end Foundations.Spin
