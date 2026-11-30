/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.DiagonalSimilarity

/-! # The rational matrix is the projection in binomial-scaled coordinates

The coordinate matrix is computed in the
binomial-scaled polynomial basis. Its idempotence follows from the
physical orthogonal projection.
-/

noncomputable section
namespace Foundations.Spin

/-- The rational entries are the physical operator in the binomial-scaled basis. -/
theorem highestSpinProjection_checkerMatrix (n m : ℕ) :
    LinearMap.toMatrix (spinPairCheckerBasis n m) (spinPairCheckerBasis n m)
      (highestSpinProjection n m).toLinearMap = highestSpinRationalCoordinates n m := by
  ext a b
  rw [LinearMap.toMatrix_apply, spinPairCheckerBasis_repr, spinPairCheckerBasis_apply, map_smul,
    OrthonormalBasis.repr_apply_apply, spinPair_inner_smul_right n m]
  have he : inner ℂ (spinPairBasis n m a) (highestSpinProjection n m (spinPairBasis n m b)) =
      highestSpinProjectionMatrix n m a b := by
    rw [highestSpinProjectionMatrix, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    rfl
  change (spinBiNormalization n m a : ℂ)⁻¹ * ((spinBiNormalization n m b : ℂ) *
    inner ℂ (spinPairBasis n m a) (highestSpinProjection n m (spinPairBasis n m b))) =
      if a.1.val + a.2.val = b.1.val + b.2.val then
        (spinPairWeight n m b : ℂ) / (n + m).choose (b.1.val + b.2.val) else 0
  rw [he, highestSpinProjection_matrix_scale]
  by_cases h : a.1.val + a.2.val = b.1.val + b.2.val
  · simp only [if_pos h]
    rw [← spinBiNormalization_complex_sq n m b]
    field_simp [spinBiNormalization_complex_ne_zero n m a]
  · simp only [if_neg h, mul_zero]

/-- The physical projection is idempotent as a linear map. -/
theorem highestSpinProjection_linearMap_idempotent (n m : ℕ) :
    (highestSpinProjection n m).toLinearMap * (highestSpinProjection n m).toLinearMap =
      (highestSpinProjection n m).toLinearMap := by
  exact congrArg ContinuousLinearMap.toLinearMap (highestSpinProjection_isStarProjection n m).isIdempotentElem

/-- The physical matrix is idempotent because it represents the orthogonal projection. -/
theorem highestSpinProjectionMatrix_idempotent (n m : ℕ) :
    highestSpinProjectionMatrix n m * highestSpinProjectionMatrix n m = highestSpinProjectionMatrix n m := by
  rw [highestSpinProjectionMatrix, ← LinearMap.toMatrix_mul, highestSpinProjection_linearMap_idempotent]

/-- The complex binomial-scaled coordinate matrix is idempotent as the projection matrix. -/
theorem highestSpinRationalCoordinates_idempotent (n m : ℕ) :
    highestSpinRationalCoordinates n m * highestSpinRationalCoordinates n m = highestSpinRationalCoordinates n m := by
  rw [← highestSpinProjection_checkerMatrix, ← LinearMap.toMatrix_mul, highestSpinProjection_linearMap_idempotent]

/-- The exact rational matrix is idempotent. -/
theorem highestSpinRationalMatrix_idempotent (n m : ℕ) :
    highestSpinRationalMatrix n m * highestSpinRationalMatrix n m = highestSpinRationalMatrix n m := by
  have hh := highestSpinRationalCoordinates_idempotent n m
  rw [← highestSpinRationalMatrix_cast, ← Matrix.map_mul] at hh
  exact Matrix.map_injective (algebraMap ℚ ℂ).injective hh

end Foundations.Spin
