/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.CoefficientRelations
import Foundations.Spin.ClebschGordan.HighestSpinProjection

/-! # Orthogonality of the CG coefficient columns

Parseval's identity in the physical product basis
translates the constructed orthonormal CG vectors into exact coefficient
orthogonality across all admissible spins and weights.
-/

noncomputable section
namespace Foundations.Spin

/-- Exact column orthogonality of the constructed physical CG coefficient matrix. -/
theorem cgCoefficient_orthogonality (n m : ℕ) (i j : CGWeightIndex n m) :
    (∑ a : Fin (n + 1) × Fin (m + 1),
      star (cgCoefficient n m i.1 i.2 a) * cgCoefficient n m j.1 j.2 a) =
        if i = j then 1 else 0 := by
  have hi (a : Fin (n + 1) × Fin (m + 1)) :
      star (cgCoefficient n m i.1 i.2 a) =
      inner ℂ (cgPhysicalSummand n m i.1 (EuclideanSpace.single i.2 1)) (spinPairBasis n m a) :=
    inner_conj_symm (𝕜 := ℂ) (cgPhysicalSummand n m i.1 (EuclideanSpace.single i.2 1))
      (spinPairBasis n m a)
  simp only [hi]
  simp only [cgCoefficient]
  rw [(spinPairBasis n m).sum_inner_mul_inner]
  rw [← (biPolyTensorModel n m).inner_map_map]
  change inner ℂ ((biPolyTensorModel n m) ((biPolyTensorModel n m).symm
    (cgSummand n m i.1 (EuclideanSpace.single i.2 1))))
    ((biPolyTensorModel n m) ((biPolyTensorModel n m).symm
    (cgSummand n m j.1 (EuclideanSpace.single j.2 1)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  exact (orthonormal_iff_ite.mp (cgWeightVector_orthonormal n m)) i j

end Foundations.Spin
