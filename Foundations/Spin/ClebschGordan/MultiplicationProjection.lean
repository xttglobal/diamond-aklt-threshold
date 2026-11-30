/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.MultiplicationAdjoint

/-! # Identification of the multiplication-adjoint projection

The isometric adjoint image is exactly the
maximal physical Casimir eigenspace. Its adjoint product is therefore
the previously constructed highest-spin orthogonal projection.
-/

noncomputable section
open scoped InnerProductSpace
namespace Foundations.Spin

/-- The adjoint multiplication image is exactly the highest-spin physical image. -/
theorem spinPairMultiply_adjoint_range (n m : ℕ) :
    (spinPairMultiply n m).adjoint.range = highestSpinRange n m := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro v ⟨w, hw⟩
    rw [highestSpinRange_eq_eigenspace, Module.End.mem_eigenspace_iff]
    rw [← hw]
    exact spinPairIntertwiner_casimir_eigenvalue (spinPairMultiplyAdjointIntertwiner n m) w
  · have hinj : Function.Injective (spinPairMultiply n m).adjoint :=
      (highestSpinMultiplyIsometry n m).injective
    rw [LinearMap.finrank_range_of_inj hinj, spinSpace_finrank, highestSpinRange_finrank]

/-- The physical highest-spin projection is multiplication followed by its Hilbert adjoint. -/
theorem highestSpinProjection_multiply_adjoint (n m : ℕ) (v : SpinPair n m) :
    highestSpinProjection n m v = (spinPairMultiply n m).adjoint (spinPairMultiply n m v) := by
  apply (highestSpinRange n m).eq_starProjection_of_mem_of_inner_eq_zero
  · rw [← spinPairMultiply_adjoint_range]
    exact ⟨spinPairMultiply n m v, rfl⟩
  · intro w hw
    rw [← spinPairMultiply_adjoint_range] at hw
    obtain ⟨u, hu⟩ := hw
    rw [← hu, LinearMap.adjoint_inner_right, map_sub, spinPairMultiply_adjoint_rightInverse,
      sub_self, inner_zero_left]

/-- Exact physical matrix entries as products of normalized multiplication weights. -/
theorem highestSpinProjection_inner_weight (n m : ℕ)
    (a b : Fin (n + 1) × Fin (m + 1)) :
    inner ℂ (spinPairBasis n m a) (highestSpinProjection n m (spinPairBasis n m b)) =
      if spinPairTotalIndex n m a = spinPairTotalIndex n m b then
        (highestSpinWeight n m a : ℂ) * (highestSpinWeight n m b : ℂ) else 0 := by
  rw [highestSpinProjection_multiply_adjoint, LinearMap.adjoint_inner_right,
    spinPairMultiply_basis, spinPairMultiply_basis, inner_smul_left, inner_smul_right]
  simp [EuclideanSpace.inner_single_left, PiLp.single_apply, eq_comm]

end Foundations.Spin
