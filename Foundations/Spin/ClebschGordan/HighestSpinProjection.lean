/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.CasimirDiagonal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! # The physical highest-spin orthogonal projection

The projection is defined onto the image
of the r=0 constructed CG summand. Its action removes exactly the other
orthogonal physical summands.
-/

noncomputable section
open scoped InnerProductSpace
namespace Foundations.Spin

/-- The maximal-spin subspace in the physical tensor product. -/
def highestSpinRange (n m : ℕ) : Submodule ℂ (SpinPair n m) :=
  (cgPhysicalSummand n m 0).toLinearMap.range

/-- The orthogonal projection onto the r=0 CG image. -/
def highestSpinProjection (n m : ℕ) : SpinPair n m →L[ℂ] SpinPair n m :=
  (highestSpinRange n m).starProjection

/-- The physical highest-spin projection is a self-adjoint idempotent. -/
theorem highestSpinProjection_isStarProjection (n m : ℕ) :
    IsStarProjection (highestSpinProjection n m) := isStarProjection_starProjection

/-- Its range is precisely the constructed highest-spin image. -/
theorem highestSpinProjection_range (n m : ℕ) :
    (highestSpinProjection n m).range = highestSpinRange n m := Submodule.range_starProjection _

/-- Orthogonality of distinct physical summands. -/
theorem cgPhysicalSummand_orthogonal (n m : ℕ) (r s : CGIndex n m) (h : r ≠ s)
    (v : SpinSpace (cgDegree n m r)) (w : SpinSpace (cgDegree n m s)) :
    inner ℂ (cgPhysicalSummand n m r v) (cgPhysicalSummand n m s w) = 0 := by
  rw [← (biPolyTensorModel n m).inner_map_map]
  change inner ℂ ((biPolyTensorModel n m) ((biPolyTensorModel n m).symm (cgSummand n m r v)))
    ((biPolyTensorModel n m) ((biPolyTensorModel n m).symm (cgSummand n m s w))) = 0
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  exact cgSummand_orthogonal n m r s h v w

/-- The physical projection retains exactly the highest-spin summand. -/
theorem highestSpinProjection_summand (n m : ℕ) (r : CGIndex n m)
    (v : SpinSpace (cgDegree n m r)) :
    highestSpinProjection n m (cgPhysicalSummand n m r v) =
      if r = 0 then cgPhysicalSummand n m r v else 0 := by
  by_cases h : r = 0
  · subst r
    rw [if_pos rfl]
    exact (highestSpinRange n m).starProjection_eq_self_iff.mpr ⟨v, rfl⟩
  · rw [if_neg h]
    apply (highestSpinRange n m).starProjection_apply_eq_zero_iff.mpr
    apply ((highestSpinRange n m).mem_orthogonal' _).mpr
    intro w hw
    obtain ⟨u, rfl⟩ := hw
    exact cgPhysicalSummand_orthogonal n m r 0 h v u

/-- Every physical tensor vector is the sum of its normalized summand coordinates. -/
theorem cgPhysicalSummand_sum (n m : ℕ) (v : SpinPair n m) :
    (∑ r : CGIndex n m, cgPhysicalSummand n m r (clebschGordan n m v r)) = v := by
  have hh := congrArg (clebschGordan n m).symm (cgDirectSum_sum_single n m (clebschGordan n m v))
  simpa only [map_sum, clebschGordan_symm_single, LinearIsometryEquiv.symm_apply_apply] using hh

/-- Exact coordinate formula for the physical highest-spin orthogonal projection. -/
theorem highestSpinProjection_apply (n m : ℕ) (v : SpinPair n m) :
    highestSpinProjection n m v = cgPhysicalSummand n m 0 (clebschGordan n m v 0) := by
  conv_lhs => rw [← cgPhysicalSummand_sum n m v]
  simp only [map_sum, highestSpinProjection_summand]
  simp

end Foundations.Spin
