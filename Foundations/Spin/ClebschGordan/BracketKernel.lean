/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.CasimirAdjoint

/-! # Bracket image and the physical highest-spin kernel

In positive bidegrees, the invariant injective
bracket map has exactly the lower-spin image. Orthogonality follows from
group intertwiners; dimensions give equality with the physical
projection kernel.
-/

noncomputable section
open scoped InnerProductSpace
namespace Foundations.Spin

/-- Multiplication by the bracket followed by physical Hilbert coordinates. -/
def physicalBracketMultiply (n m : ℕ) : BiPolySpin n m →ₗ[ℂ] SpinPair (n + 1) (m + 1) :=
  (biPolyTensorModel (n + 1) (m + 1)).symm.toLinearMap.comp (spinBracketMultiply n m 1)

/-- The physical bracket map is injective. -/
theorem physicalBracketMultiply_injective (n m : ℕ) : Function.Injective (physicalBracketMultiply n m) :=
  (biPolyTensorModel (n + 1) (m + 1)).symm.injective.comp (spinBracketMultiply_injective n m 1)

/-- Polynomial coordinates of the physical bracket map. -/
theorem physicalBracketMultiply_model (n m : ℕ) (v : BiPolySpin n m) :
    biPolyTensorModel (n + 1) (m + 1) (physicalBracketMultiply n m v) = spinBracketMultiply n m 1 v := by
  exact (biPolyTensorModel (n + 1) (m + 1)).apply_symm_apply _

/-- Each lower-degree source spin remains a group intertwiner after bracket multiplication. -/
def bracketSummandIntertwiner (n m : ℕ) (r : CGIndex n m) :
    Representation.IntertwiningMap (spinRep (cgDegree n m r)) (biPolySpinRep (n + 1) (m + 1)) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap (spinRep (cgDegree n m r))
    (biPolySpinRep (n + 1) (m + 1)) ((spinBracketMultiply n m 1).comp (cgSummand n m r).toLinearMap)
    (by
      intro g v
      change spinBracketMultiply n m 1 (cgSummand n m r (spinRep _ g v)) = _
      rw [cgSummand_intertwines, spinBracketMultiply_intertwines]
      rfl)

/-- Bracket multiplication produces a spin type orthogonal to the highest-spin image. -/
theorem bracketSummand_orthogonal_highest (n m : ℕ) (r : CGIndex n m)
    (v : SpinSpace (cgDegree n m r)) (w : SpinSpace (cgDegree (n + 1) (m + 1) 0)) :
    inner ℂ (spinBracketMultiply n m 1 (cgSummand n m r v))
      (cgSummand (n + 1) (m + 1) 0 w) = 0 := by
  have hne : cgDegree n m r ≠ cgDegree (n + 1) (m + 1) 0 := by
    rw [cgDegree_zero]
    dsimp [cgDegree]
    omega
  exact spinIntertwiner_inner_eq_zero hne (biPolySpinRep (n + 1) (m + 1))
    (biPolySpinRep_inner (n + 1) (m + 1)) (bracketSummandIntertwiner n m r)
    (cgSummandIntertwiner (n + 1) (m + 1) 0) v w

/-- Reconstruction in bidegree coordinates. -/
theorem cgSummand_sum (n m : ℕ) (v : BiPolySpin n m) :
    (∑ r : CGIndex n m, cgSummand n m r (cgPolynomialDecomposition n m v r)) = v := by
  have hh := congrArg (cgPolynomialDecomposition n m).symm
    (cgDirectSum_sum_single n m (cgPolynomialDecomposition n m v))
  simpa only [map_sum, cgPolynomialDecomposition_symm_single,
    LinearIsometryEquiv.symm_apply_apply] using hh

/-- Every physical bracket vector lies in the highest-spin projection kernel. -/
theorem physicalBracketMultiply_mem_ker (n m : ℕ) (v : BiPolySpin n m) :
    physicalBracketMultiply n m v ∈ (highestSpinProjection (n + 1) (m + 1)).ker := by
  apply ((highestSpinRange (n + 1) (m + 1)).starProjection_apply_eq_zero_iff).mpr
  apply ((highestSpinRange (n + 1) (m + 1)).mem_orthogonal' _).mpr
  intro w hw
  obtain ⟨u, hu⟩ := hw
  change cgPhysicalSummand (n + 1) (m + 1) 0 u = w at hu
  rw [← hu, ← (biPolyTensorModel (n + 1) (m + 1)).inner_map_map,
    physicalBracketMultiply_model]
  change inner ℂ (spinBracketMultiply n m 1 v)
    ((biPolyTensorModel (n + 1) (m + 1))
      ((biPolyTensorModel (n + 1) (m + 1)).symm (cgSummand (n + 1) (m + 1) 0 u))) = 0
  rw [LinearIsometryEquiv.apply_symm_apply, ← cgSummand_sum n m v, map_sum, sum_inner]
  apply Finset.sum_eq_zero
  intro r _
  exact bracketSummand_orthogonal_highest n m r _ u

/-- Exact dimension of the maximal-spin image. -/
theorem highestSpinRange_finrank (n m : ℕ) : Module.finrank ℂ (highestSpinRange n m) = n + m + 1 := by
  rw [highestSpinRange, LinearMap.finrank_range_of_inj (cgPhysicalSummand n m 0).injective,
    spinSpace_finrank, cgDegree_zero]

/-- Exact physical dimension of the highest-spin projection kernel. -/
theorem highestSpinProjection_finrank_ker (n m : ℕ) :
    Module.finrank ℂ (highestSpinProjection n m).ker = n * m := by
  have hh := (highestSpinProjection n m).toLinearMap.finrank_range_add_finrank_ker
  change Module.finrank ℂ (highestSpinProjection n m).range +
    Module.finrank ℂ (highestSpinProjection n m).ker = Module.finrank ℂ (SpinPair n m) at hh
  rw [highestSpinProjection_range, highestSpinRange_finrank,
    (biPolyTensorModel n m).toLinearEquiv.finrank_eq, biPolySpin_finrank] at hh
  nlinarith

/-- In every positive bidegree, the physical highest-spin kernel is exactly the bracket image. -/
theorem highestSpinProjection_ker_eq_bracket (n m : ℕ) :
    (highestSpinProjection (n + 1) (m + 1)).ker = (physicalBracketMultiply n m).range := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro v ⟨u, rfl⟩
    exact physicalBracketMultiply_mem_ker n m u
  · rw [LinearMap.finrank_range_of_inj (physicalBracketMultiply_injective n m),
      biPolySpin_finrank, highestSpinProjection_finrank_ker]

/-- A zero-degree left factor has no bracket kernel. -/
theorem highestSpinProjection_ker_zero_left (m : ℕ) : (highestSpinProjection 0 m).ker = ⊥ := by
  apply Submodule.finrank_eq_zero.mp
  rw [highestSpinProjection_finrank_ker, zero_mul]

/-- A zero-degree right factor has no bracket kernel. -/
theorem highestSpinProjection_ker_zero_right (n : ℕ) : (highestSpinProjection n 0).ker = ⊥ := by
  apply Submodule.finrank_eq_zero.mp
  rw [highestSpinProjection_finrank_ker, mul_zero]

end Foundations.Spin
