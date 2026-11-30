/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.Vandermonde

/-! # The Hilbert adjoint of homogeneous multiplication

Its coefficient formula is obtained from the
multiplication map and the physical inner products. Vandermonde
proves that the adjoint is an isometric highest-spin inclusion.
-/

noncomputable section
namespace Foundations.Spin

/-- Tensor-product inner-product preservation. -/
theorem spinPairRep_inner (n m : ℕ) (g : SU2) (v w : SpinPair n m) :
    inner ℂ (spinPairRep n m g v) (spinPairRep n m g w) = inner ℂ v w := by
  rw [← (biPolyTensorModel n m).inner_map_map, biPolyTensorModel_intertwines,
    biPolyTensorModel_intertwines, biPolySpinRep_inner, (biPolyTensorModel n m).inner_map_map]

/-- Homogeneous multiplication as a group intertwiner. -/
def spinPairMultiplyIntertwiner (n m : ℕ) :
    Representation.IntertwiningMap (spinPairRep n m) (spinRep (n + m)) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap (spinPairRep n m) (spinRep (n + m))
    (spinPairMultiply n m) (spinPairMultiply_intertwines n m)

/-- The Hilbert adjoint is a physical-to-tensor group intertwiner. -/
def spinPairMultiplyAdjointIntertwiner (n m : ℕ) :
    Representation.IntertwiningMap (spinRep (n + m)) (spinPairRep n m) :=
  unitaryAdjointIntertwiner (spinPairRep n m) (spinRep (n + m)) (spinPairRep_inner n m)
    (spinRep_inner (n + m)) (spinPairMultiplyIntertwiner n m)

/-- Exact physical product-basis coefficient of the adjoint multiplication map. -/
theorem spinPairMultiply_adjoint_coefficient (n m : ℕ) (k : Fin (n + m + 1))
    (a : Fin (n + 1) × Fin (m + 1)) :
    inner ℂ (spinPairBasis n m a) ((spinPairMultiply n m).adjoint (EuclideanSpace.single k 1)) =
      if spinPairTotalIndex n m a = k then (highestSpinWeight n m a : ℂ) else 0 := by
  rw [LinearMap.adjoint_inner_right, spinPairMultiply_basis, inner_smul_left]
  simp [EuclideanSpace.inner_single_left, PiLp.single_apply, eq_comm]

/-- The adjoint multiplication columns are orthonormal by Vandermonde. -/
theorem spinPairMultiply_adjoint_orthonormal (n m : ℕ) :
    Orthonormal ℂ (fun k : Fin (n + m + 1) => (spinPairMultiply n m).adjoint (EuclideanSpace.single k 1)) := by
  rw [orthonormal_iff_ite]
  intro k l
  rw [← (spinPairBasis n m).sum_inner_mul_inner]
  have hi (a : Fin (n + 1) × Fin (m + 1)) :
      inner ℂ ((spinPairMultiply n m).adjoint (EuclideanSpace.single k 1)) (spinPairBasis n m a) =
        if spinPairTotalIndex n m a = k then (highestSpinWeight n m a : ℂ) else 0 := by
    have hh := inner_conj_symm (𝕜 := ℂ)
      ((spinPairMultiply n m).adjoint (EuclideanSpace.single k 1)) (spinPairBasis n m a)
    rw [spinPairMultiply_adjoint_coefficient] at hh
    rw [← hh]
    split_ifs <;> simp
  simp only [hi, spinPairMultiply_adjoint_coefficient]
  by_cases h : k = l
  · subst l
    rw [if_pos rfl]
    have hn := congrArg (fun x : ℝ => (x : ℂ)) (highestSpinWeight_normalized n m k)
    push_cast at hn
    convert hn using 1
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp [pow_two]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro a _
    by_cases hk : spinPairTotalIndex n m a = k
    · have hl : spinPairTotalIndex n m a ≠ l := by intro hl; exact h (hk.symm.trans hl)
      rw [if_pos hk, if_neg hl, mul_zero]
    · simp [hk]

/-- The adjoint homogeneous multiplication is an isometric highest-spin inclusion. -/
def highestSpinMultiplyIsometry (n m : ℕ) : SpinSpace (n + m) →ₗᵢ[ℂ] SpinPair n m :=
  (spinPairMultiply n m).adjoint.isometryOfOrthonormal
    (v := (EuclideanSpace.basisFun (Fin (n + m + 1)) ℂ).toBasis)
    (EuclideanSpace.basisFun (Fin (n + m + 1)) ℂ).orthonormal
    (by simpa only [Function.comp_def, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply] using spinPairMultiply_adjoint_orthonormal n m)

/-- The homogeneous multiplication is a coisometry. -/
theorem spinPairMultiply_adjoint_rightInverse (n m : ℕ) (v : SpinSpace (n + m)) :
    spinPairMultiply n m ((spinPairMultiply n m).adjoint v) = v := by
  apply ext_inner_left ℂ
  intro w
  rw [← LinearMap.adjoint_inner_left]
  exact (highestSpinMultiplyIsometry n m).inner_map_map w v

end Foundations.Spin
