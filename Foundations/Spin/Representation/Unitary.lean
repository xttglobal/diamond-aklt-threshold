/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.TensorPolynomial

/-! # Unitarity of the physical polynomial spin representation

The normalized symmetric tensor basis covers the
permutation-fixed subspace. Polynomial multiplication identifies
this subspace isometrically with the homogeneous polynomial model and
intertwines the tensor-power and polynomial actions.
-/

noncomputable section
open Module WithLp
open scoped InnerProductSpace
namespace Foundations.Spin

theorem symmetricWeightBasis_coe (n : ℕ) (k : Fin (n + 1)) :
    (symmetricWeightBasis n k : SpinTensor n) = symmetricTensor n k := by
  simp [symmetricWeightBasis, OrthonormalBasis.coe_mk]

/-- The isometry from symmetric tensors to normalized homogeneous polynomials. -/
def tensorPolynomialIsometry (n : ℕ) : symmetricTensors n ≃ₗᵢ[ℂ] PolySpin n :=
  (symmetricWeightBasis n).repr.trans (polynomialModel n)

/-- The constructed isometry is precisely the polynomial multiplication map. -/
theorem tensorPolynomialIsometry_apply (n : ℕ) (v : symmetricTensors n) :
    tensorPolynomialIsometry n v = tensorPolynomialMap n v.val := by
  have he : (tensorPolynomialIsometry n).toLinearEquiv.toLinearMap =
      (tensorPolynomialMap n).comp (symmetricTensors n).subtype := by
    apply (symmetricWeightBasis n).toBasis.ext
    intro k
    change polynomialModel n ((symmetricWeightBasis n).repr (symmetricWeightBasis n k)) =
      tensorPolynomialMap n (symmetricWeightBasis n k : SpinTensor n)
    rw [OrthonormalBasis.repr_self, polynomialModel_single, symmetricWeightBasis_coe,
      tensorPolynomialMap_symmetricTensor]
  exact LinearMap.congr_fun he v

theorem spinTensorPerm_action (n : ℕ) (σ : Equiv.Perm (Fin n))
    (g : Matrix (Fin 2) (Fin 2) ℂ) (v : SpinTensor n) :
    spinTensorPerm n σ (spinTensorAction n g v) = spinTensorAction n g (spinTensorPerm n σ v) := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [map_smul, spinTensorAction_tprod, spinTensorPerm, PiTensorProduct.reindex_tprod]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The full permutation-fixed subspace is invariant under the tensor action. -/
theorem spinTensorAction_mem_symmetric (n : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ)
    {v : SpinTensor n} (hv : v ∈ symmetricTensors n) :
    spinTensorAction n g v ∈ symmetricTensors n := by
  intro σ
  rw [spinTensorPerm_action, hv σ]

/-- Polynomial SU(2) unitarity follows from its symmetric-tensor realization. -/
theorem polySpinRep_inner (n : ℕ) (g : SU2) (v w : PolySpin n) :
    inner ℂ (polySpinRep n g v) (polySpinRep n g w) = inner ℂ v w := by
  obtain ⟨x, rfl⟩ := (tensorPolynomialIsometry n).surjective v
  obtain ⟨y, rfl⟩ := (tensorPolynomialIsometry n).surjective w
  have ht (x : symmetricTensors n) : polySpinRep n g (tensorPolynomialIsometry n x) =
      tensorPolynomialIsometry n ⟨spinTensorAction n g.val x.val,
        spinTensorAction_mem_symmetric n g.val x.property⟩ := by
    rw [tensorPolynomialIsometry_apply, tensorPolynomialIsometry_apply]
    exact (tensorPolynomialMap_intertwines n g.val x.val).symm
  rw [ht, ht, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]
  exact spinTensorAction_inner n g x.val y.val

/-- The physical spin action preserves the normalized Hilbert inner product. -/
theorem spinRep_inner (n : ℕ) (g : SU2) (v w : SpinSpace n) :
    inner ℂ (spinRep n g v) (spinRep n g w) = inner ℂ v w := by
  rw [← (polynomialModel n).inner_map_map, polynomialModel_intertwines, polynomialModel_intertwines,
    polySpinRep_inner, (polynomialModel n).inner_map_map]

/-- Every group element acts unitarily on the physical spin Hilbert space. -/
theorem spinRep_unitary (n : ℕ) (g : SU2) : Isometry (spinRep n g) :=
  (spinRep n g).isometryOfInner (spinRep_inner n g) |>.isometry

end Foundations.Spin
