/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.BidegreeHilbert

/-! # Tensor-product action and its bidegree realization

The tensor realization is proved on every pure
tensor, and substitution intertwines the diagonal tensor action.
Unitarity follows from the constructed unitary factor representations.
-/

noncomputable section
open Module
open scoped TensorProduct
namespace Foundations.Spin

theorem biPolyTensorModel_tmul_basis (n m : ℕ) (k : Fin (n + 1)) (l : Fin (m + 1)) :
    (biPolyTensorModel n m (EuclideanSpace.single k 1 ⊗ₜ[ℂ] EuclideanSpace.single l 1) :
      MvPolynomial SpinBiVariable ℂ) =
      spinBiFactor 0 (polynomialModel n (EuclideanSpace.single k 1)) *
        spinBiFactor 1 (polynomialModel m (EuclideanSpace.single l 1)) := by
  rw [← spinPairBasis_apply n m (k, l), biPolyTensorModel_basis,
    biPolySpinNormalizedBasis_factor, polynomialModel_single, polynomialModel_single]

/-- The tensor isometry is multiplication of the two independent polynomial factors. -/
theorem biPolyTensorModel_tmul (n m : ℕ) (v : SpinSpace n) (w : SpinSpace m) :
    (biPolyTensorModel n m (v ⊗ₜ[ℂ] w) : MvPolynomial SpinBiVariable ℂ) =
      spinBiFactor 0 (polynomialModel n v) * spinBiFactor 1 (polynomialModel m w) := by
  rw [← (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.sum_repr v,
    ← (EuclideanSpace.basisFun (Fin (m + 1)) ℂ).toBasis.sum_repr w]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul,
    TensorProduct.tmul_smul, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    biPolyTensorModel_tmul_basis, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, smul_smul]

/-- Inclusion of each polynomial factor intertwines its substitution action. -/
theorem spinBiFactor_intertwines (g : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 2) :
    (spinBiPolynomialAction g).comp (spinBiFactor s) = (spinBiFactor s).comp (spinPolynomialAction g) := by
  ext1 i
  simp [spinPolynomialAction_X]

/-- The tensor-product representation of the two physical spins. -/
def spinPairRep (n m : ℕ) : Representation ℂ SU2 (SpinPair n m) :=
  Representation.tprod (spinRep n) (spinRep m)

/-- The polynomial tensor realization intertwines the group actions. -/
theorem biPolyTensorModel_intertwines (n m : ℕ) (g : SU2) (v : SpinPair n m) :
    biPolyTensorModel n m (spinPairRep n m g v) =
      biPolySpinRep n m g (biPolyTensorModel n m v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul v w =>
    apply Subtype.ext
    change (biPolyTensorModel n m (spinRep n g v ⊗ₜ[ℂ] spinRep m g w) :
      MvPolynomial SpinBiVariable ℂ) = spinBiPolynomialAction g.val (biPolyTensorModel n m (v ⊗ₜ[ℂ] w))
    rw [biPolyTensorModel_tmul, biPolyTensorModel_tmul, polynomialModel_intertwines,
      polynomialModel_intertwines, map_mul]
    have hf (s : Fin 2) (p : MvPolynomial (Fin 2) ℂ) :=
      congrArg (fun f : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial SpinBiVariable ℂ => f p)
        (spinBiFactor_intertwines g.val s)
    exact congrArg₂ (· * ·) (hf 0 _).symm (hf 1 _).symm
  | add v w hv hw => simp only [map_add, hv, hw]

/-- Tensor-product unitarity is inherited from the unitary physical factor actions. -/
theorem spinPairRep_unitary (n m : ℕ) (g : SU2) : Isometry (spinPairRep n m g) := by
  let f : SpinSpace n →ₗᵢ[ℂ] SpinSpace n :=
    { toLinearMap := spinRep n g, norm_map' := (spinRep_unitary n g).norm_map_of_map_zero (map_zero _) }
  let h : SpinSpace m →ₗᵢ[ℂ] SpinSpace m :=
    { toLinearMap := spinRep m g, norm_map' := (spinRep_unitary m g).norm_map_of_map_zero (map_zero _) }
  exact (TensorProduct.mapIsometry f h).isometry

/-- The bidegree representation preserves its constructed Hilbert metric. -/
theorem biPolySpinRep_unitary (n m : ℕ) (g : SU2) : Isometry (biPolySpinRep n m g) := by
  have he : (biPolySpinRep n m g : BiPolySpin n m → BiPolySpin n m) =
      fun p => biPolyTensorModel n m (spinPairRep n m g ((biPolyTensorModel n m).symm p)) := by
    funext p
    rw [biPolyTensorModel_intertwines, LinearIsometryEquiv.apply_symm_apply]
  rw [he]
  exact (biPolyTensorModel n m).isometry.comp
    ((spinPairRep_unitary n m g).comp (biPolyTensorModel n m).symm.isometry)

end Foundations.Spin
