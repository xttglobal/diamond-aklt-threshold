/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.TripleDecomposition

/-! # Head/tail splitting of finite physical tensors

The elementary tensor bases construct
an isometric head/tail equivalence. Its pure-tensor formula identifies
it with the algebraic tensor factorization.
-/

noncomputable section
open scoped TensorProduct
namespace Foundations.Spin

/-- The orthonormal elementary basis of an arbitrary finite physical tensor product. -/
def spinManyOrthonormalBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    OrthonormalBasis (SpinConfiguration n) ℂ (SpinMany n) :=
  (spinManyBasis n).toOrthonormalBasis (spinManyBasis_orthonormal n)

@[simp] theorem spinManyOrthonormalBasis_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (s : SpinConfiguration n) : spinManyOrthonormalBasis n s = spinManyBasis n s := by
  exact congrFun (Module.Basis.coe_toOrthonormalBasis (spinManyBasis n) (spinManyBasis_orthonormal n)) s

/-- The unitary factorization into the first site and the remaining finite tensor. -/
def spinManySplit {k : ℕ} (n : Fin (k + 1) → ℕ) :
    SpinMany n ≃ₗᵢ[ℂ] SpinSpace (n 0) ⊗[ℂ] SpinMany (fun i : Fin k => n i.succ) :=
  ((spinManyOrthonormalBasis n).reindex (Fin.consEquiv (fun i => Fin (n i + 1))).symm).repr.trans
    (((EuclideanSpace.basisFun (Fin (n 0 + 1)) ℂ).tensorProduct
      (spinManyOrthonormalBasis (fun i : Fin k => n i.succ))).repr.symm)

/-- Exact head/tail image of every physical basis tensor. -/
theorem spinManySplit_basis {k : ℕ} (n : Fin (k + 1) → ℕ) (s : SpinConfiguration n) :
    spinManySplit n (spinManyBasis n s) =
      EuclideanSpace.single (s 0) 1 ⊗ₜ[ℂ] spinManyBasis (fun i : Fin k => n i.succ) (fun i => s i.succ) := by
  let b := (spinManyOrthonormalBasis n).reindex (Fin.consEquiv (fun i => Fin (n i + 1))).symm
  have hb : b (s 0, fun i => s i.succ) = spinManyBasis n s := by
    dsimp only [b]
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm, spinManyOrthonormalBasis_apply]
    apply congrArg (spinManyBasis n)
    funext i
    cases i using Fin.cases <;> rfl
  rw [← hb]
  change (((EuclideanSpace.basisFun (Fin (n 0 + 1)) ℂ).tensorProduct
    (spinManyOrthonormalBasis (fun i : Fin k => n i.succ))).repr).symm
      ((b.repr) (b (s 0, fun i => s i.succ))) = _
  rw [OrthonormalBasis.repr_self, OrthonormalBasis.repr_symm_single]
  simp [OrthonormalBasis.tensorProduct_apply]

/-- The split equivalence realizes the head/tail algebraic pure tensor. -/
theorem spinManySplit_tprod {k : ℕ} (n : Fin (k + 1) → ℕ) (v : ∀ i, SpinSpace (n i)) :
    spinManySplit n (PiTensorProduct.tprod ℂ v) =
      v 0 ⊗ₜ[ℂ] (PiTensorProduct.tprod ℂ (fun i : Fin k => v i.succ) : SpinMany (fun i : Fin k => n i.succ)) := by
  let x : SpinMany n := PiTensorProduct.tprod ℂ v
  let y : SpinMany (fun i : Fin k => n i.succ) := PiTensorProduct.tprod ℂ (fun i : Fin k => v i.succ)
  change spinManySplit n x = v 0 ⊗ₜ[ℂ] y
  apply (((EuclideanSpace.basisFun (Fin (n 0 + 1)) ℂ).tensorProduct
    (spinManyOrthonormalBasis (fun i : Fin k => n i.succ))).repr).injective
  ext s
  change (((EuclideanSpace.basisFun (Fin (n 0 + 1)) ℂ).tensorProduct
    (spinManyOrthonormalBasis (fun i : Fin k => n i.succ))).repr
      ((((EuclideanSpace.basisFun (Fin (n 0 + 1)) ℂ).tensorProduct
        (spinManyOrthonormalBasis (fun i : Fin k => n i.succ))).repr).symm
          (((spinManyOrthonormalBasis n).reindex (Fin.consEquiv (fun i => Fin (n i + 1))).symm).repr
            x))) s = _
  rw [LinearIsometryEquiv.apply_symm_apply, OrthonormalBasis.repr_reindex,
    OrthonormalBasis.tensorProduct_repr_tmul_apply' (EuclideanSpace.basisFun (Fin (n 0 + 1)) ℂ)
      (spinManyOrthonormalBasis (fun i : Fin k => n i.succ)) (v 0) y s]
  change spinManyCoordinates n (PiTensorProduct.tprod ℂ v) (Fin.cons s.1 s.2) =
    spinManyCoordinates (fun i : Fin k => n i.succ) (PiTensorProduct.tprod ℂ (fun i : Fin k => v i.succ)) s.2 * v 0 s.1
  rw [spinManyCoordinates_tprod, spinManyCoordinates_tprod, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

end Foundations.Spin
