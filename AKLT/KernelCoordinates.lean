/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.TensorKernel
import AKLT.GraphPolynomial

/-! Exact physical kernel transport through coordinate equivalences. -/
noncomputable section
namespace AKLT
open Matrix Foundations.Spin

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module ℂ M] [Module ℂ N]

/-- A conjugacy carries the kernel. -/
def kernelEquivOfConjugacy (e : M ≃ₗ[ℂ] N) (A : M →ₗ[ℂ] M) (B : N →ₗ[ℂ] N)
    (intertwines : ∀ v, B (e v) = e (A v)) :
    LinearMap.ker A ≃ₗ[ℂ] LinearMap.ker B where
  toFun v := ⟨e v.val, by
    change B (e v.val) = 0
    rw [intertwines, v.property, map_zero]⟩
  invFun v := ⟨e.symm v.val, by
    change A (e.symm v.val) = 0
    apply e.injective
    rw [map_zero, ← intertwines, LinearEquiv.apply_symm_apply, v.property]⟩
  left_inv v := by apply Subtype.ext; exact e.symm_apply_apply v.val
  right_inv v := by apply Subtype.ext; exact e.apply_symm_apply v.val
  map_add' v w := by apply Subtype.ext; exact e.map_add v.val w.val
  map_smul' c v := by apply Subtype.ext; exact e.map_smul c v.val

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The physical basis gives an exact kernel equivalence to its matrix. -/
def basisKernelEquiv (b : Module.Basis n ℂ M) (A : M →ₗ[ℂ] M) :
    LinearMap.ker A ≃ₗ[ℂ] LinearMap.ker (Matrix.mulVecLin (LinearMap.toMatrix b b A)) :=
  kernelEquivOfConjugacy b.equivFun A (Matrix.mulVecLin (LinearMap.toMatrix b b A))
    (fun v => LinearMap.toMatrix_mulVec_repr b b A v)

/-- Exact full highest-spin pair-kernel dimension in physical matrix coordinates. -/
theorem highestSpinProjectionMatrix_finrank_kernel (a b : ℕ) :
    Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (highestSpinProjectionMatrix a b))) = a * b := by
  unfold highestSpinProjectionMatrix
  rw [← (basisKernelEquiv (spinPairBasis a b).toBasis
    (highestSpinProjection a b).toLinearMap).finrank_eq]
  exact highestSpinProjection_finrank_ker a b

variable {m : Type*} [Fintype m]

/-- Full basis reindexing gives an exact kernel equivalence, including zero matrices. -/
def submatrixKernelEquiv (A : Matrix m m ℂ) (e : n ≃ m) :
    LinearMap.ker (Matrix.mulVecLin (A.submatrix e e)) ≃ₗ[ℂ]
      LinearMap.ker (Matrix.mulVecLin A) :=
  kernelEquivOfConjugacy (LinearEquiv.funCongrLeft ℂ ℂ e.symm)
    (Matrix.mulVecLin (A.submatrix e e)) (Matrix.mulVecLin A) (by
      intro v
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.submatrix_mulVec_equiv]
      ext i
      simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
        Function.comp_apply, Equiv.apply_symm_apply]
      rfl)

omit [DecidableEq n] in
theorem submatrix_equiv_finrank_kernel (A : Matrix m m ℂ) (e : n ≃ m) :
    Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (A.submatrix e e))) =
      Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin A)) :=
  (submatrixKernelEquiv A e).finrank_eq

end AKLT
