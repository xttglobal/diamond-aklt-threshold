/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.Physical
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Exact spectator-kernel coordinates for a matrix tensored with identity. -/
noncomputable section
namespace AKLT
open Matrix
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- Tensor identity leaves every spectator fiber independent. -/
theorem kronecker_identity_mulVec_fiber (A : Matrix n n ℂ) (v : (n × m) → ℂ)
    (i : n) (j : m) :
    (Matrix.kronecker A (1 : Matrix m m ℂ) *ᵥ v) (i,j) =
      (A *ᵥ (fun k => v (k,j))) i := by
  classical
  change (∑ p : n × m, A i p.1 * (if j = p.2 then (1 : ℂ) else 0) * v p) =
    ∑ k : n, A i k * v (k,j)
  simp [Fintype.sum_prod_type]

/-- The full kernel is exactly a family of pair-kernel vectors indexed by
all spectator configurations. -/
def kroneckerIdentityKernelEquiv (A : Matrix n n ℂ) :
    LinearMap.ker (Matrix.mulVecLin (Matrix.kronecker A (1 : Matrix m m ℂ))) ≃ₗ[ℂ]
      (m → LinearMap.ker (Matrix.mulVecLin A)) where
  toFun v j := ⟨fun i => v.val (i,j), by
    ext i
    have zero := congrFun v.property (i,j)
    simpa only [Matrix.mulVecLin_apply, kronecker_identity_mulVec_fiber, Pi.zero_apply] using zero⟩
  invFun v := ⟨fun p => (v p.2).val p.1, by
    ext ⟨i,j⟩
    rw [Matrix.mulVecLin_apply, kronecker_identity_mulVec_fiber]
    exact congrFun (v j).property i⟩
  left_inv v := by
    apply Subtype.ext
    funext ⟨i,j⟩
    rfl
  right_inv v := by
    funext j
    apply Subtype.ext
    rfl
  map_add' v w := by
    funext j
    apply Subtype.ext
    rfl
  map_smul' c v := by
    funext j
    apply Subtype.ext
    rfl

/-- Exact finite kernel dimension after tensor identity extension. -/
theorem kronecker_identity_finrank_kernel (A : Matrix n n ℂ) :
    Module.finrank ℂ
      (LinearMap.ker (Matrix.mulVecLin (Matrix.kronecker A (1 : Matrix m m ℂ)))) =
      Fintype.card m * Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin A)) := by
  rw [(kroneckerIdentityKernelEquiv A).finrank_eq]
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]

end AKLT
