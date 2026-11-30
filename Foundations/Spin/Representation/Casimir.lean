/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.PhysicalOperators

/-! # Physical spin Casimir

The quadratic identity follows from the
polynomial ladder operators in the normalized Hilbert basis.
-/

noncomputable section
namespace Foundations.Spin

/-- Continuous operators on the spin space are determined by the physical basis. -/
theorem spinOperator_ext {n : ℕ} {A B : SpinSpace n →L[ℂ] SpinSpace n}
    (h : ∀ k, A (EuclideanSpace.single k 1) = B (EuclideanSpace.single k 1)) : A = B := by
  apply ContinuousLinearMap.coe_injective
  exact (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.ext
    (by intro k; simpa only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe] using h k)

/-- Lowering then raising, including the bottom endpoint. -/
theorem Jplus_Jminus_single (n : ℕ) (k : Fin (n + 1)) :
    Jplus n (Jminus n (EuclideanSpace.single k 1)) =
      (((k.val + 1 : ℕ) : ℂ) * ((n - k.val : ℕ) : ℂ)) • EuclideanSpace.single k 1 := by
  by_cases hk : k.val = n
  · simp [Jminus_single_last n k hk, hk]
  · let l : Fin (n + 1) := ⟨k.val + 1, by have hh := k.isLt; omega⟩
    have hl : k.val + 1 = l.val := rfl
    rw [Jminus_single k l hl, map_smul, Jplus_single k l hl, smul_smul]
    congr 1
    have hh := spinLadderCoefficient_sq n k
    exact_mod_cast (by simpa only [pow_two, Nat.cast_mul] using hh)

/-- Raising then lowering, including the top endpoint. -/
theorem Jminus_Jplus_single (n : ℕ) (k : Fin (n + 1)) :
    Jminus n (Jplus n (EuclideanSpace.single k 1)) =
      ((k.val : ℂ) * ((n - k.val + 1 : ℕ) : ℂ)) • EuclideanSpace.single k 1 := by
  by_cases hk : k.val = 0
  · simp [Jplus_single_zero n k hk, hk]
  · let l : Fin (n + 1) := ⟨k.val - 1, by omega⟩
    have hl : l.val + 1 = k.val := by dsimp [l]; omega
    rw [Jplus_single l k hl, map_smul, Jminus_single l k hl, smul_smul]
    congr 1
    have hh := spinLadderCoefficient_sq n l
    have hn : n - l.val = n - k.val + 1 := by have hh := k.isLt; dsimp [l]; omega
    rw [hl, hn] at hh
    exact_mod_cast (by simpa only [pow_two, Nat.cast_mul] using hh)

/-- The physical quadratic Casimir operator. -/
def Jsq (n : ℕ) : SpinSpace n →L[ℂ] SpinSpace n :=
  (Jz n).comp (Jz n) + (1 / 2 : ℂ) •
    ((Jplus n).comp (Jminus n) + (Jminus n).comp (Jplus n))

/-- Every physical weight has the spin-j Casimir eigenvalue j(j+1). -/
theorem Jsq_single (n : ℕ) (k : Fin (n + 1)) :
    Jsq n (EuclideanSpace.single k 1) =
      ((n : ℂ) / 2 * ((n : ℂ) / 2 + 1)) • EuclideanSpace.single k 1 := by
  simp only [Jsq, add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, Jz_single, map_smul, Jplus_Jminus_single,
    Jminus_Jplus_single, smul_smul]
  rw [← add_smul, smul_smul, ← add_smul]
  congr 1
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_sub (Nat.le_of_lt_succ k.isLt)]
  ring

/-- The exact physical Casimir identity, also valid at spin zero. -/
theorem Jsq_eq (n : ℕ) :
    Jsq n = ((n : ℂ) / 2 * ((n : ℂ) / 2 + 1)) • ContinuousLinearMap.id ℂ (SpinSpace n) := by
  apply spinOperator_ext
  intro k
  exact Jsq_single n k

/-- The physical raising/lowering commutator. -/
theorem Jplus_Jminus_commutator (n : ℕ) :
    (Jplus n).comp (Jminus n) - (Jminus n).comp (Jplus n) = (2 : ℂ) • Jz n := by
  apply spinOperator_ext
  intro k
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    smul_apply, Jplus_Jminus_single, Jminus_Jplus_single,
    Jz_single, smul_smul, ← sub_smul]
  congr 1
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_sub (Nat.le_of_lt_succ k.isLt)]
  ring

end Foundations.Spin
