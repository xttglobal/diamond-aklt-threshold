/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.WeightExtraction

/-! # Irreducibility of the constructed physical spin representation

Differentiation proves ladder stability of every
group-invariant complex subspace. A spectral polynomial extracts
a nonzero basis vector, and the positive ladder steps generate them all.
-/

noncomputable section
namespace Foundations.Spin

/-- Every interior ladder coefficient is strictly positive. -/
theorem spinLadderCoefficient_pos {n : ℕ} (k l : Fin (n + 1)) (h : k.val + 1 = l.val) :
    0 < spinLadderCoefficient n k := by
  apply Real.sqrt_pos.mpr
  apply mul_pos
  · exact_mod_cast Nat.succ_pos k.val
  · have hh : 0 < n - k.val := by have hl := l.isLt; omega
    exact_mod_cast hh

/-- Adjacent physical basis vectors belong to exactly the same invariant subspaces. -/
theorem spinSubrepresentation_adjacent_iff {n : ℕ} (S : Subrepresentation (spinRep n))
    (k l : Fin (n + 1)) (h : k.val + 1 = l.val) :
    EuclideanSpace.single k 1 ∈ S ↔ EuclideanSpace.single l 1 ∈ S := by
  have hc : (spinLadderCoefficient n k : ℂ) ≠ 0 := by
    exact_mod_cast (spinLadderCoefficient_pos k l h).ne'
  constructor
  · intro hk
    have hh := spinSubrepresentation_Jminus_mem S hk
    rw [Jminus_single k l h] at hh
    exact (S.toSubmodule.smul_mem_iff hc).mp hh
  · intro hl
    have hh := spinSubrepresentation_Jplus_mem S hl
    rw [Jplus_single k l h] at hh
    exact (S.toSubmodule.smul_mem_iff hc).mp hh

/-- All physical basis vectors belong to exactly the same invariant subspaces. -/
theorem spinSubrepresentation_basis_iff {n : ℕ} (S : Subrepresentation (spinRep n))
    (k : Fin (n + 1)) :
    EuclideanSpace.single k 1 ∈ S ↔ EuclideanSpace.single (0 : Fin (n + 1)) 1 ∈ S := by
  induction k using Fin.induction with
  | zero => rfl
  | succ k hk =>
    exact (spinSubrepresentation_adjacent_iff S k.castSucc k.succ rfl).symm.trans hk

/-- Every invariant subspace is zero or the entire physical spin space. -/
theorem spinSubrepresentation_eq_bot_or_top {n : ℕ} (S : Subrepresentation (spinRep n)) :
    S = ⊥ ∨ S = ⊤ := by
  by_cases hS : S = ⊥
  · exact Or.inl hS
  right
  have hs : S.toSubmodule ≠ ⊥ := by
    intro hh
    exact hS (Subrepresentation.toSubmodule_injective hh)
  obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
  have hc : ∃ k, v k ≠ 0 := by
    by_contra hh
    apply hn
    ext k
    simpa using not_exists.mp hh k
  obtain ⟨k, hk⟩ := hc
  have he := spinSubrepresentation_single_mem S hv k hk
  have hall (l : Fin (n + 1)) : EuclideanSpace.single l 1 ∈ S :=
    (spinSubrepresentation_basis_iff S l).mpr ((spinSubrepresentation_basis_iff S k).mp he)
  apply Subrepresentation.toSubmodule_injective
  apply top_unique
  intro w _
  rw [← (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.sum_repr w]
  apply S.toSubmodule.sum_mem
  intro l _
  apply S.toSubmodule.smul_mem
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  exact hall l

/-- The continuous unitary SU(2) spin representation is irreducible for every n. -/
theorem spinRep_irreducible (n : ℕ) : Representation.IsIrreducible (spinRep n) where
  exists_pair_ne := by
    refine ⟨⊥, ⊤, ?_⟩
    intro h
    have hh : EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℂ) ∈
        (⊥ : Subrepresentation (spinRep n)) := by rw [h]; trivial
    change EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℂ) ∈
      (⊥ : Submodule ℂ (SpinSpace n)) at hh
    simpa using hh
  eq_bot_or_eq_top := spinSubrepresentation_eq_bot_or_top

end Foundations.Spin
