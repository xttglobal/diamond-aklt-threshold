/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.TensorPower
import Mathlib.Data.Finset.Powerset

/-! # Weight multiplicities of elementary two-letter tensors

A word records which tensor factors contain the
second coordinate vector. Words of weight k are in bijection with the
k-element subsets, giving the exact binomial normalization also at n=0.
-/

noncomputable section
namespace Foundations.Spin

/-- Binary words and subsets of the tensor positions are canonically equivalent. -/
def spinWordSubset (n : ℕ) : (Fin n → Fin 2) ≃ Finset (Fin n) where
  toFun s := Finset.univ.filter fun i => s i = 1
  invFun S i := if i ∈ S then 1 else 0
  left_inv s := by
    funext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hi
    · exact hi.symm
    · have hs := (s i).isLt
      apply Fin.ext
      simp only [Fin.val_zero]
      have hh : (s i).val ≠ 1 := fun h => hi (Fin.ext h)
      omega
  right_inv S := by ext i; simp

/-- The number of second-coordinate factors in an elementary tensor. -/
def spinWordWeight (n : ℕ) (s : Fin n → Fin 2) : ℕ := (spinWordSubset n s).card

theorem spinWordWeight_le (n : ℕ) (s : Fin n → Fin 2) : spinWordWeight n s ≤ n := by
  simpa [spinWordWeight] using Finset.card_le_card (Finset.subset_univ (spinWordSubset n s))

/-- The exact multiplicity of each tensor weight, in every degree. -/
theorem spinWordWeight_card (n k : ℕ) :
    (Finset.univ.filter fun s : Fin n → Fin 2 => spinWordWeight n s = k).card = n.choose k := by
  classical
  calc
    _ = (Finset.univ.powersetCard k : Finset (Finset (Fin n))).card := ?_
    _ = _ := by simp
  apply Finset.card_bij (fun s _ => spinWordSubset n s)
  · intro s hs
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hs).2⟩
  · intro s hs t ht h
    exact (spinWordSubset n).injective h
  · intro S hS
    refine ⟨(spinWordSubset n).symm S, ?_, (spinWordSubset n).apply_symm_apply S⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, spinWordWeight,
      Equiv.apply_symm_apply]
    exact (Finset.mem_powersetCard.mp hS).2

theorem spinWordWeight_comp_perm (n : ℕ) (s : Fin n → Fin 2) (σ : Equiv.Perm (Fin n)) :
    spinWordWeight n (s ∘ σ) = spinWordWeight n s := by
  let e : {i : Fin n // s (σ i) = 1} ≃ {i : Fin n // s i = 1} :=
    Equiv.subtypeEquiv σ (fun _ => Iff.rfl)
  have hh := Fintype.card_congr e
  simpa [Fintype.card_subtype, spinWordWeight, spinWordSubset] using hh

/-- Equal-weight elementary tensors are related by a permutation of tensor positions. -/
theorem spinWordWeight_eq_iff_perm (n : ℕ) (s t : Fin n → Fin 2) :
    spinWordWeight n s = spinWordWeight n t ↔ ∃ σ : Equiv.Perm (Fin n), t ∘ σ = s := by
  classical
  constructor
  · intro h
    have hc : Fintype.card {i : Fin n // s i = 1} = Fintype.card {i : Fin n // t i = 1} := by
      simpa [Fintype.card_subtype, spinWordWeight, spinWordSubset] using h
    let e := Fintype.equivOfCardEq hc
    refine ⟨e.extendSubtype, ?_⟩
    funext i
    by_cases hi : s i = 1
    · exact (e.extendSubtype_mem i hi).trans hi.symm
    · have ht := e.extendSubtype_not_mem i hi
      change t (e.extendSubtype i) = s i
      apply Fin.ext
      have hslt := (s i).isLt
      have htlt := (t (e.extendSubtype i)).isLt
      have hsne : (s i).val ≠ 1 := fun hh => hi (Fin.ext hh)
      have htne : (t (e.extendSubtype i)).val ≠ 1 := fun hh => ht (Fin.ext hh)
      omega
  · rintro ⟨σ, hσ⟩
    rw [← hσ, spinWordWeight_comp_perm]

end Foundations.Spin
