/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.MultiplicationCoefficients
import Mathlib.Data.Nat.Choose.Vandermonde

/-! # Vandermonde normalization in the physical product indices

The finite product-basis indices include every
admissible contribution and omit only zero binomial terms. This gives
exact normalization of the highest-spin multiplication weights.
-/

noncomputable section
namespace Foundations.Spin

/-- Vandermonde's identity over the finite physical product basis. -/
theorem spinPair_vandermonde (n m k : ℕ) :
    (∑ a : Fin (n + 1) × Fin (m + 1),
      if a.1.val + a.2.val = k then n.choose a.1.val * m.choose a.2.val else 0) = (n + m).choose k := by
  rw [Nat.add_choose_eq]
  apply Finset.sum_bij_ne_zero (fun a _ _ => (a.1.val, a.2.val))
  · intro a _ ha
    apply Finset.mem_antidiagonal.mpr
    by_contra h
    simp only [if_neg h] at ha
    exact ha rfl
  · intro a _ _ b _ _ hab
    apply Prod.ext
    · exact Fin.ext (congrArg Prod.fst hab)
    · exact Fin.ext (congrArg Prod.snd hab)
  · intro b hb hb0
    have h0 : b.1 ≤ n := Nat.choose_ne_zero_iff.mp (left_ne_zero_of_mul hb0)
    have h1 : b.2 ≤ m := Nat.choose_ne_zero_iff.mp (right_ne_zero_of_mul hb0)
    let a : Fin (n + 1) × Fin (m + 1) := (⟨b.1, Nat.lt_succ_of_le h0⟩, ⟨b.2, Nat.lt_succ_of_le h1⟩)
    refine ⟨a, Finset.mem_univ _, ?_, rfl⟩
    simpa only [a, if_pos (Finset.mem_antidiagonal.mp hb)] using hb0
  · intro a _ ha
    have h : a.1.val + a.2.val = k := by
      by_contra h
      simp only [if_neg h] at ha
      exact ha rfl
    exact if_pos h

/-- Exact normalization of the positive physical weights on each total magnetic weight. -/
theorem highestSpinWeight_normalized (n m : ℕ) (k : Fin (n + m + 1)) :
    (∑ a : Fin (n + 1) × Fin (m + 1),
      if spinPairTotalIndex n m a = k then highestSpinWeight n m a ^ 2 else 0) = 1 := by
  have hv := congrArg (fun q : ℕ => (q : ℝ)) (spinPair_vandermonde n m k.val)
  push_cast at hv
  have hc : ((n + m).choose k.val : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ k.isLt)).ne'
  calc
    _ = ∑ a : Fin (n + 1) × Fin (m + 1),
        (if a.1.val + a.2.val = k.val then
          (n.choose a.1.val : ℝ) * (m.choose a.2.val : ℝ) else 0) / (n + m).choose k.val := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a.1.val + a.2.val = k.val
      · have he : spinPairTotalIndex n m a = k := Fin.ext h
        rw [if_pos he, if_pos h, highestSpinWeight_sq, h]
      · have he : spinPairTotalIndex n m a ≠ k := by intro he; exact h (congrArg Fin.val he)
        rw [if_neg he, if_neg h, zero_div]
    _ = 1 := by rw [← Finset.sum_div, hv, div_self hc]

end Foundations.Spin
