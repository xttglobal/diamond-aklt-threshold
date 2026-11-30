/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.FiniteCoefficients

/-! # Exact highest-weight recurrence

Adjacent binomial squared weights have an explicit positive rational ratio,
with magnetic indices increasing from lo to hi.
-/

noncomputable section
namespace Foundations.Spin

/-- Adjacent real binomial coefficients, with the natural subtraction bound explicit. -/
theorem spinChoose_step (n k : ℕ) (hk : k ≤ n) :
    (n.choose (k + 1) : ℝ) * (k + 1) = (n.choose k : ℝ) * ((n : ℝ) - k) := by
  have h : (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq n k
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_sub hk] using h

/-- Exact adjacent squared-weight recurrence derived from the binomial highest vector. -/
theorem cgHighestWeight_step (a b r : ℕ) (t l : Fin (r + 1)) (hl : t.val + 1 = l.val) :
    cgHighestWeight a b r t = cgHighestWeight a b r l *
      (((a + r : ℕ) : ℝ) - t.val) * (t.val + 1) /
        (((b : ℝ) + t.val + 1) * ((r : ℝ) - t.val)) := by
  have ht : t.val < r := by omega
  have htl : (l.val : ℝ) = t.val + 1 := by exact_mod_cast hl.symm
  have hR := spinChoose_step r t.val (by omega)
  have hA := spinChoose_step (a + r) t.val (by omega)
  have hB := spinChoose_step (b + r) (r - l.val) (by omega)
  have hr : r - l.val + 1 = r - t.val := by omega
  have hb : ((b + r : ℕ) : ℝ) - ((r - l.val : ℕ) : ℝ) = b + t.val + 1 := by
    rw [Nat.cast_sub (by omega : l.val ≤ r)]
    push_cast
    linarith
  have hz : ((r - l.val : ℕ) : ℝ) + 1 = (r : ℝ) - t.val := by
    rw [Nat.cast_sub (by omega : l.val ≤ r)]
    linarith
  rw [hr, hb, hz] at hB
  have hR' : (r.choose l.val : ℝ) = (r.choose t.val : ℝ) * ((r : ℝ) - t.val) / (t.val + 1) := by
    apply (eq_div_iff (by positivity : (t.val : ℝ) + 1 ≠ 0)).mpr
    simpa only [hl] using hR
  have hA' : ((a + r).choose l.val : ℝ) = ((a + r).choose t.val : ℝ) *
      (((a + r : ℕ) : ℝ) - t.val) / (t.val + 1) := by
    apply (eq_div_iff (by positivity : (t.val : ℝ) + 1 ≠ 0)).mpr
    simpa only [hl] using hA
  have hB' : ((b + r).choose (r - l.val) : ℝ) =
      ((b + r).choose (r - t.val) : ℝ) * (r - t.val) / (b + t.val + 1) := by
    apply (eq_div_iff (by positivity : (b : ℝ) + t.val + 1 ≠ 0)).mpr
    simpa only [Nat.cast_sub (by omega : t.val ≤ r)] using hB.symm
  have hnA : 0 < (((a + r : ℕ) : ℝ) - t.val) := sub_pos.mpr (by exact_mod_cast (by omega : t.val < a + r))
  have hnR : 0 < ((r : ℝ) - t.val) := sub_pos.mpr (by exact_mod_cast ht)
  simp only [cgHighestWeight, spinPairWeight, cgHighestIndex, Nat.cast_mul]
  rw [hR', hA', hB']
  field_simp [hnA.ne', hnR.ne']
  <;> ring

end Foundations.Spin
