/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic

/-! Asano contraction on the open unit disk. If A + Bz + (C + Dz)w has no
zeros on the open bidisk, then A + Dz has no zeros on the open disk. The
two active letters may have arbitrary complex coefficients, hence the
result applies after fixing every spectator letter in a multiaffine kernel. -/

namespace AKLT.AsanoContraction

noncomputable section

/-- A + Bz + (C + Dz)w has no zeros on the open unit bidisk. -/
def DiskStable (A B C D : ℂ) : Prop :=
  ∀ (z w : ℂ), ‖z‖ < 1 → ‖w‖ < 1 → A + B*z + (C + D*z)*w ≠ 0

private lemma linearBound {a b : ℂ} (h : ∀ w : ℂ, ‖w‖ < 1 → a + b*w ≠ 0) :
    ‖b‖ ≤ ‖a‖ := by
  by_contra! hlt
  have hb : b ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hlt)
  have hw : ‖-a / b‖ < 1 := by
    rw [norm_div, norm_neg]
    exact (div_lt_one (norm_pos_iff.mpr hb)).mpr hlt
  exact h (-a / b) hw (by field_simp [hb]; ring)

private lemma linearStable {a b : ℂ} (ha : a ≠ 0) (h : ‖b‖ ≤ ‖a‖) :
    ∀ w : ℂ, ‖w‖ < 1 → a + b*w ≠ 0 := by
  intro w hw heq
  have he : b*w = -a := by linear_combination heq
  have hlt : ‖b*w‖ < ‖a‖ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_lt
      (by simpa using mul_lt_mul_of_pos_left hw (norm_pos_iff.mpr ha))
  simp [he] at hlt

private lemma swapStable {A B C D : ℂ} (h : DiskStable A B C D) : DiskStable A C B D := by
  intro z w hz hw
  convert h w z hw hz using 1
  ring

private lemma constantNe {A B C D : ℂ} (h : DiskStable A B C D) : A ≠ 0 := by
  simpa using h 0 0 (by simp) (by simp)

private lemma sideBound {A B C D : ℂ} (h : DiskStable A B C D) (z : ℂ) (hz : ‖z‖ < 1) :
    ‖C + D*z‖ ≤ ‖A + B*z‖ := linearBound (fun w hw => h z w hz hw)

private lemma boundarySide {A B C D : ℂ} (h : DiskStable A B C D)
    (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖C + D*z‖ ≤ ‖A + B*z‖ := by
  have hc : IsClosed {w : ℂ | ‖C+D*w‖ ≤ ‖A+B*w‖} := isClosed_le (by fun_prop) (by fun_prop)
  have hsub : Metric.ball (0:ℂ) 1 ⊆ {w : ℂ | ‖C+D*w‖ ≤ ‖A+B*w‖} := by
    intro w hw
    exact sideBound h w (by simpa [Metric.mem_ball] using hw)
  apply closure_minimal hsub hc
  rw [closure_ball _ one_ne_zero]
  simpa [Metric.mem_closedBall] using hz

private lemma edgeSum {A B C D : ℂ} (h : DiskStable A B C D) :
    Complex.normSq C + Complex.normSq D ≤ Complex.normSq A + Complex.normSq B := by
  have hp := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (boundarySide h 1 (by simp))
  have hn := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (boundarySide h (-1) (by simp))
  simp only [← Complex.normSq_eq_norm_sq, mul_one, mul_neg, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im] at hp hn ⊢
  linarith only [hp, hn]

/-- Disk Asano contraction for a matched input/output pair in the trace. -/
theorem asanoTrace {A B C D : ℂ} (h : DiskStable A B C D) (z : ℂ) (hz : ‖z‖ < 1) :
    A + D*z ≠ 0 := by
  apply linearStable (constantNe h) _ z hz
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  linarith only [edgeSum h, edgeSum (swapStable h)]

end
end AKLT.AsanoContraction
