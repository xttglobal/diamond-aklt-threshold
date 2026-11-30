/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries

/-! A normalized branch of the logarithm on a fixed zero-free disk,
with uniform Cauchy estimates from a one-sided bound on its real part. -/
namespace AKLT.DiamondLogDisk
open Complex Metric Set
noncomputable section

theorem logarithm {r : ℝ} (hr : 0<r) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 r))
    (hn : ∀ z∈ball 0 r, f z≠0) (h0 : f 0=1) :
    ∃ g : ℂ → ℂ, g 0=0 ∧ (∀ z∈ball 0 r, HasDerivAt g (deriv f z/f z) z) ∧
      ∀ z∈ball 0 r, Complex.exp (g z)=f z := by
  let U := ball (0:ℂ) r
  have ho : IsOpen U := isOpen_ball
  have hd := (hf.deriv ho).div hf hn
  obtain ⟨g,hg0,hg⟩ := hd.isExactOn_ball.with_val_at 0 (0:ℂ)
  refine ⟨g,hg0,hg,?_⟩
  let F (z : ℂ) := f z * Complex.exp (-g z)
  have flat (z : ℂ) (hz : z∈U) : HasDerivAt F 0 z := by
    have df := (hf.differentiableAt (ho.mem_nhds hz)).hasDerivAt
    exact (df.mul ((hg z hz).neg.cexp)).congr_deriv (by
      simp only [Pi.div_apply,Pi.neg_apply]
      field_simp [hn z hz]; ring)
  intro z hz
  have same : F z=F 0 := ho.is_const_of_deriv_eq_zero (convex_ball (0:ℂ) r).isPreconnected
    (fun w hw => (flat w hw).differentiableAt.differentiableWithinAt)
    (fun {w} hw => (flat w hw).deriv) hz (mem_ball_self hr)
  change f z*Complex.exp (-g z)=f 0*Complex.exp (-g 0) at same
  rw [h0,hg0,neg_zero,Complex.exp_zero,mul_one,Complex.exp_neg,←div_eq_mul_inv] at same
  exact ((div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp same).symm

theorem coefficients {r M : ℝ} (hr : 0<r) (hM : 0<M) (g : ℂ → ℂ) (hg0 : g 0=0)
    (hg : DifferentiableOn ℂ g (ball 0 r)) (upper : ∀ z∈ball 0 r, (g z).re≤M) (n : ℕ) :
    ‖iteratedDeriv n g 0‖ ≤ n.factorial*(2*M)/(r/2)^n := by
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by linarith)
    (hg.diffContOnCl_ball (closedBall_subset_ball (by linarith)))
  intro z hz
  have ha : ‖z‖=r/2 := mem_sphere_zero_iff_norm.mp hz
  have hb : z∈ball (0:ℂ) r := mem_ball_zero_iff.mpr (ha.trans_lt (by linarith))
  have he := Complex.borelCaratheodory_zero hM hg upper hr hb hg0
  rw [ha] at he
  refine he.trans_eq ?_
  field_simp [show r-r/2≠0 by linarith]
  ring

theorem controlled_log {r M : ℝ} (hr : 0<r) (hM : 0<M) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 r)) (hn : ∀ z∈ball 0 r, f z≠0) (h0 : f 0=1)
    (hupper : ∀ z∈ball 0 r, ‖f z‖≤Real.exp M) :
    ∃ g : ℂ → ℂ, g 0=0 ∧ (∀ z∈ball 0 r, HasDerivAt g (deriv f z/f z) z) ∧
      (∀ z∈ball 0 r, Complex.exp (g z)=f z) ∧
      ∀ n : ℕ, ‖iteratedDeriv n g 0‖ ≤ n.factorial*(2*M)/(r/2)^n := by
  obtain ⟨g,h0',hd,he⟩ := logarithm hr hf hn h0
  have diff : DifferentiableOn ℂ g (ball 0 r) := fun z hz => (hd z hz).differentiableAt.differentiableWithinAt
  refine ⟨g,h0',hd,he,coefficients hr hM g h0' diff ?_⟩
  intro z hz
  apply Real.exp_le_exp.mp
  rw [←Complex.norm_exp,he z hz]
  exact hupper z hz

end
end AKLT.DiamondLogDisk
