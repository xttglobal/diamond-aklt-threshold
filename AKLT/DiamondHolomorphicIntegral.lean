/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.HasPrimitives

/-! Differentiating a complex parameter integral over a compact finite
measure space, with a jointly continuous derivative on an open disk. -/
namespace AKLT.DiamondHolomorphicIntegral
open MeasureTheory Metric Filter Set
open scoped Topology
noncomputable section
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]

theorem derivative {r : ℝ} (F G : ℂ → X → ℂ)
    (hF : ∀ z∈ball (0:ℂ) r, ∀ x : X, ContinuousAt F.uncurry (z,x))
    (hG : ∀ z∈ball (0:ℂ) r, ∀ x : X, ContinuousAt G.uncurry (z,x))
    (d : ∀ z∈ball (0:ℂ) r, ∀ x : X, HasDerivAt (fun w => F w x) (G z x) z)
    {z : ℂ} (hz : z∈ball 0 r) :
    HasDerivAt (fun w => ∫ x, F w x ∂μ) (∫ x, G z x ∂μ) z := by
  let s := (r-‖z‖)/2
  have hr := mem_ball_zero_iff.mp hz
  have hs : 0<s := by dsimp [s]; linarith
  have sub : closedBall z s ⊆ ball (0:ℂ) r := by
    intro w hw
    apply mem_ball_zero_iff.mpr
    have le := norm_le_insert' w z
    have bd := mem_closedBall.mp hw
    rw [dist_eq_norm] at bd
    dsimp [s] at bd
    linarith
  have cont {f : ℂ → X → ℂ} (h : ∀ w∈ball (0:ℂ) r, ∀ x : X, ContinuousAt f.uncurry (w,x))
      (w : ℂ) (hw : w∈ball 0 r) : Continuous (f w) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (h w hw x).comp (f := fun y : X => (w,y)) (continuous_const.prodMk continuous_id).continuousAt
  let K := closedBall z s ×ˢ (Set.univ : Set X)
  have bounded := ((isCompact_closedBall z s).prod (isCompact_univ (X := X))).bddAbove_image
    (f := fun q : ℂ × X => ‖G.uncurry q‖) (fun q hq => (hG q.1 (sub hq.1) q.2).norm.continuousWithinAt)
  obtain ⟨B,hB⟩ := bounded
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := G)
    (bound := fun _ => B) (closedBall_mem_nhds z hs)
    (Filter.mem_of_superset (ball_mem_nhds z hs) fun w hw => (cont hF w (sub (ball_subset_closedBall hw))).aestronglyMeasurable)
    ((cont hF z hz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (cont hG z hz).aestronglyMeasurable (ae_of_all _ fun x w hw => hB ⟨(w,x),⟨hw,mem_univ _⟩,rfl⟩)
    (integrable_const _) (ae_of_all _ fun x w hw => d w (sub hw) x)).2

end
end AKLT.DiamondHolomorphicIntegral
