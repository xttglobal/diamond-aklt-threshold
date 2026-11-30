/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondGibbs
import AKLT.DiamondWalk
import Mathlib.Topology.ContinuousMap.Compact

/-! Passing finite conditional equations to limits with varying bias.
Extra observed exterior sites may be included among the pins without
attaching an interaction to them. -/
namespace AKLT.DiamondGibbsLimit
open MeasureTheory Filter DiamondStars DiamondGibbs
open scoped Topology
noncomputable section

theorem varying_test {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {ι : Type*} {l : Filter ι} (μ : ι → ProbabilityMeasure X) (ν : ProbabilityMeasure X)
    (hm : Tendsto μ l (𝓝 ν)) (f : ι → C(X,ℝ)) (g : C(X,ℝ)) (hf : Tendsto f l (𝓝 g)) :
    Tendsto (fun i => ∫ x, f i x ∂(μ i)) l (𝓝 (∫ x, g x ∂ν)) := by
  have bounded (i : ι) : ‖∫ x, (f i-g) x ∂(μ i)‖ ≤ ‖f i-g‖ := by
    simpa using norm_integral_le_of_norm_le_const (μ := (μ i : Measure X))
      (Filter.Eventually.of_forall fun x => (f i-g).norm_coe_le_norm x)
  have hdiff : Tendsto (fun i => ∫ x, (f i-g) x ∂(μ i)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) bounded
    simpa using (hf.sub (tendsto_const_nhds (x := g))).norm
  have hbase := (ProbabilityMeasure.continuous_integral_continuousMap g).continuousAt.tendsto.comp hm
  convert hdiff.add hbase using 1
  · funext i
    simp only [ContinuousMap.sub_apply, Function.comp_apply]
    rw [integral_sub ((f i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), sub_add_cancel]
  · simp

abbrev Law := ProbabilityMeasure (DiamondWalk.Site → Spin)

theorem conditional_limit {V : Type*} [Fintype V] {d : ℕ}
    (inside : V → DiamondWalk.Site) (outside : Fin d → DiamondWalk.Site)
    (E : Finset (V × V)) (F : Finset (V × Fin d)) (M : ℕ)
    (f : C((Fin d → Spin) × (V → Spin),ℝ))
    {ι : Type*} {l : Filter ι} [NeBot l] (μ : ι → Law) (ν : Law) (a : ι → ℝ) (δ : ℝ)
    (hm : Tendsto μ l (𝓝 ν)) (ha : Tendsto a l (𝓝 δ))
    (equations : ∀ᶠ i in l, (∫ s, f (s ∘ outside,s ∘ inside) ∂(μ i)) =
      ∫ s, conditional E F M f (a i) (s ∘ outside) ∂(μ i)) :
    (∫ s, f (s ∘ outside,s ∘ inside) ∂ν) =
      ∫ s, conditional E F M f δ (s ∘ outside) ∂ν := by
  let original : C((DiamondWalk.Site → Spin),ℝ) :=
    ⟨fun s => f (s ∘ outside,s ∘ inside), f.continuous.comp (by
      apply Continuous.prodMk <;> apply continuous_pi <;> intro i <;> exact continuous_apply _)⟩
  let observe : C(ℝ × (DiamondWalk.Site → Spin),ℝ) :=
    ⟨fun p => conditional E F M f p.1 (p.2 ∘ outside), (conditional_continuous E F M f).comp
      (continuous_fst.prodMk (continuous_pi fun i => (continuous_apply (outside i)).comp continuous_snd))⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    ((ProbabilityMeasure.continuous_integral_continuousMap original).continuousAt.tendsto.comp hm)
    (varying_test μ ν hm _ _ (observe.curry.continuous.continuousAt.tendsto.comp ha)) equations

end
end AKLT.DiamondGibbsLimit
