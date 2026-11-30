/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondGibbsLimit

/-! Removing the site bias only on a fixed finite observation region.
At positive field this gives the normalized measure weighted entirely
on its exterior. Its observations have the same zero-field weak limit. -/
namespace AKLT.DiamondExteriorBias
open MeasureTheory Filter DiamondStars DiamondGibbs DiamondGibbsLimit
open scoped Topology
noncomputable section
variable {I : Type*} [Fintype I]
abbrev Config := DiamondWalk.Site → Spin

def correction (M : ℕ) (sites : I → DiamondWalk.Site) (δ : ℝ) (s : Config) :=
  ∏ i, (denominator δ (s (sites i)))^(4*M+2)

theorem correction_bias (M : ℕ) (sites : I → DiamondWalk.Site) (δ : ℝ) (s : Config) :
    correction M sites δ s * (∏ i, bias M δ (s (sites i)))=1 := by
  unfold correction bias
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (pow_pos (denominator_pos ..) _).ne'

theorem continuous_correction (M : ℕ) (sites : I → DiamondWalk.Site) :
    Continuous (fun p : ℝ × Config => correction M sites p.1 p.2) := by
  unfold correction denominator
  fun_prop

theorem correction_zero (M : ℕ) (sites : I → DiamondWalk.Site) (s : Config) :
    correction M sites 0 s=1 := by simpa using correction_bias M sites 0 s

def observed (M : ℕ) (sites : I → DiamondWalk.Site) (μ : Law) (δ : ℝ) (f : C(Config,ℝ)) :=
  (∫ s, f s * correction M sites δ s ∂μ)/(∫ s, correction M sites δ s ∂μ)

theorem denominator_positive (M : ℕ) (sites : I → DiamondWalk.Site) (μ : Law) (δ : ℝ) :
    0 < ∫ s, correction M sites δ s ∂μ := by
  have hc := (continuous_correction M sites).comp (continuous_const.prodMk continuous_id :
    Continuous (fun s : Config => (δ,s)))
  have hp (s : Config) : 0<correction M sites δ s := Finset.prod_pos fun _ _ => pow_pos (denominator_pos ..) _
  rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hs : Function.support (correction M sites δ)=Set.univ := Set.eq_univ_of_forall (fun x => (hp x).ne')
  simp [hs]

theorem limit (M : ℕ) (sites : I → DiamondWalk.Site) (μ : ℕ → Law) (ν : Law) (a : ℕ → ℝ) (δ : ℝ)
    (hm : Tendsto μ atTop (𝓝 ν)) (ha : Tendsto a atTop (𝓝 δ)) (f : C(Config,ℝ)) :
    Tendsto (fun k => observed M sites (μ k) (a k) f) atTop (𝓝 (observed M sites ν δ f)) := by
  let C₀ : C(ℝ × Config,ℝ) := ⟨_,continuous_correction M sites⟩
  let C₁ : C(ℝ × Config,ℝ) := ⟨fun p => f p.2*correction M sites p.1 p.2,
    (f.continuous.comp continuous_snd).mul (continuous_correction M sites)⟩
  have h₀ := varying_test μ ν hm _ _ (C₀.curry.continuous.continuousAt.tendsto.comp ha)
  have h₁ := varying_test μ ν hm _ _ (C₁.curry.continuous.continuousAt.tendsto.comp ha)
  exact h₁.div h₀ (denominator_positive M sites ν δ).ne'

theorem remove_in_limit (M : ℕ) (sites : I → DiamondWalk.Site) (μ : ℕ → Law) (ν : Law) (a : ℕ → ℝ)
    (hm : Tendsto μ atTop (𝓝 ν)) (ha : Tendsto a atTop (𝓝 0)) (f : C(Config,ℝ)) :
    Tendsto (fun k => observed M sites (μ k) (a k) f) atTop (𝓝 (∫ s, f s ∂ν)) := by
  simpa only [observed,correction_zero,mul_one,integral_const,probReal_univ,one_smul,div_one] using
    limit M sites μ ν a 0 hm ha f

end
end AKLT.DiamondExteriorBias
