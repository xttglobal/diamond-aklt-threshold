/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondOddCube
import AKLT.DiamondMarginal

/-! Spatial sums of translated tests in a finite-period state. The copies
occupy disjoint subsets of the measured cube and have a common mean. -/
namespace AKLT.DiamondPeriodicTests
open MeasureTheory DiamondStars DiamondState DiamondWalk DiamondPeriods DiamondOddCube
open DiamondMarginal DiamondFreeCollar DiamondCollarPartition DiamondPhysicalCollar
noncomputable section

private theorem vanishing (d C a : ℝ) (hd : 0≤d) (hC : 0≤C)
    (h : ∀ N : ℕ, 1≤N → ((N:ℝ)^3*a)^2 ≤ C*(d*(N+2))^5) : a=0 := by
  by_contra ha
  have hpos : 0<a^2 := sq_pos_of_ne_zero ha
  let K := C*(3*d)^5
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (K/a^2))
  have hN : (1:ℝ)≤n := (le_max_left ..).trans hn.le
  have hn' : 1≤n := by exact_mod_cast hN
  have hscale : d*((n:ℝ)+2) ≤ (3*d)*n := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hN)]
  have hb := (h n hn').trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hscale 5) hC)
  have he : ((n:ℝ)*a^2)*(n:ℝ)^5 ≤ K*(n:ℝ)^5 := by dsimp [K]; linarith only [hb]
  have he' := le_of_mul_le_mul_right he (by positivity : 0<(n:ℝ)^5)
  have contra := (div_lt_iff₀ hpos).mp ((le_max_right ..).trans_lt hn)
  linarith

theorem odd_mean (ω : State 1) (ff : FrustrationFree ω) (H : AddSubgroup Cell) [H.FiniteIndex]
    (periodic : ∀ t∈H, TranslationInvariantAt ω t) (S : Finset Site) (g : (S → Spin) → ℝ)
    (hg : Continuous g) (lip : ∀ s t, |g s-g t| ≤ ∑ x, ‖(s x).val-(t x).val‖)
    (v : Space) (hv : v≠0) (odd : ∀ s, g (DiamondAxes.rotate ((ℝ ∙ v)ᗮ.reflection) s) = -g s) :
    (∫ s, g s ∂DiamondOutcome.law ω S)=0 := by
  obtain ⟨C,hC,bound⟩ := physical_odd_bound
  apply vanishing (width H S) C _ (by positivity) hC
  intro N hN
  let L := width H S*(N+2)
  have hL : 0<L := Nat.mul_pos (by have := wide H S; omega) (by omega)
  let J (u : Positions N × S) : cube L := ⟨_,DiamondPeriods.within H S u.1 u.2⟩
  have inj : Function.Injective J := fun _ _ eq => disjoint_translates H S N (congrArg Subtype.val eq)
  let atSite (j : Positions N) (x : S) := cubePoint L (J (j,x))
  let F (s : X L) := ∑ j, g (s ∘ atSite j)
  have hF : Continuous F := continuous_finsetSum _ fun j _ => hg.comp (continuous_pi fun x => continuous_apply _)
  have flip (s : X L) : F (DiamondAxes.rotate ((ℝ ∙ v)ᗮ.reflection) s) = -F s := by
    have h (j : Positions N) : g (DiamondAxes.rotate ((ℝ ∙ v)ᗮ.reflection) s ∘ atSite j) = -g (s ∘ atSite j) := odd _
    simp only [F,h,Finset.sum_neg_distrib]
  have osc (s t : X L) : |F s-F t| ≤ ∑ i, w L i*‖(s i).val-(t i).val‖ := by
    let norm (x : cube L) := ‖(s (cubePoint L x)).val-(t (cubePoint L x)).val‖
    unfold F
    rw [←Finset.sum_sub_distrib,cube_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => lip (s ∘ atSite j) (t ∘ atSite j)).trans ?_)
    change (∑ j, ∑ x, norm (J (j,x))) ≤ ∑ x, norm x
    rw [←Fintype.sum_prod_type (fun p => norm (J p))]
    rw [←Finset.sum_image (f := norm) (s := Finset.univ) (fun _ _ _ _ h => inj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => norm_nonneg _)
  let μ := DiamondOutcome.law ω (patch L)
  have gsum (j : Positions N) : (∫ s : patch L → Spin, g (restrict L s ∘ atSite j) ∂μ) =
      ∫ s, g s ∂DiamondOutcome.law ω S := by
    let t := period H S j
    have sub : shifted S t ⊆ patch L := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      exact cube_in_patch L (DiamondPeriods.within H S j ⟨p,hp⟩)
    let test (s : shifted S t → Spin) := g (s ∘ move S t)
    have ht : Continuous test := hg.comp (continuous_pi fun _ => continuous_apply _)
    exact (marginal ω sub test ht).trans (periodic_expectation ω S t (periodic _ (period_mem H S j)) g hg)
  have mean : (∫ s, F (restrict L s) ∂μ) = (N:ℝ)^3 * ∫ s, g s ∂DiamondOutcome.law ω S := by
    unfold F
    rw [integral_finsetSum]
    · simp only [gsum,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Positions]
      ring
    · intro j _
      have hc : Continuous (fun s : patch L → Spin => g (restrict L s ∘ atSite j)) :=
        hg.comp (continuous_pi fun _ => continuous_apply _)
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cont : Continuous (fun s : patch L → Spin => F (restrict L s)) :=
    hF.comp (continuous_pi fun _ => continuous_apply _)
  have cs := DiamondReflection.continuous_cs (μ : Measure _) _ (fun _ => 1) cont continuous_const
  simp only [mul_one,integral_const,probReal_univ,one_smul,←sq,one_pow,mean] at cs
  have est := cs.trans (bound ω ff L hL F hF osc v hv flip)
  simpa only [L,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using est

end
end AKLT.DiamondPeriodicTests
