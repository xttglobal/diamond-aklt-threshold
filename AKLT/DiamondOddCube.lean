/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondAxes
import AKLT.DiamondSpinTwoCube

/-! The surface-to-volume estimate for a spatial sum of local observables
whose signs reverse under a common spin-space reflection. -/
namespace AKLT.DiamondOddCube
open MeasureTheory DiamondStars DiamondState DiamondCollarPartition DiamondPhysicalCollar
open DiamondFreeCollar DiamondMagnetic
noncomputable section

set_option maxHeartbeats 1600000 in
theorem free_moment (L k : ℕ) (F : X L → ℝ) (hF : Continuous F) (v : Space) (hv : v≠0)
    (lip : ∀ s t, |F s-F t| ≤ ∑ i, w L i*‖(s i).val-(t i).val‖)
    (odd : ∀ s, F (DiamondAxes.rotate ((ℝ ∙ v)ᗮ.reflection) s) = -F s) :
    (∫ s, F s^(2*k)*free L s ∂areaV (bulk L)) ≤
      ((2*(k:ℝ))*((973/3:ℝ)*(2*(L:ℝ)^3)))^k * ∫ s, free L s ∂areaV (bulk L) := by
  have hw (i : bulk L) : 0≤w L i := by unfold w; split <;> norm_num
  have H := DiamondAxes.moment (DiamondFreeCollar.ends L) F hF (w L) hw lip v hv odd k
  refine LE.le.trans ?_ (reference_moment L k)
  rw [unnormalized L (fun s => F s^(2*k)),unnormalized L (fun s => statistic L s^(2*k))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [mul_comm,DiamondAxes.rotate,DiamondSignSphere.law,areaV,DiamondReflectionMoment.weight,
    DiamondLinearMarks.weight,DiamondReflectionMoment.linear,statistic,DiamondLinearMarks.stat] using H

/-- The second moment is of order at most L⁵ uniformly in the state and
the test. The Lipschitz condition counts only the sites in the inner cube. -/
theorem physical_odd_bound : ∃ C : ℝ, 0≤C ∧ ∀ (ω : State 1), FrustrationFree ω →
    ∀ L : ℕ, 0<L → ∀ F : X L → ℝ, Continuous F →
    (∀ s t, |F s-F t| ≤ ∑ i, w L i*‖(s i).val-(t i).val‖) →
    ∀ v : Space, v≠0 → (∀ s, F (DiamondAxes.rotate ((ℝ ∙ v)ᗮ.reflection) s) = -F s) →
    (∫ s, F (restrict L s)^2 ∂DiamondOutcome.law ω (patch L)) ≤ C*(L:ℝ)^5 := by
  obtain ⟨lo,hi,hl,h⟩ := uniform_star_bounds 4 1
  let z : Spin := Classical.choice (NormedSpace.sphere_nonempty_rclike (𝕜 := ℝ) (E := Space)
    (by norm_num : (0:ℝ)≤1))
  have leHi := (h (fun _ => z)).1.trans (h (fun _ => z)).2
  let A := hi/lo
  have hA : 1≤A := (one_le_div hl).mpr leHi
  have nA : 0≤A := zero_le_one.trans hA
  refine ⟨A*225*(4*(973/3)),by positivity,?_⟩
  intro ω ff L hL F hF lip v hv odd
  let d := (badCenters L).card
  let B := 4*(973/3:ℝ)*(L:ℝ)^3
  have nB : 0≤B := by dsimp [B]; positivity
  let P : C(X L,ℝ) := ⟨fun s => F s^(2*(d+1)),hF.pow _⟩
  have nP (s : X L) : 0≤P s := by change (0:ℝ)≤F s^(2*(d+1)); rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have ref := free_moment L (d+1) F hF v hv lip odd
  have eq : 2*((d+1:ℕ):ℝ)*((973/3:ℝ)*(2*(L:ℝ)^3)) = (d+1:ℝ)*B := by dsimp [B]; push_cast; ring
  rw [eq] at ref
  have cmp := comparison ω ff L P nP lo hi (((d+1:ℝ)*B)^(d+1)) hl (hl.le.trans leHi)
    (by positivity) h ref
  let μ := DiamondOutcome.law ω (patch L)
  let G (s : patch L → Spin) := F (restrict L s)
  have hg : Continuous G := hF.comp (continuous_pi fun _ => continuous_apply _)
  have ht : (∫ s, (G s^2)^(d+1) ∂μ) ≤ A^d*((d+1:ℝ)*B)^(d+1) := by
    simpa only [G,P,ContinuousMap.coe_mk,←pow_mul] using cmp
  have H := DiamondSurfaceMoment.of_moment (μ : Measure _) G d A B hA nB
    ((hg.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((hg.pow 2).pow (d+1)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ht
  refine H.trans ?_
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (DiamondSpinTwoCube.surface L hL) nA) nB
  dsimp [B,d] at hs ⊢
  linarith only [hs]

end
end AKLT.DiamondOddCube
