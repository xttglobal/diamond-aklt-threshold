/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondFreeCollar

/-! The staggered spin square on a physical cube in an arbitrary infinite
spin-two frustration-free state. The constant is uniform in the state
and the side length. -/
namespace AKLT.DiamondSpinTwoCube
open MeasureTheory DiamondStars DiamondState DiamondCollar DiamondPhysicalCollar
open DiamondCollarPartition DiamondFreeCollar DiamondOutcome
noncomputable section

theorem surface (L : ℕ) (hL : 0<L) : ((badCenters L).card+1:ℝ) ≤ 225*(L:ℝ)^2 := by
  have hd := (bad_card L).trans (Nat.mul_le_mul_left 4 (shell_bound L))
  have h₁ : 1≤(L:ℝ) := by exact_mod_cast hL
  have h₂ : (L:ℝ)≤(L:ℝ)^2 := by nlinarith [mul_nonneg (show 0≤(L:ℝ) by positivity) (sub_nonneg.mpr h₁)]
  have bound : ((badCenters L).card:ℝ)≤4*(6*(L:ℝ)^2+24*L+26) := by exact_mod_cast hd
  linarith

set_option maxHeartbeats 1600000 in
theorem physical_cube_bound : ∃ C : ℝ, 0≤C ∧ ∀ ω : State 1, FrustrationFree ω →
    ∀ L : ℕ, 0<L → (expect ω ((staggeredAverage 1 L)^2)).re≤C/L := by
  obtain ⟨lo,hi,hl,h⟩ := uniform_star_bounds 4 1
  let z := Classical.choice (NormedSpace.sphere_nonempty_rclike (𝕜 := ℝ) (E := Space)
    (by norm_num : (0:ℝ)≤1))
  have leHi := (h (fun _ => z)).1.trans (h (fun _ => z)).2
  have hn := hl.le.trans leHi
  let A := hi/lo
  have hA : 1≤A := (one_le_div hl).mpr leHi
  have nA : 0≤A := zero_le_one.trans hA
  refine ⟨9*A*225*(973/3),by positivity,?_⟩
  intro ω ff L hL
  let d := (badCenters L).card
  let W := patch L
  let ν := DiamondOutcome.law ω W
  let F (s : W → Spin) := DiamondFreeCollar.statistic L (DiamondFreeCollar.restrict L s)
  let N := 2*(L:ℝ)^3
  let B := 2*((973/3:ℝ)*N)
  have nB : 0≤B := by dsimp [B,N]; positivity
  have hstat : Continuous (DiamondFreeCollar.statistic L) := by
    unfold DiamondFreeCollar.statistic DiamondLinearMarks.stat; fun_prop
  have cont : Continuous F := hstat.comp (continuous_pi fun x => continuous_apply _)
  let Y : C(X L,ℝ) := ⟨fun s => DiamondFreeCollar.statistic L s^(2*(d+1)),hstat.pow _⟩
  have nY (s : X L) : 0≤Y s := by
    change (0:ℝ)≤DiamondFreeCollar.statistic L s^(2*(d+1))
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have ref := DiamondFreeCollar.reference_moment L (d+1)
  have ref' : (∫ s, Y s*free L s ∂DiamondMagnetic.areaV (bulk L)) ≤ ((d+1:ℝ)*B)^(d+1) *
      ∫ s, free L s ∂DiamondMagnetic.areaV (bulk L) := by
    have eq : 2*((d+1:ℕ):ℝ)*((973/3:ℝ)*(2*(L:ℝ)^3)) = (d+1:ℝ)*B := by
      dsimp [B,N]; push_cast; ring
    rw [eq] at ref
    exact ref
  have cmp := DiamondFreeCollar.comparison ω ff L Y nY lo hi (((d+1:ℝ)*B)^(d+1)) hl hn
    (by positivity) h ref'
  have mom : (∫ s, (F s^2)^(d+1) ∂ν) ≤ A^d*((d+1:ℝ)*B)^(d+1) := by
    simpa only [Y,F,ContinuousMap.coe_mk,←pow_mul] using cmp
  have bound := DiamondSurfaceMoment.of_moment (ν : Measure _) F d A B hA nB
    ((cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((cont.pow 2).pow (d+1)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) mom
  have H := quantum_cube ω L (cube_in_patch L)
  have hf (s : W → Spin) : DiamondOutcome.measureSum L W (cube_in_patch L) s=F s :=
    (statistic_law L s).symm
  have hcompare : (∫ s, DiamondOutcome.measureSum L W (cube_in_patch L) s^2 ∂ν) ≤ A*(d+1:ℝ)*B := by
    refine le_trans (le_of_eq ?_) bound
    exact integral_congr_ae (ae_of_all _ fun s => congrArg (fun x : ℝ => x^2) (hf s))
  have hN : 0<N := by dsimp [N]; positivity
  have H' : (expect ω ((staggeredAverage 1 L)^2)).re ≤
      (N⁻¹*3)^2 * (A*(d+1:ℝ)*B) := by
    have hh := H.trans (mul_le_mul_of_nonneg_left hcompare (sq_nonneg _))
    simpa only [N,Nat.cast_one,show (2:ℝ)*1+1=3 by norm_num] using hh
  have hp : 0<(L:ℝ) := by exact_mod_cast hL
  have hs : (d+1:ℝ) ≤ 225*(L:ℝ)^2 := surface L hL
  have scale := mul_le_mul_of_nonneg_left hs (by positivity : 0≤9*A*(973/3))
  refine H'.trans ?_
  calc
    _ = (9*A*(973/3)*(d+1:ℝ))/(L:ℝ)^3 := by dsimp [B,N]; field_simp [hp.ne'] <;> ring
    _ ≤ (9*A*(973/3)*(225*(L:ℝ)^2))/(L:ℝ)^3 := div_le_div_of_nonneg_right scale (by positivity)
    _ = _ := by field_simp [hp.ne'] <;> ring

end
end AKLT.DiamondSpinTwoCube
