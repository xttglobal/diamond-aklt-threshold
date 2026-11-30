/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondCurrent
import Mathlib.Analysis.SpecificLimits.Basic

/-! Testing the curvature and bulk variance inequalities against the native
walk current. For centered spins one uses a real normed space of square
integrable random variables, with squared norm equal to the variance. -/
namespace AKLT.DiamondVariance
open DiamondWalk DiamondCurrent Filter
open scoped Topology
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def sample (u : Site → H) : Mass →ₗ[ℝ] H := Finsupp.linearCombination ℝ u

private theorem sample_single (u : Site → H) (x : Site) (a : ℝ) :
    sample u (Finsupp.single x a) = a • u x := by simp [sample]

private theorem shifted (u : Site → H) (i : Label) (f : Mass) :
    sample (fun x => u (next x i)) f = sample u (shift i f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf,hg]
  | single x a =>
    rw [sample_single, show shift i (Finsupp.single x a) =
      Finsupp.single (next x i) a from Finsupp.domLCongr_single .., sample_single]

private theorem sample_sub (u v : Site → H) (f : Mass) :
    sample (fun x => u x-v x) f = sample u f - sample v f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf,hg]; abel
  | single x a => simp [sample_single,smul_sub]

/-- Both oriented copies occur in this sum. Its factor of one half
recovers the single oriented edge sum used in the pressure bound. -/
def gradientTest (u : Site → H) (g : Label → Mass) :=
  (1/2 : ℝ) • ∑ i, sample (fun x => u x-u (next x i)) (g i)

theorem summation_by_parts (u : Site → H) (g : Label → Mass)
    (ha : ∀ i x, g i (next x i) = -g i x) :
    gradientTest u g = sample u (∑ i, g i) := by
  have hs (i : Label) : shift i (g i) = -g i := by ext x; simpa [shift_apply] using ha i x
  simp only [gradientTest, sample_sub, shifted, hs, map_neg, sub_neg_eq_add, Finset.sum_add_distrib,
    map_sum]
  module

theorem test_current (u : Site → H) (T : ℕ) :
    gradientTest u (current T) = u origin - sample u (law T) := by
  rw [summation_by_parts u _ (current_reverse T), divergence, map_sub, delta, sample_single, one_smul]

/-- The bulk bound is needed only at fixed bias. The final variance
constant contains no dependence on its coefficient C. -/
theorem root_variance (u : Site → H) (A C : ℝ) (hA : 0 ≤ A)
    (bulk : ∀ f : Mass, ‖sample u f‖^2 ≤ C * dot f f)
    (gradient : ∀ g : Label → Mass, (∀ i x, g i (next x i) = -g i x) →
      ‖gradientTest u g‖^2 ≤ A * ((∑ i, dot (g i) (g i))/2)) :
    ‖u origin‖^2 ≤ A * (green/4) := by
  have hsmall : Tendsto (fun T => ‖sample u (law T)‖^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => sq_nonneg _) (fun T => bulk (law T))
    simpa using square_law_tends_to_zero.const_mul C
  have hlim : Tendsto (fun T => sample u (law T)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsmall
  have ht : Tendsto (fun T => ‖u origin - sample u (law T)‖^2) atTop (𝓝 (‖u origin‖^2)) := by
    simpa using ((tendsto_const_nhds (x := u origin)).sub hlim).norm.pow 2
  apply le_of_tendsto ht
  apply Eventually.of_forall
  intro T
  rw [← test_current]
  exact (gradient _ (current_reverse T)).trans (mul_le_mul_of_nonneg_left (energy_bound T) hA)

end
end AKLT.DiamondVariance
