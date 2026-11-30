/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-! Uniform one-site partition-function bounds with arbitrary fixed
neighbours on the unit two-sphere. Both the pinned boundary comparison
and the deletion of sites in a pressure comparison use these integrals. -/

namespace AKLT.DiamondStars
open MeasureTheory Metric
open scoped InnerProductSpace ENNReal
noncomputable section
abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Spin := sphere (0 : Space) 1

def area : Measure Spin := ((volume : Measure Space).toSphere Set.univ)⁻¹ • (volume : Measure Space).toSphere

instance : IsProbabilityMeasure area where
  measure_univ := by
    rw [area, Measure.smul_apply, smul_eq_mul]
    apply ENNReal.inv_mul_cancel
    · exact Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero (volume : Measure Space))
    · exact measure_ne_top _ _

instance : area.IsOpenPosMeasure :=
  Measure.isOpenPosMeasure_smul (volume : Measure Space).toSphere
    (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

def kernel (s t : Spin) : ℝ := (1+inner ℝ s.val t.val)/2

private theorem unit_norm (s : Spin) : ‖s.val‖ = 1 := mem_sphere_zero_iff_norm.mp s.property

theorem kernel_nonneg (s t : Spin) : 0 ≤ kernel s t := by
  have h := (abs_le.mp (abs_real_inner_le_norm s.val t.val)).1
  rw [unit_norm, unit_norm] at h
  unfold kernel
  linarith

theorem kernel_pos {s t : Spin} (h : s.val ≠ -t.val) : 0 < kernel s t := by
  refine (kernel_nonneg s t).lt_of_ne' ?_
  intro hz
  apply h
  apply (inner_eq_neg_one_iff_of_norm_eq_one (𝕜 := ℝ) (unit_norm s) (unit_norm t)).mp
  unfold kernel at hz
  linarith

private lemma avoids {d : ℕ} (pins : Fin d → Spin) : ∃ s : Spin, ∀ j, s.val ≠ -(pins j).val := by
  classical
  obtain ⟨t,ht,h⟩ := (Set.Ioo_infinite (show (0:ℝ)<1 by norm_num)).exists_notMem_finset
    (Finset.univ.image (fun j => -(pins j).val 0))
  let v : Space := WithLp.toLp 2 ![t,Real.sqrt (1-t^2),0]
  have hn : ‖v‖ = 1 := by
    have he := EuclideanSpace.real_norm_sq_eq v
    have hsq : 0 ≤ 1-t^2 := by nlinarith [ht.1, ht.2, mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)]
    simp [v, Fin.sum_univ_three, Real.sq_sqrt hsq] at he
    rcases he with h | h
    · exact h
    · change ‖v‖ = -1 at h
      linarith [norm_nonneg v]
  refine ⟨⟨v, mem_sphere_zero_iff_norm.mpr hn⟩, fun j hj => h ?_⟩
  apply Finset.mem_image.mpr
  exact ⟨j,Finset.mem_univ _,(congrArg (fun u : Space => u 0) hj).symm⟩

def star (d M : ℕ) (pins : Fin d → Spin) : ℝ :=
  ∫ s, ∏ i, kernel (pins i) s ^ M ∂area

theorem star_pos (d M : ℕ) (pins : Fin d → Spin) : 0 < star d M pins := by
  obtain ⟨s,hs⟩ := avoids pins
  have hc : Continuous fun s : Spin => ∏ i, kernel (pins i) s ^ M := by unfold kernel; fun_prop
  exact integral_pos_of_integrable_nonneg_nonzero hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun t => Finset.prod_nonneg fun i _ => pow_nonneg (kernel_nonneg _ _) _)
    (Finset.prod_pos fun i _ => pow_pos (kernel_pos (fun h => hs i (by rw [h, neg_neg]))) _).ne'

theorem star_continuous (d M : ℕ) : Continuous (star d M) := by
  have hc : Continuous (Function.uncurry (fun (p : Fin d → Spin) (s : Spin) =>
    ∏ i, kernel (p i) s ^ M)) := by unfold Function.uncurry kernel; fun_prop
  unfold star
  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous (μ := area) hc isCompact_univ

/-- Compact extrema give constants valid for every d-tuple of pins.
Missing neighbours are handled by taking the finitely many d ≤ 4. -/
theorem uniform_star_bounds (d M : ℕ) : ∃ m B : ℝ, 0 < m ∧
    ∀ p : Fin d → Spin, m ≤ star d M p ∧ star d M p ≤ B := by
  letI : Nonempty Spin := (NormedSpace.sphere_nonempty_rclike (𝕜 := ℝ) (E := Space) (by norm_num : (0:ℝ) ≤ 1))
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (star_continuous d M).continuousOn
  obtain ⟨q,_,hq⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (star_continuous d M).continuousOn
  exact ⟨_,_,star_pos d M p, fun u => ⟨hp (Set.mem_univ u),hq (Set.mem_univ u)⟩⟩

end
end AKLT.DiamondStars
