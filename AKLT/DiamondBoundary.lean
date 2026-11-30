/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic

/-! Passing from a free reference law to a pinned law. An exponential
cost in the boundary size enters additively after integrating the tail. -/

noncomputable section
namespace AKLT.DiamondBoundary
open MeasureTheory ProbabilityTheory Real Set
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Normalize a weight bounded above and below. The statement is uniform
in the event being observed. -/
theorem normalized_tilt (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Ω → ℝ)
    (hw : Integrable w μ) {m B : ℝ} (hm : 0<m) (lo : ∀ x, m ≤ w x)
    (hi : ∀ x, w x ≤ B) (E : Set Ω) :
    (∫ x in E, w x ∂μ)/(∫ x, w x ∂μ) ≤ (B/m)*μ.real E := by
  have low : m ≤ ∫ x, w x ∂μ := by simpa using integral_mono (integrable_const m) hw lo
  have high : (∫ x in E, w x ∂μ) ≤ B*μ.real E := by
    simpa [mul_comm] using integral_mono hw.integrableOn (integrable_const B) hi
  apply (div_le_iff₀ (hm.trans_le low)).2
  have posB : 0 ≤ B := by
    have hB : (∫ x, w x ∂μ) ≤ B := by simpa using integral_mono hw (integrable_const B) hi
    linarith
  calc
    _ ≤ B*μ.real E := high
    _ = (B/m*μ.real E)*m := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left low (mul_nonneg (div_nonneg posB hm.le) measureReal_nonneg)

/-- A finite product of deleted positive star integrals. -/
theorem pinned_event (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ}
    (g : Fin d → Ω → ℝ) (hw : Integrable (fun x => ∏ j, g j x) μ)
    {m B : ℝ} (hm : 0<m) (lo : ∀ j x, m ≤ g j x) (hi : ∀ j x, g j x ≤ B)
    (E : Set Ω) :
    (∫ x in E, ∏ j, g j x ∂μ)/(∫ x, ∏ j, g j x ∂μ) ≤ (B/m)^d * μ.real E := by
  rw [div_pow]
  apply normalized_tilt μ _ hw (pow_pos hm _)
  · intro x
    simpa using Finset.prod_le_prod (s := (Finset.univ : Finset (Fin d)))
      (f := fun _ => m) (g := fun i => g i x) (by intros; exact hm.le) (fun i _ => lo i x)
  · intro x
    simpa using Finset.prod_le_prod (s := (Finset.univ : Finset (Fin d)))
      (f := fun i => g i x) (g := fun _ => B) (fun i _ => hm.le.trans (lo i x)) (fun i _ => hi i x)

/-- Two-sided small-field Chernoff bound at a chosen admissible tilt. -/
theorem reference_tail (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    {u t V : ℝ} (ht : 0 ≤ t)
    (hp : Integrable (fun x => exp (t*X x)) μ)
    (hn : Integrable (fun x => exp (-t*X x)) μ)
    (cp : cgf X μ t ≤ V*t^2) (cn : cgf X μ (-t) ≤ V*t^2) :
    μ.real {x | u ≤ |X x|} ≤ 2*exp (-t*u+V*t^2) := by
  have he : {x | u ≤ |X x|} = {x | u ≤ X x} ∪ {x | X x ≤ -u} := by
    ext x; simp only [mem_setOf_eq, mem_union, le_abs]; apply or_congr Iff.rfl; constructor <;> intro h <;> linarith
  rw [he]
  have hp' := measure_ge_le_exp_cgf (X := X) u ht hp
  have hn' := measure_le_le_exp_cgf (X := X) (-u) (neg_nonpos.mpr ht) hn
  have p := hp'.trans (exp_le_exp.mpr (show -t*u+cgf X μ t ≤ -t*u+V*t^2 by linarith))
  have n := hn'.trans (exp_le_exp.mpr (show - -t * -u+cgf X μ (-t) ≤ -t*u+V*t^2 by linarith))
  linarith only [p,n,measureReal_union_le (μ := μ) {x | u ≤ X x} {x | X x ≤ -u}]

/-- Integrating the excess over the crossover scale needs one unit of
additional tail area. Parameters may already include the factor of two
from the two signs in the reference-law tail. -/
theorem surface_second_moment (ν : Measure Ω) [IsProbabilityMeasure ν] (X : Ω → ℝ)
    {a S : ℝ} (ha : 0<a) (hS : 0 ≤ S) (hX : Integrable (fun x => X x ^ 2) ν)
    (tail : ∀ v : ℝ, 0 ≤ v → ν.real {x | a*v < X x ^ 2} ≤ exp (S-v)) :
    (∫ x, X x ^ 2 ∂ν) ≤ a*(S+1) := by
  let Z (x : Ω) := max (X x ^ 2 / a - S) 0
  have hz : Integrable Z ν := (hX.div_const a |>.sub (integrable_const S)).sup (integrable_const 0)
  have htail (u : ℝ) (hu : 0<u) : ν.real {x | u < Z x} ≤ exp (-u) := by
    have he : {x | u < Z x} = {x | a*(S+u) < X x ^ 2} := by
      ext x
      simp only [Set.mem_setOf_eq, Z, lt_max_iff, not_lt.mpr hu.le, or_false, lt_sub_iff_add_lt,
        lt_div_iff₀ ha]
      rw [add_comm, mul_comm]
    rw [he]
    simpa using tail (S+u) (by linarith)
  have hZmean : (∫ x, Z x ∂ν) ≤ 1 := by
    rw [hz.integral_eq_integral_meas_lt (ae_of_all _ fun _ => le_max_right _ _)]
    rw [← integral_exp_neg_Ioi_zero]
    apply integral_mono_of_nonneg
    · exact ae_of_all _ fun _ => measureReal_nonneg
    · exact integrableOn_exp_neg_Ioi 0
    · exact ae_restrict_of_forall_mem measurableSet_Ioi htail
  have point (x : Ω) : X x ^ 2 ≤ a*(S+Z x) := by
    have h : X x ^ 2/a - S ≤ Z x := le_max_left ..
    apply (div_le_iff₀ ha).1 (show X x ^ 2/a ≤ S+Z x by linarith) |>.trans_eq
    ring
  have h := integral_mono hX (((integrable_const S).add hz).const_mul a) point
  change (∫ x, X x ^ 2 ∂ν) ≤ ∫ x, a*(S+Z x) ∂ν at h
  rw [MeasureTheory.integral_const_mul, integral_add (integrable_const S) hz] at h
  simpa using h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hZmean) ha.le)

end AKLT.DiamondBoundary
