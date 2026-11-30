/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondBoundary
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! Direct transfer of a linear-spin moment bound through the exponential
boundary cost. The chosen moment order is the number of deleted stars plus one. -/
namespace AKLT.DiamondSurfaceMoment
open MeasureTheory
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

theorem of_moment (ν : Measure Ω) [IsProbabilityMeasure ν] (X : Ω → ℝ) (d : ℕ)
    (A B : ℝ) (hA : 1≤A) (hB : 0≤B)
    (intX : Integrable (fun x => X x^2) ν)
    (intPow : Integrable (fun x => (X x^2)^(d+1)) ν)
    (moment : (∫ x, (X x^2)^(d+1) ∂ν) ≤ A^d*((d+1:ℝ)*B)^(d+1)) :
    (∫ x, X x^2 ∂ν) ≤ A*(d+1:ℝ)*B := by
  have hAn := zero_le_one.trans hA
  have jensen := (convexOn_pow (𝕜 := ℝ) (d+1)).map_integral_le
    (μ := ν) (f := fun x => X x^2) (by fun_prop) isClosed_Ici
    (ae_of_all _ (fun x => sq_nonneg (X x))) intX intPow
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) (by positivity)
  refine (jensen.trans moment).trans ?_
  rw [mul_assoc,mul_pow A]
  have hp : A^d ≤ A^(d+1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (pow_nonneg hAn d) hA
  exact mul_le_mul_of_nonneg_right hp (by positivity)

theorem transfer (μ ν : Measure Ω) [IsProbabilityMeasure ν] (X : Ω → ℝ) (d : ℕ)
    (A B : ℝ) (hA : 1 ≤ A) (hB : 0 ≤ B)
    (dom : ν ≤ ENNReal.ofReal (A^d) • μ)
    (intX : Integrable (fun x => X x^2) ν)
    (intPow : Integrable (fun x => (X x^2)^(d+1)) μ)
    (moment : (∫ x, (X x^2)^(d+1) ∂μ) ≤ ((d+1:ℝ)*B)^(d+1)) :
    (∫ x, X x^2 ∂ν) ≤ A*(d+1:ℝ)*B := by
  have hAn : 0≤A := le_trans zero_le_one hA
  have intDom := intPow.smul_measure (c := ENNReal.ofReal (A^d)) ENNReal.ofReal_ne_top
  have hJ := (convexOn_pow (𝕜 := ℝ) (d+1)).map_integral_le
    (μ := ν) (f := fun x => X x^2) (by fun_prop) isClosed_Ici
    (ae_of_all _ (fun x => sq_nonneg (X x))) intX (intDom.mono_measure dom)
  have hMono := integral_mono_measure dom (ae_of_all _ (fun x => pow_nonneg (sq_nonneg (X x)) (d+1))) intDom
  rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hAn _), smul_eq_mul] at hMono
  have hPow : A^d ≤ A^(d+1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (pow_nonneg hAn d) hA
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) (by positivity)
  calc
    _ ≤ ∫ x, (X x^2)^(d+1) ∂ν := hJ
    _ ≤ _ := hMono
    _ ≤ A^(d+1) * ((d+1:ℝ)*B)^(d+1) :=
      mul_le_mul hPow moment (integral_nonneg fun x => pow_nonneg (sq_nonneg _) _) (pow_nonneg hAn _)
    _ = _ := by rw [←mul_pow,mul_assoc]

end
end AKLT.DiamondSurfaceMoment
