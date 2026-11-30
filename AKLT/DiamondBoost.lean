/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondCoherent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Polar-coordinate change of variables for the diagonal spinor boost.
The inverse-square Jacobian supplies the two extra powers in the biased
spin weight. -/
namespace AKLT.DiamondBoost
open MeasureTheory
noncomputable section

def D (a b t : ℝ) := a*t+b*(1-t)
def project (a b t : ℝ) := a*t / D a b t

private theorem Dpos {a b t : ℝ} (ha : 0<a) (hb : 0<b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < D a b t := by
  by_cases h : t=0
  · simp [D,h,hb]
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (lt_of_le_of_ne ht.1 (Ne.symm h)))
      (mul_nonneg hb.le (sub_nonneg.mpr ht.2))

theorem derivative {a b t : ℝ} (ha : 0<a) (hb : 0<b) (hab : a*b=1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt (project a b) ((D a b t)^2)⁻¹ t := by
  have h1 := (hasDerivAt_id t).const_mul a
  have h2 := (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t))).const_mul b
  have hh := h1.div (h1.add h2) (Dpos ha hb ht).ne'
  change HasDerivAt (project a b) ((a * 1 * D a b t - (a*t)*(a*1+b*(0-1))) / D a b t^2) t at hh
  convert hh using 1
  change (D a b t ^ 2)⁻¹ = _
  have hz := (Dpos ha hb ht).ne'
  field_simp [hz]
  unfold D
  linear_combination -hab

theorem height_substitution {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a*b=1)
    (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0:ℝ)..1, (D a b t ^ 2)⁻¹ * f (project a b t)) = ∫ t in (0:ℝ)..1, f t := by
  have hc : ContinuousOn (fun t => (D a b t ^ 2)⁻¹) (Set.uIcc (0:ℝ) 1) := by
    apply ContinuousOn.inv₀
    · unfold D; fun_prop
    · intro t ht
      exact pow_ne_zero _ (Dpos ha hb (by simpa using ht)).ne'
  have h := intervalIntegral.integral_deriv_smul_comp
    (fun t ht => derivative ha hb hab (by simpa using ht)) hc hf
  simpa [project,D,ha.ne',hb.ne',Function.comp_def,smul_eq_mul] using h

theorem biased_monomial {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a*b=1) (p q : ℕ) :
    (a^p*b^q) * (∫ t : ℝ in 0..1, (D a b t ^ (p+q+2))⁻¹ * t^p*(1-t)^q) =
      ∫ t : ℝ in 0..1, t^p * (1-t)^q := by
  rw [← height_substitution ha hb hab (fun t => t^p*(1-t)^q) (by fun_prop),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  have hn := (Dpos ha hb (show t ∈ Set.Icc (0:ℝ) 1 by simpa using ht)).ne'
  have complement : 1 - project a b t = b*(1-t) / D a b t := by
    unfold project
    field_simp [hn]
    unfold D
    ring
  dsimp only
  rw [complement]
  simp only [project,div_pow,mul_pow,pow_add]
  field_simp

end
end AKLT.DiamondBoost
