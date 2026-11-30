/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondTorusLaw

/-! Complex expectations on the ordinary tori and injectivity of their
quotient maps on each fixed finite set for sufficiently large periods. -/
namespace AKLT.DiamondFiniteExpectation
open MeasureTheory DiamondStars DiamondTorusLaw Filter
noncomputable section

theorem finite_complex (L M : ℕ) (δ : ℝ) (f : (Site L → Spin) → ℂ) :
    (∫ s, f s ∂finiteLaw L M δ) =
      (∫ s, (energy L M δ s:ℂ)*f s ∂base L)/(DiamondTorusLaw.Z L M δ:ℂ) := by
  change ∫ s, f s ∂(ENNReal.ofReal (DiamondTorusLaw.Z L M δ)⁻¹ •
    (base L).withDensity (fun s => ENNReal.ofReal (energy L M δ s))) = _
  rw [integral_smul_measure,integral_withDensity_eq_integral_toReal_smul
    ((energy_continuous L M δ).measurable.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal,energy_nonneg,(Z_pos L M δ).le,Complex.real_smul,div_eq_inv_mul]

theorem complex_periodic (L M : ℕ) (δ : ℝ) (f : C(DiamondWalk.Site → Spin,ℂ)) :
    (∫ s, f s ∂law L M δ)=
      (∫ s, (energy L M δ s:ℂ)*f (periodic L s) ∂base L)/(DiamondTorusLaw.Z L M δ:ℂ) := by
  rw [law,ProbabilityMeasure.toMeasure_map,integral_map (periodic_continuous L).aemeasurable
    f.continuous.aestronglyMeasurable]
  exact finite_complex ..

private theorem separates (a b : ℤ) : ∀ᶠ L : ℕ in atTop, (a:ZMod (L+1))=(b:ZMod (L+1)) → a=b := by
  filter_upwards [eventually_ge_atTop (b-a).natAbs] with L h eq
  by_contra hn
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b (L+1)).mp eq
  have le := Int.natAbs_le_of_dvd_ne_zero dvd (sub_ne_zero.mpr (Ne.symm hn))
  simp only [Int.natAbs_natCast] at le
  omega

theorem eventually_injective (V : Finset DiamondWalk.Site) :
    ∀ᶠ L : ℕ in atTop, Function.Injective (fun v : V => quotient L v.val) := by
  change ∀ᶠ L : ℕ in atTop, ∀ x y : V, quotient L x.val=quotient L y.val → x=y
  apply eventually_all.mpr
  intro x
  apply eventually_all.mpr
  intro y
  filter_upwards [separates x.val.1.1 y.val.1.1,separates x.val.1.2.1 y.val.1.2.1,
    separates x.val.1.2.2 y.val.1.2.2] with L a b c e
  exact Subtype.ext (Prod.ext (Prod.ext (a (congrArg (fun s : Site L => s.1.1) e))
    (Prod.ext (b (congrArg (fun s : Site L => s.1.2.1) e))
      (c (congrArg (fun s : Site L => s.1.2.2) e)))) (congrArg (fun v : Site L => v.2) e))

end
end AKLT.DiamondFiniteExpectation
