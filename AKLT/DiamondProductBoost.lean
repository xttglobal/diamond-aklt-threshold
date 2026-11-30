/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondBoostArea
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! The product-area change of variables for independent boosts at finitely many sites. -/
namespace AKLT.DiamondProductBoost
open MeasureTheory DiamondStars DiamondLorentz
noncomputable section

def jac (i : Fin 3) (b : ℝ) (s : Spin) := (D i b s^2)⁻¹
theorem jac_pos (i : Fin 3) (b : ℝ) (s : Spin) : 0<jac i b s := inv_pos.mpr (sq_pos_of_pos (Dpos ..))
theorem jac_cont (i : Fin 3) (b : ℝ) : Continuous (jac i b) :=
  ((continuous_D i b).pow 2).inv₀ (fun s => pow_ne_zero _ (Dpos ..).ne')

private def tilted (i : Fin 3) (b : ℝ) := area.withDensity (fun s => ENNReal.ofReal (jac i b s))

private theorem mass_set (i : Fin 3) (b : ℝ) {s : Set Spin} (hs : MeasurableSet s) :
    tilted i b s=ENNReal.ofReal (∫ x in s, jac i b x ∂area) := by
  rw [tilted,withDensity_apply _ hs]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((jac_cont i b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ae_of_all _ fun _ => (jac_pos ..).le)).symm

private instance (i : Fin 3) (b : ℝ) : IsProbabilityMeasure (tilted i b) := ⟨by
  rw [mass_set i b MeasurableSet.univ,Measure.restrict_univ]
  have h := DiamondBoostArea.substitution i b (1 : C(Spin,ℝ))
  simpa only [ContinuousMap.one_apply,mul_one,integral_const,probReal_univ,one_smul,
    ENNReal.ofReal_one,jac] using congrArg ENNReal.ofReal h⟩

private theorem single (i : Fin 3) (b : ℝ) :
    MeasurePreserving (boost i b) (tilted i b) area := by
  refine ⟨(continuous_boost i b).measurable,ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  rw [integral_map (continuous_boost i b).measurable.aemeasurable f.continuous.aestronglyMeasurable]
  unfold tilted
  rw [integral_withDensity_eq_integral_toReal_smul (jac_cont i b).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (jac_pos i b _).le,smul_eq_mul]
  exact DiamondBoostArea.substitution i b ⟨f,f.continuous⟩

variable {V : Type*} [Fintype V]
private def weight (i : Fin 3) (b : V → ℝ) (s : V → Spin) := ∏ x, jac i (b x) (s x)
private theorem wcont (i : Fin 3) (b : V → ℝ) : Continuous (weight i b) :=
  continuous_finsetProd _ fun x _ => (jac_cont i (b x)).comp (continuous_apply x)
private theorem wpos (i : Fin 3) (b : V → ℝ) (s : V → Spin) : 0<weight i b s :=
  Finset.prod_pos fun _ _ => jac_pos ..

private theorem product_tilted (i : Fin 3) (b : V → ℝ) :
    Measure.pi (fun x => tilted i (b x)) =
      (Measure.pi (fun _ : V => area)).withDensity (fun s => ENNReal.ofReal (weight i b s)) := by
  apply Measure.pi_eq
  intro t ht
  rw [withDensity_apply _ (MeasurableSet.univ_pi ht),
    ←ofReal_integral_eq_lintegral_ofReal ((wcont i b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ae_of_all _ fun s => (wpos i b s).le),Measure.restrict_pi_pi]
  unfold weight
  rw [integral_fintype_prod_eq_prod,ENNReal.ofReal_prod_of_nonneg (fun x _ => integral_nonneg (fun _ => (jac_pos ..).le))]
  exact Finset.prod_congr rfl fun x _ => (mass_set i (b x) (ht x)).symm

theorem substitution (i : Fin 3) (b : V → ℝ) (F : C(V → Spin,ℝ)) :
    (∫ s, (∏ x, jac i (b x) (s x))*F (fun x => boost i (b x) (s x)) ∂Measure.pi (fun _ => area)) =
      ∫ s, F s ∂Measure.pi (fun _ => area) := by
  have mp := measurePreserving_pi _ _ (fun x : V => single i (b x))
  have eq := integral_map mp.aemeasurable F.continuous.aestronglyMeasurable
  rw [mp.map_eq,product_tilted,integral_withDensity_eq_integral_toReal_smul (wcont i b).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at eq
  have round (s : V → Spin) : (ENNReal.ofReal (weight i b s)).toReal=weight i b s := ENNReal.toReal_ofReal (wpos i b s).le
  simp only [round,smul_eq_mul] at eq
  exact eq.symm

end
end AKLT.DiamondProductBoost
