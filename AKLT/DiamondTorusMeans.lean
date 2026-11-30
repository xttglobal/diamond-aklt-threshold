/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondFiniteExpectation

/-! One-site laws are the same on both sublattices by translations and
the inversion interchanging A and B. -/
namespace AKLT.DiamondTorusMeans
open MeasureTheory DiamondTorusLaw DiamondStars
noncomputable section

theorem finite (L M : ℕ) (δ : ℝ) (U : Spin → ℝ) (v : Site L) :
    (∫ s : Site L → Spin, U (s v) ∂finiteLaw L M δ)=∫ s : Site L → Spin, U (s (0,false)) ∂finiteLaw L M δ := by
  rcases v with ⟨x,b⟩
  have e := finite_shift_invariant L M δ x (fun s => U (s (0,b)))
  simp only [Function.comp_apply,shift,Equiv.prodCongr_apply,Prod.map_apply,Equiv.coe_addRight,zero_add,Equiv.refl_apply] at e
  refine e.trans ?_
  cases b
  · rfl
  · simpa [Function.comp_apply,DiamondTorusLaw.flip] using finite_inversion L M δ (fun s => U (s (0,false)))

theorem infinite {μ : DiamondGibbsLimit.Law} (shifted : ∀ t, invariant μ (translate t))
    (flipped : invariant μ invert) (U : C(Spin,ℝ)) (v : DiamondWalk.Site) :
    (∫ s : Config, U (s v) ∂μ)=∫ s : Config, U (s (0,false)) ∂μ := by
  rcases v with ⟨x,b⟩
  let F (k : Bool) : C(DiamondWalk.Site → Spin,ℝ) := ⟨fun s => U (s (0,k)),U.continuous.comp (continuous_apply _)⟩
  have h := shifted x (F b)
  simp only [observe,F,ContinuousMap.coe_mk,Function.comp_apply,translate,zero_add] at h
  refine h.trans ?_
  cases b
  · rfl
  · simpa [observe,F,Function.comp_apply,invert] using flipped (F false)

end
end AKLT.DiamondTorusMeans
