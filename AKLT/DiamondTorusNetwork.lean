/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondNetworkIntegral
import AKLT.DiamondTorusLaw

/-! The uniform zero-free neighbourhood on ordinary physical tori,
with M copies of each of the four oriented bonds. -/
namespace AKLT.DiamondTorusNetwork
open MeasureTheory DiamondStars DiamondTorusLaw
noncomputable section

def destinations (L M : ℕ) (i : Fin (4*M)) : Cell L ≃ Cell L :=
  Equiv.addRight (modCell L (DiamondWalk.offset (finProdFinEquiv.symm i).1))

def integral (L M : ℕ) (w : Site L → C(Spin,ℂ)) :=
  ∫ s : Site L → Spin, (∏ v, w v (s v)) * ∏ p : Cell L, ∏ i : Fin 4,
    (kernel (s (p,false)) (s (p+modCell L (DiamondWalk.offset i),true)) : ℂ)^M ∂base L

theorem physical (L M : ℕ) (w : Site L → C(Spin,ℂ)) :
    DiamondNetworkIntegral.partition (destinations L M) w=integral L M w := by
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s
  dsimp only
  apply congrArg (fun z : ℂ => (∏ v, w v (s v))*z)
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro p _
  rw [← (finProdFinEquiv (m := 4) (n := M)).prod_comp,Fintype.prod_prod_type]
  simp [destinations]

def biased (M : ℕ) (δ : ℝ) : C(Spin,ℂ) :=
  ⟨fun s => (DiamondGibbs.bias M δ s:ℂ), Complex.continuous_ofReal.comp
    ((DiamondGibbs.bias_continuous M).comp (continuous_const.prodMk continuous_id))⟩

theorem at_bias (L M : ℕ) (δ : ℝ) :
    integral L M (fun _ => biased M δ)=(Z L M δ:ℂ) := by
  unfold integral Z energy
  rw [←integral_complex_ofReal]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s => by
    simp only [Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_pow,biased,ContinuousMap.coe_mk]
    rw [mul_comm]

theorem uniform (M : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∃ η : ℝ, 0<η ∧ ∀ L : ℕ, ∀ w : Site L → C(Spin,ℂ),
      (∀ v, dist (w v) (biased M δ)<η) → integral L M w ≠ 0 := by
  obtain ⟨r,hr,hr'⟩ := exists_between (Real.one_lt_exp_iff.mpr hδ)
  obtain ⟨η,hη,hn⟩ := DiamondNetworkIntegral.weights_stable M hr hr'
  refine ⟨η,hη,fun L w near => ?_⟩
  rw [←physical]
  exact hn (destinations L M) w near

end
end AKLT.DiamondTorusNetwork
