/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondPhysicalVariance
import AKLT.DiamondQuantumLimit
import AKLT.DiamondPositiveField

/-! Ordered physical states of the diamond lattice. The volume
limit is taken at a fixed positive field before the field tends to zero.
The field selects the positive axial moment. -/
namespace AKLT.DiamondPhysicalOrder
open Filter MeasureTheory DiamondWalk DiamondCurrent DiamondGibbsLimit DiamondStars DiamondState
open scoped Topology
noncomputable section
abbrev Config := Site → Spin

private def coordinate (x : Site) (i : Fin 3) : C(Config,ℝ) :=
  ⟨fun s => (s x).val i,by fun_prop⟩

private theorem lower {M : ℕ} {δ : ℝ} (hd : 0<δ) {vol : ℕ → ℕ} {μ : Law}
    (hm : Tendsto (fun n => DiamondTorusLaw.law (vol n) M δ) atTop (𝓝 μ)) :
    -Real.tanh δ/(2*(1-Real.tanh δ))≤∫ s, coordinate origin 2 s ∂μ := by
  apply ge_of_tendsto (DiamondWeakTestBounds.weak hm (coordinate origin 2))
  apply Eventually.of_forall
  intro n
  rw [DiamondWeakTestBounds.periodic_integral]
  exact DiamondPositiveField.finite_lower (vol n) M hd _

theorem orderedStates : OrderedStates := by
  intro M hM
  let δ (n : ℕ) := 1/((n:ℝ)+1)
  have pos (n : ℕ) : 0<δ n := by dsimp [δ]; positivity
  have zero : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨ν,μ,v,φ,volume,_,hm,hδ⟩ := DiamondTorusLaw.successive_limits M δ zero
  let a := δ ∘ φ
  let laws := μ ∘ φ
  have seq (k : ℕ) : StrictMono (v (φ k)) ∧
      Tendsto (fun n => DiamondTorusLaw.law (v (φ k) n) M (a k)) atTop (𝓝 (laws k)) := volume (φ k)
  obtain ⟨ω,ff,tr,moment⟩ := DiamondQuantumLimit.physical seq hm hδ
  let m := ∫ s, coordinate origin 2 s ∂ν
  have floor := DiamondMagnetizationLimit.moment_floor M origin hm hδ
    (fun n => DiamondPhysicalVariance.root (pos (φ n)) (seq n).1 (seq n).2)
  have horizontal (i : Fin 3) (hi : i≠2) : (∫ s : Config, (s origin).val i ∂ν)=0 :=
    DiamondMagnetizationLimit.horizontal_limit hm origin i (fun k =>
      DiamondMagnetizationLimit.horizontal_limit (seq k).2 origin i (fun n =>
        DiamondMagnetizationLimit.horizontal _ M (a k) origin i hi))
  have floor_m : 1-4*green/(4*M+2)≤m^2 := by
    simpa only [Fin.sum_univ_three,horizontal 0 (by decide),horizontal 1 (by decide),
      zero_pow (by decide : 2≠0),zero_add,m,coordinate,ContinuousMap.coe_mk] using floor
  have signlim : Tendsto (fun n => -Real.tanh (a n)/(2*(1-Real.tanh (a n)))) atTop (𝓝 0) := by
    have tanh_cont := DiamondMagnetizationLimit.tanh_cont
    have c : ContinuousAt (fun t => -Real.tanh t/(2*(1-Real.tanh t))) 0 := by
      exact tanh_cont.continuousAt.neg.div (continuousAt_const.mul (continuousAt_const.sub tanh_cont.continuousAt)) (by norm_num)
    simpa [a,Function.comp_def] using c.tendsto.comp hδ
  have nonneg : 0≤m := le_of_tendsto_of_tendsto' signlim (DiamondWeakTestBounds.weak hm (coordinate origin 2))
    (fun n => lower (pos (φ n)) (seq n).2)
  have mpos : 0<m := lt_of_le_of_ne nonneg (fun eq => by
    have e := (moment_floor_pos M hM).trans_le floor_m
    rw [←eq] at e
    norm_num at e)
  refine ⟨ω,m,ff,tr,mpos,floor_m,?_⟩
  intro x
  rw [moment]
  congr 1
  let U : C(Spin,ℝ) := ⟨fun s => s.val 2,by fun_prop⟩
  apply DiamondTorusMeans.infinite (U := U)
  · intro t
    exact DiamondTorusLaw.invariant_limit _ hm (fun k => DiamondTorusLaw.invariant_limit _ (seq k).2
      (fun n => DiamondTorusLaw.translation _ _ _ t))
  · exact DiamondTorusLaw.invariant_limit _ hm (fun k => DiamondTorusLaw.invariant_limit _ (seq k).2
      (fun n => DiamondTorusLaw.inversion _ _ _))

end
end AKLT.DiamondPhysicalOrder
