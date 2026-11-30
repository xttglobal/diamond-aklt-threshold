/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondPermutationAverage

/-! Penalizing the fraction of unequal incident pairs allows a single
approximate maximization on a finite torus to replace iteration of the random slab fold. -/
namespace AKLT.DiamondPressureMaximum
open DiamondPermutationAverage
noncomputable section

theorem bound {C T : Type*} [Nonempty C] [Fintype T] [Nonempty T]
    (step : C → T → C) (P D : C → ℝ) (Dmax surface defect penalty base err K η : ℝ)
    (hpenalty : 0<penalty) (hK : 0≤K) (hη : 0<η) (range : ∀ c, 0≤D c ∧ D c≤Dmax)
    (pressure : ∀ c, P c ≤ avg (P ∘ step c)+surface)
    (collapse : ∀ c, avg (D ∘ step c) ≤ (5/6:ℝ)*D c+defect)
    (blocks : ∀ c, P c ≤ base+err+K*D c) :
    ∀ c, P c≤base+err+K*(6*((surface+η)/penalty+defect))+penalty*Dmax+η := by
  classical
  let F (c : C) := P c-penalty*D c
  have bdd : BddAbove (Set.range F) := by
    refine ⟨base+err+K*Dmax,?_⟩
    rintro _ ⟨c,rfl⟩
    dsimp only [F]
    linarith only [blocks c,mul_le_mul_of_nonneg_left (range c).2 hK,mul_nonneg hpenalty.le (range c).1]
  obtain ⟨_,⟨m,rfl⟩,hm⟩ := exists_lt_of_lt_csSup (Set.range_nonempty F)
    (sub_lt_self (sSup (Set.range F)) hη)
  have opt (c : C) : F c≤F m+η := by linarith only [le_csSup bdd (Set.mem_range_self c),hm]
  have h := avg_mono (fun t : T => opt (step m t))
  rw [avg_const] at h
  have linear : avg (fun t => F (step m t))=avg (P ∘ step m)-penalty*avg (D ∘ step m) := by
    simp [avg,F,Function.comp_def,Finset.sum_sub_distrib,←Finset.mul_sum]; ring
  rw [linear] at h
  have p := pressure m
  have d := mul_le_mul_of_nonneg_left (collapse m) hpenalty.le
  have small : D m≤6*((surface+η)/penalty+defect) := by
    apply (mul_le_mul_iff_of_pos_right hpenalty).mp
    dsimp only [F] at h
    rw [mul_assoc,add_mul,div_mul_cancel₀ _ hpenalty.ne']
    linarith only [p,h,d]
  intro c
  have hc := opt c
  have low := blocks m
  have dc := mul_le_mul_of_nonneg_left (range c).2 hpenalty.le
  dsimp only [F] at hc
  linarith only [hc,low,dc,mul_nonneg hpenalty.le (range m).1,mul_le_mul_of_nonneg_left small hK]

end
end AKLT.DiamondPressureMaximum
