/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondFoldCover

/-! The cut of one output sheet has at most four exceptional planes in
the two-sheet cover. Before selecting that sheet, the two longitudinal
directions of the folded star agree identically. -/
namespace AKLT.DiamondFoldAverages
open DiamondTorusPermutations DiamondPermutationAverage DiamondFoldCover
open DiamondSlabTransfer DiamondRepeatedSlab DiamondAdaptedCover DiamondPartitionCoordinates
noncomputable section
variable {n : ℕ} {J : Type*} [DecidableEq J]

theorem avg_prod {I T : Type*} [Fintype I] [Fintype T] (f : I → T → ℝ) :
    avg (fun q : I × T => f q.1 q.2)=avg (fun i => avg (f i)) := by
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,←Finset.sum_div]
  simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

theorem avg_comm {I T : Type*} [Fintype I] [Fintype T] (f : I → T → ℝ) :
    avg (fun i => avg (f i))=avg (fun t => avg (fun i => f i t)) := by
  simp only [avg,←Finset.sum_div]
  rw [Finset.sum_comm]
  ring

theorem avg_scale {I : Type*} [Fintype I] (r : ℝ) (f : I → ℝ) : avg (fun x => r*f x)=r*avg f := by
  simp only [avg,←Finset.mul_sum]; ring

theorem risk_mean (j : Labels) :
    avg (fun v : Fin 2 => avg (fun x : G n => risk v x j))≤2/(n+1:ℝ) := by
  let e : Fin 2 × G n ≃ Fin 2 × Ordinary n := (Equiv.refl _).prodCongr
    ((Equiv.addRight (-delta n j)).trans (ordinaryCell n).symm)
  let f (p : Fin 2 × Ordinary n) : ℝ := if p∈seam n then 1 else 0
  rw [←avg_prod]
  change avg (fun q : Fin 2 × G n => risk q.1 q.2 j)≤_
  have eq : (fun q : Fin 2 × G n => risk q.1 q.2 j)=f ∘ e := by
    funext p; rcases p with ⟨v,x⟩; simp [risk,f,e,Function.comp_def,sub_eq_add_neg]
  rw [eq]
  have re : avg (f ∘ e)=avg f := by simp only [avg,Function.comp_apply,Equiv.sum_comp e f,Fintype.card_congr e]
  rw [re]
  have size : Fintype.card (Fin 2 × Ordinary n)=2*(n+1)^3 := by
    simp [Ordinary,Cross,Fintype.card_prod,ZMod.card]; ring
  have sum : (∑ p, f p)=(seam n).card := by simp [f,Finset.sum_ite]
  rw [avg,sum,size]
  have card : ((seam n).card:ℝ)≤4*(n+1:ℝ)^2 := by exact_mod_cast card_seam n
  push_cast
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right card (by positivity : 0≤(n+1:ℝ))]

def output (c : G n → Labels → J) (σ : Equiv.Perm Labels) (t : G n)
    (k : DiamondCycleCut.Vertex n) (v : Fin 2) :=
  sheet (folded (lift (transformed σ t c)) k) v

private def ideal (c : G n → Labels → J) (σ : Equiv.Perm Labels) (t : G n)
    (k : DiamondCycleCut.Vertex n) (v : Fin 2) (b : Bool) (x : G n) (j : Labels) :=
  let p := point v x
  DiamondPermutationAverage.incident (transformed σ t c) b
    (project (DiamondFoldIncidence.parent k p.1,p.2)) (DiamondFoldIncidence.direction k p.1 b j)

private theorem read_clean (c : G n → Labels → J) (σ : Equiv.Perm Labels) (t : G n)
    (k : DiamondCycleCut.Vertex n) (v : Fin 2) (b : Bool) (x : G n) (j : Labels) (h : risk v x j=0) :
    DiamondPermutationAverage.incident (output c σ t k v) b x j=ideal c σ t k v b x j := by
  unfold output
  rw [sheet_read _ _ _ _ _ h,DiamondFoldIncidence.read,incident_lift]
  rfl

private theorem mismatch_bound (c : G n → Labels → J) (σ : Equiv.Perm Labels) (t : G n)
    (k : DiamondCycleCut.Vertex n) (v : Fin 2) (b : Bool) (x : G n) (i j : Labels) :
    mismatch (output c σ t k v) b x i j≤
      (if ideal c σ t k v b x i=ideal c σ t k v b x j then 0 else 1)+risk v x i+risk v x j := by
  by_cases hi : risk v x i=0 <;> by_cases hj : risk v x j=0
  · simp only [mismatch,read_clean _ _ _ _ _ _ _ _ hi,read_clean _ _ _ _ _ _ _ _ hj,hi,hj,add_zero,le_refl]
  all_goals
    unfold risk at *
    unfold mismatch
    split_ifs at * <;> norm_num at *

private theorem dir_diff (k t : DiamondCycleCut.Vertex n) (b : Bool) (i j : Labels) :
    DiamondFoldIncidence.direction k t b i=DiamondFoldIncidence.direction k t b j ↔
      i=j ∨ (i.val<2 ∧ j.val<2) := by
  fin_cases i <;> fin_cases j <;> cases b <;> simp [DiamondFoldIncidence.direction] <;> split <;> decide

theorem local_mean (c : G n → Labels → J) (k : DiamondCycleCut.Vertex n) (v : Fin 2)
    (b : Bool) (x : G n) (i j : Labels) :
    avg (fun σ : Equiv.Perm Labels => avg (fun t : G n => mismatch (output c σ t k v) b x i j))≤
        (if i=j ∨ (i.val<2 ∧ j.val<2) then 0 else disagreement c b)+risk v x i+risk v x j := by
  have le := avg_mono (fun σ => avg_mono (fun t => mismatch_bound c σ t k v b x i j))
  simp_rw [avg_add,avg_const] at le
  refine le.trans_eq ?_
  congr 2
  let p := point v x
  let a := DiamondFoldIncidence.direction k p.1 b i
  let d := DiamondFoldIncidence.direction k p.1 b j
  let y := project (DiamondFoldIncidence.parent k p.1,p.2)
  change avg (fun σ : Equiv.Perm Labels => avg (fun t : G n =>
    mismatch (transformed σ t c) b y a d))=_
  by_cases h : i=j ∨ (i.val<2 ∧ j.val<2)
  · have e : a=d := (dir_diff ..).mpr h
    rw [if_pos h,e]
    simp only [mismatch,if_true,avg_const]
  · rw [if_neg h]
    exact random_pair c b y a d (fun e => h ((dir_diff ..).mp e))

end
end AKLT.DiamondFoldAverages
