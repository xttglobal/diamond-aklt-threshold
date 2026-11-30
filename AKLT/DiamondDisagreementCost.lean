/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondFoldAverages
import AKLT.DiamondBoostDefects

/-! Counting inconsistent corners bounds the exceptional-star cost and
gives a contraction of disagreement density under one random fold. -/
namespace AKLT.DiamondDisagreementCost
open DiamondFoldAverages DiamondPermutationAverage DiamondTorusPermutations DiamondBoostDefects
noncomputable section
variable {n : ℕ} {J : Type*} [DecidableEq J]

def count (c : G n → Labels → J) := disagreement c false+disagreement c true

theorem range (c : G n → Labels → J) : 0≤count c ∧ count c≤2 := by
  have bd (b : Bool) : 0≤disagreement c b ∧ disagreement c b≤1 := by
    have l (i j : Labels) : 0≤avg (fun x => mismatch c b x i j) := by
      rw [←avg_const (I := G n) 0]
      exact avg_mono fun x => by unfold mismatch; split <;> norm_num
    have u (i j : Labels) : avg (fun x => mismatch c b x i j) ≤ (if i=j then 0 else 1) := by
      rw [←avg_const (I := G n) (if i=j then 0 else 1)]
      apply avg_mono
      intro x
      by_cases e : i=j <;> simp [mismatch,e] <;> split <;> norm_num
    have upper := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Finset.sum_le_sum
      (s := Finset.univ) (fun j _ => u i j))
    have cnt : (∑ i : Labels, ∑ j : Labels, (if i=j then 0 else 1 : ℝ))=12 := by
      have row (i : Labels) : (∑ j : Labels, (if i=j then 0 else 1 : ℝ))=3 := by
        have eq (j : Labels) : (if i=j then 0 else 1 : ℝ)=1-(if i=j then 1 else 0) := by by_cases h : i=j <;> simp [h]
        simp only [eq,Finset.sum_sub_distrib]
        norm_num
      simp only [row,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num
    rw [cnt] at upper
    exact ⟨div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => l i j) (by norm_num),
      (div_le_iff₀ (by norm_num : (0:ℝ)<12)).mpr (by simpa using upper)⟩
  exact ⟨add_nonneg (bd false).1 (bd true).1,by dsimp [count]; linarith [(bd false).2,(bd true).2]⟩

theorem cost_card (c : G n → Labels → ℝ) :
    ((bad c).card:ℝ)≤12*(Fintype.card (G n):ℝ)*count c := by
  classical
  let A x j := mismatch c false x j 3
  let B x j := mismatch c true (dest n x j) j 3
  have nn (b : Bool) (x : G n) (i j : Labels) : 0≤mismatch c b x i j := by unfold mismatch; split <;> norm_num
  have pt (x : G n) : (if x∈bad c then 1 else 0 : ℝ)≤∑ j, (A x j+B x j) := by
    by_cases hx : x∈bad c
    · rw [if_pos hx]
      have h : ¬clean c x := (Finset.mem_filter.mp hx).2
      unfold clean at h
      push_neg at h
      obtain ⟨j,h⟩ := h
      have same : (dest n x j)-delta n j=x := add_sub_cancel_right x _
      have dz : delta n 3=0 := by simp [delta,DiamondTorusLaw.modCell,DiamondWalk.offset]
      have leak : 1≤A x j+B x j := by
        dsimp [A,B,mismatch,incident]
        simp only [same,dz,sub_zero]
        split_ifs <;> simp_all
      exact leak.trans (Finset.single_le_sum (f := fun j => A x j+B x j)
        (fun j _ => add_nonneg (nn ..) (nn ..)) (Finset.mem_univ j))
    · rw [if_neg hx]
      exact Finset.sum_nonneg fun j _ => add_nonneg (nn ..) (nn ..)
  have sm := Finset.sum_le_sum (s := Finset.univ) (fun x _ => pt x)
  simp only [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter] at sm
  have perm (j : Labels) : (∑ x, B x j)=∑ x, mismatch c true x j 3 :=
    Equiv.sum_comp (Equiv.addRight (delta n j)) (fun x => mismatch c true x j 3)
  have one (b : Bool) : (∑ j, ∑ x, mismatch c b x j 3)≤12*(Fintype.card (G n):ℝ)*disagreement c b := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      Finset.single_le_sum (f := fun k => ∑ x, mismatch c b x j k)
        (fun k _ => Finset.sum_nonneg fun x _ => nn b x j k) (Finset.mem_univ 3))
    refine h.trans_eq ?_
    simp only [disagreement,avg,←Finset.sum_div]
    field_simp [Fintype.card_ne_zero]
  rw [Finset.sum_comm] at sm
  simp only [Finset.sum_add_distrib,perm] at sm
  dsimp only [A] at sm
  unfold count
  linarith only [sm,one false,one true]

abbrev Draw (n : ℕ) := DiamondCycleCut.Vertex n × Fin 2 × Equiv.Perm Labels × G n
def step (c : G n → Labels → J) (q : Draw n) := output c q.2.2.1 q.2.2.2 q.1 q.2.1

theorem collapse (c : G n → Labels → J) :
    avg (count ∘ step c)≤(5/6:ℝ)*count c+12/(n+1:ℝ) := by
  have corners (k : DiamondCycleCut.Vertex n) (b : Bool) (i j : Labels) :
      avg (fun v : Fin 2 => avg (fun σ : Equiv.Perm Labels => avg (fun t : G n => avg (fun x : G n =>
        mismatch (output c σ t k v) b x i j)))) ≤
      (if i=j ∨ (i.val<2 ∧ j.val<2) then 0 else disagreement c b)+4/(n+1:ℝ) := by
    let base := if i=j ∨ (i.val<2 ∧ j.val<2) then 0 else disagreement c b
    have sw (v : Fin 2) : avg (fun σ : Equiv.Perm Labels => avg (fun t : G n => avg (fun x : G n =>
        mismatch (output c σ t k v) b x i j))) =
        avg (fun x : G n => avg (fun σ : Equiv.Perm Labels => avg (fun t : G n => mismatch (output c σ t k v) b x i j))) := by
      simp_rw [avg_comm (I := G n) (T := G n) (fun t x => mismatch (output c _ t k v) b x i j)]
      exact avg_comm _
    simp_rw [sw]
    have le := avg_mono (fun v => avg_mono (fun x => local_mean c k v b x i j))
    simp_rw [avg_add,avg_const] at le
    have ri := risk_mean (n := n) i
    have rj := risk_mean (n := n) j
    simp only [div_eq_mul_inv] at ri rj ⊢
    linarith only [le,ri,rj]
  have site (k : DiamondCycleCut.Vertex n) (b : Bool) :
      avg (fun v : Fin 2 => avg (fun σ : Equiv.Perm Labels => avg (fun t : G n => disagreement (output c σ t k v) b))) ≤
        (5/6:ℝ)*disagreement c b+6/(n+1:ℝ) := by
    let a := disagreement c b
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Finset.sum_le_sum
      (s := Finset.univ) (fun j _ => corners k b i j))
    have mean (f : G n → Labels → J) : disagreement f b=
        (1/12:ℝ)*(∑ i, ∑ j, avg (fun x => mismatch f b x i j)) := by unfold disagreement; ring
    have cnt (z w : ℝ) : (∑ i : Labels, ∑ j : Labels,
        ((if i=j ∨ (i.val<2 ∧ j.val<2) then 0 else z)+w))=10*z+16*w := by
      let P (q : Labels × Labels) := q.1=q.2 ∨ (q.1.val<2 ∧ q.2.val<2)
      have card : (Finset.univ.filter (fun q : Labels × Labels => ¬P q)).card=10 := by decide
      rw [←Fintype.sum_prod_type (fun q : Labels × Labels => (if P q then 0 else z)+w)]
      simp only [Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,zero_add,Finset.sum_const,card,
        Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
      norm_num <;> ring
    rw [cnt] at h
    conv_lhs => simp only [mean,avg_scale,avg_sum]
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h,show 0≤(n+1:ℝ)⁻¹ by positivity]
  have every (k : DiamondCycleCut.Vertex n) :
      avg (fun v : Fin 2 => avg (fun σ : Equiv.Perm Labels => avg (fun t : G n => count (output c σ t k v))))≤
        (5/6:ℝ)*count c+12/(n+1:ℝ) := by
    simp only [count,avg_add]
    have A := site k false
    have B := site k true
    simp only [div_eq_mul_inv] at A B ⊢
    linarith only [A,B]
  let F (k : DiamondCycleCut.Vertex n) (v : Fin 2) (σ : Equiv.Perm Labels) (t : G n) := count (output c σ t k v)
  change avg (fun q : Draw n => F q.1 q.2.1 q.2.2.1 q.2.2.2)≤_
  rw [avg_prod (fun k (q : Fin 2 × Equiv.Perm Labels × G n) => F k q.1 q.2.1 q.2.2)]
  have two (k) (v : Fin 2) := avg_prod (F k v)
  have three (k) := avg_prod (fun v (q : Equiv.Perm Labels × G n) => F k v q.1 q.2)
  simp_rw [three,two]
  exact (avg_mono every).trans_eq (avg_const _)

end
end AKLT.DiamondDisagreementCost
