/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondTorusPermutations

/-! The translation and direction averages of an arbitrary pair of
incident labels. Ordered distinct direction pairs have cardinality 12
on each of the two diamond sublattices. -/
namespace AKLT.DiamondPermutationAverage
open DiamondTorusPermutations
noncomputable section

def avg {I : Type*} [Fintype I] (F : I → ℝ) := (∑ x, F x)/(Fintype.card I:ℝ)
theorem avg_const {I : Type*} [Fintype I] [Nonempty I] (x : ℝ) : avg (fun _ : I => x)=x := by
  simp [avg,Fintype.card_ne_zero]
theorem avg_add {I : Type*} [Fintype I] (F G : I → ℝ) :
    avg (fun x => F x+G x)=avg F+avg G := by simp [avg,Finset.sum_add_distrib,add_div]
theorem avg_mono {I : Type*} [Fintype I] {F G : I → ℝ} (h : ∀ i, F i≤G i) : avg F≤avg G :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)
theorem avg_perm {I : Type*} [Fintype I] (e : I ≃ I) (F : I → ℝ) : avg (fun x => F (e x))=avg F := by
  unfold avg; rw [e.sum_comp]
theorem avg_sum {I K : Type*} [Fintype I] [Fintype K] (F : I → K → ℝ) :
    avg (fun x => ∑ k, F x k)=∑ k, avg (fun x => F x k) := by
  simp only [avg,←Finset.sum_div]; rw [Finset.sum_comm]

private theorem carries (i j u v : Labels) (h : i≠j) (h' : u≠v) :
    ∃ e : Equiv.Perm Labels, e i=u ∧ e j=v := by
  let f := Equiv.swap i u
  have hf : f i=u := Equiv.swap_apply_left ..
  have ne : f j≠u := fun a => h (f.injective (hf.trans a.symm))
  refine ⟨f.trans (Equiv.swap (f j) v),?_,?_⟩
  · simp [hf,Equiv.swap_apply_of_ne_of_ne ne.symm h']
  · simp

theorem pair_average (F : Labels → Labels → ℝ) (zero : ∀ i, F i i=0)
    (i j : Labels) (ne : i≠j) :
    avg (fun e : Equiv.Perm Labels => F (e i) (e j))=(∑ a, ∑ b, F a b)/12 := by
  let A (u v : Labels) := avg (fun e : Equiv.Perm Labels => F (e u) (e v))
  have eq (u v : Labels) (hne : u≠v) : A u v=A i j := by
    obtain ⟨e,hu,hv⟩ := carries i j u v ne hne
    let perm := Equiv.mulRight e
    simpa only [A,perm,Function.comp_apply,Equiv.coe_mulRight,Equiv.Perm.coe_mul,hu,hv] using
      avg_perm perm (fun f : Equiv.Perm Labels => F (f i) (f j))
  have all (u v : Labels) : A u v=if u=v then 0 else A i j := by
    by_cases h : u=v
    · subst v; simp [A,zero,avg]
    · simp [h,eq u v h]
  have reindex (e : Equiv.Perm Labels) : (∑ a, ∑ b, F (e a) (e b))=∑ a, ∑ b, F a b := by
    calc
      _ = ∑ a, ∑ b, F (e a) b := Finset.sum_congr rfl (fun a _ => Equiv.sum_comp e (F (e a)))
      _ = _ := Equiv.sum_comp e (fun a => ∑ b, F a b)
  have total : (∑ a, ∑ b, A a b)=∑ a, ∑ b, F a b := by
    simp only [A,←avg_sum,reindex,avg_const]
  have cnt : (∑ u, ∑ v, A u v)=∑ u : Labels, ∑ v : Labels, (if u=v then 0 else A i j) :=
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => all u v
  have twelve : (∑ u : Labels, ∑ v : Labels, (if u=v then 0 else A i j))=12*A i j := by
    have row (u : Labels) : (∑ v : Labels, (if u=v then 0 else A i j))=3*A i j := by
      have erase (v : Labels) : (if u=v then 0 else A i j)=A i j-(if u=v then A i j else 0) := by
        by_cases h : u=v <;> simp [h]
      simp only [erase,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      simp <;> ring
    simp only [row,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] <;> ring
  change A i j=_
  linarith only [cnt,total,twelve]

variable {L : ℕ} {J : Type*} [DecidableEq J]
def incident (c : G L → Labels → J) (b : Bool) (p : G L) (i : Labels) :=
  c (if b then p-delta L i else p) i
def mismatch (c : G L → Labels → J) (b : Bool) (p : G L) (i j : Labels) : ℝ :=
  if incident c b p i=incident c b p j then 0 else 1
def disagreement (c : G L → Labels → J) (b : Bool) :=
  (∑ i, ∑ j, avg (fun p => mismatch c b p i j))/12

theorem incident_map (σ : Equiv.Perm Labels) (t : G L) (c : G L → Labels → J) (b : Bool)
    (p : G L) (i : Labels) :
    incident (transformed σ t c) b p i=incident c b (siteAction σ t b p) (σ i) := by
  cases b
  · rfl
  · change c (siteAction σ t false (p-delta L i)) (σ i)=c (siteAction σ t true p-delta L (σ i)) (σ i)
    have h := site_edge σ t (p-delta L i) i
    rw [sub_add_cancel] at h
    rw [h,add_sub_cancel_right]

theorem random_pair (c : G L → Labels → J) (b : Bool) (p : G L) (i j : Labels) (ne : i≠j) :
    avg (fun σ : Equiv.Perm Labels => avg (fun t : G L => mismatch (transformed σ t c) b p i j)) =
      disagreement c b := by
  have eq (σ : Equiv.Perm Labels) : avg (fun t : G L => mismatch (transformed σ t c) b p i j) =
      avg (fun x => mismatch c b x (σ i) (σ j)) := by
    have h (t : G L) : mismatch (transformed σ t c) b p i j =
        mismatch c b (action σ b p+t) (σ i) (σ j) := by simp only [mismatch,incident_map,siteAction,Equiv.trans_apply,Equiv.coe_addRight]
    simp_rw [h]
    exact avg_perm (Equiv.addLeft (action σ b p)) (fun x => mismatch c b x (σ i) (σ j))
  simp_rw [eq]
  exact pair_average (fun u v => avg (fun x => mismatch c b x u v)) (fun u => by simp [mismatch,avg]) i j ne

end
end AKLT.DiamondPermutationAverage
