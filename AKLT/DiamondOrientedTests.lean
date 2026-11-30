/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondVariance

/-! Express an antisymmetric finitely supported test by its values at
the A endpoints. Each physical bond has one A endpoint and one B endpoint. -/
namespace AKLT.DiamondOrientedTests
open DiamondWalk DiamondCurrent DiamondVariance
noncomputable section

private def endpoint (j : Label) (p : Cell) (b : Bool) : Site :=
  if b then next (p,false) j else (p,false)
private def start (j : Label) (v : Site) : Cell := if v.2 then (next v j).1 else v.1
private theorem begin_end (j : Label) (p : Cell) (b : Bool) : start j (endpoint j p b)=p := by
  cases b <;> simp [start,endpoint,next]
private theorem end_side (j : Label) (p : Cell) (b : Bool) : (endpoint j p b).2=b := by
  cases b <;> rfl
private theorem end_begin (j : Label) (v : Site) : endpoint j (start j v) v.2=v := by
  rcases v with ⟨p,_|_⟩ <;> simp [start,endpoint,next]

def cells (g : Label → Mass) := Finset.univ.biUnion (fun j => (g j).support.image (start j))

def coeff (g : Label → Mass) (x : cells g) (j : Label) := g j (x.val,false)

private theorem sides {V : Type*} [AddCommMonoid V] (g : Label → Mass) (j : Label)
    (F : Site → ℝ → V) (h0 : ∀ x, F x 0=0) :
    (g j).sum F=∑ x : cells g,
      (F (x.val,false) (g j (x.val,false))+F (next (x.val,false) j) (g j (next (x.val,false) j))) := by
  classical
  let e (v : cells g × Bool) := endpoint j v.1.val v.2
  have inj : Function.Injective e := by
    intro x y h
    apply Prod.ext
    · exact Subtype.ext (by simpa only [e,begin_end] using congrArg (start j) h)
    · simpa only [e,end_side] using congrArg Prod.snd h
  have covers : (g j).support ⊆ Finset.univ.image e := by
    intro v h
    have hx : start j v ∈ cells g := Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
      Finset.mem_image_of_mem (start j) h⟩
    exact Finset.mem_image.mpr ⟨(⟨_,hx⟩,v.2),Finset.mem_univ _,end_begin j v⟩
  rw [Finsupp.sum_of_support_subset _ covers F (fun x _ => h0 x),
    Finset.sum_image (fun _ _ _ _ h => inj h)]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,e,endpoint,Bool.false_eq_true,if_false,if_true] <;> exact Finset.sum_congr rfl fun _ _ => by ac_rfl

theorem energy (g : Label → Mass) (ha : ∀ j x, g j (next x j)= -g j x) :
    (∑ j, dot (g j) (g j))/2=∑ x : cells g, ∑ j, (coeff g x j)^2 := by
  have one (j : Label) : dot (g j) (g j)=2*∑ x : cells g, (coeff g x j)^2 := by
    rw [dot_value,sides g j (fun x a => a*g j x) (by simp),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [ha]
    dsimp only [coeff]; ring
  simp_rw [one]
  rw [←Finset.mul_sum,Finset.sum_comm (f := fun j (x : cells g) => (coeff g x j)^2)]
  ring

theorem gradient {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (u : Site → H)
    (g : Label → Mass) (ha : ∀ j x, g j (next x j)= -g j x) :
    gradientTest u g=∑ x : cells g, ∑ j, coeff g x j • (u (x.val,false)-u (next (x.val,false) j)) := by
  let w (x : cells g) (j : Label) := coeff g x j • (u (x.val,false)-u (next (x.val,false) j))
  have one (j) : sample (fun x => u x-u (next x j)) (g j)=
      (∑ x : cells g, w x j)+(∑ x : cells g, w x j) := by
    rw [sample,Finsupp.linearCombination_apply,sides g j (fun x a => a • (u x-u (next x j)))
      (by simp),←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp only [ha j (x.val,false),next_involution,neg_smul,w,coeff,←smul_neg,neg_sub]
  unfold gradientTest
  simp only [one,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j (x : cells g) => w x j)]
  change (1/2:ℝ) • (_+_)=∑ x, ∑ j, w x j
  module

end
end AKLT.DiamondOrientedTests
