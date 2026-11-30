/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondState

/-! Transport of the physical pair test from its two-site algebra to
every larger algebra and of the cube's diagonal spin observable to a
collared patch. -/
namespace AKLT.DiamondLocalAlgebra
open DiamondState DiamondWalk Matrix Foundations.Spin
noncomputable section

def pair (u v : Site) : Finset Site := {u,v}
def left (u v : Site) : pair u v := ⟨u,by simp [pair]⟩
def right (u v : Site) : pair u v := ⟨v,by simp [pair]⟩
def restrictConfig {M : ℕ} {V W : Finset Site} (h : V ⊆ W) (s : Config M W) : Config M V :=
  fun x => s ⟨x.val,h x.property⟩

theorem extend_bond (M : ℕ) (V : Finset Site) (u v : Site) (hu : u∈V) (hv : v∈V) :
    extend (V := pair u v) (W := V) (by
      intro x hx
      rcases (Finset.mem_insert.mp hx) with rfl | h
      · exact hu
      · exact (Finset.mem_singleton.mp h).symm ▸ hv)
      (bond M (pair u v) (left u v) (right u v))=bond M V ⟨u,hu⟩ ⟨v,hv⟩ := by
  ext s t
  have inside (k : pair u v) : k=left u v ∨ k=right u v := by
    have h := k.property
    simp only [pair,Finset.mem_insert,Finset.mem_singleton] at h
    exact h.imp Subtype.ext Subtype.ext
  have trivial (s t : Config M (pair u v)) : ∀ k : pair u v,
      k≠left u v → k≠right u v → s k=t k := fun k a b => ((inside k).elim a b).elim
  have agree : (∀ x : V, x.val ∉ pair u v → s x=t x) ↔
      ∀ x : V, x≠(⟨u,hu⟩ : V) → x≠(⟨v,hv⟩ : V) → s x=t x := by
    simp [pair,Subtype.ext_iff,not_or, and_imp]
  simp only [extend,bond,spinPairLocalMatrix,trivial,ite_true,agree]
  split_ifs
  · rfl
  · rename_i hn
    exact (hn (fun k hk hv' => ((inside k).elim hk hv').elim)).elim
  · rfl

theorem frustration_free_of_pair {M : ℕ} (ω : State M)
    (test : ∀ (p : Cell) (i : Fin 4),
      let u : Site := (p,false)
      let v := next u i
      expect ω (bond M (pair u v) (left u v) (right u v))=0) : FrustrationFree ω := by
  intro p i V hu hv
  rw [←extend_bond M V _ _ hu hv]
  exact (ω.compatible _ _).trans (test p i)

theorem extend_diagonal {M : ℕ} {V W : Finset Site} (h : V ⊆ W) (d : Config M V → ℂ) :
    extend h (Matrix.diagonal d) = Matrix.diagonal (fun s => d (restrictConfig h s)) := by
  ext s t
  have eq (outer : ∀ x : W, x.val ∉ V → s x=t x) : restrictConfig h s=restrictConfig h t ↔ s=t := by
    refine ⟨fun he => funext fun x => ?_,fun he => congrArg _ he⟩
    by_cases hx : x.val∈V
    · exact congrFun he ⟨x.val,hx⟩
    · exact outer x hx
  change (if ∀ x : W, x.val ∉ V → s x=t x then
    Matrix.diagonal d (restrictConfig h s) (restrictConfig h t) else 0)=_
  by_cases out : ∀ x : W, x.val ∉ V → s x=t x
  · by_cases he : s=t
    · subst t
      simp [out]
    · rw [if_pos out,Matrix.diagonal_apply_ne _ (fun h => he ((eq out).mp h)),Matrix.diagonal_apply_ne _ he]
  · have ne : s≠t := by rintro rfl; exact out (fun _ _ => rfl)
    rw [if_neg out,Matrix.diagonal_apply_ne _ ne]

def eigenvalue (M L : ℕ) (s : Config M (cube L)) : ℂ :=
  (2*(L:ℂ)^3)⁻¹ * ∑ x, (sign x.val : ℂ) * ((2*M:ℂ)-(s x).val)

theorem staggered_diagonal (M L : ℕ) : staggeredAverage M L = Matrix.diagonal (eigenvalue M L) := by
  ext s t
  classical
  by_cases e : s=t
  · subst t; simp [staggeredAverage,eigenvalue,spinZ,Matrix.sum_apply]
  · simp [staggeredAverage,eigenvalue,spinZ,Matrix.sum_apply,Matrix.diagonal_apply_ne _ e,e]

theorem cube_second_on_patch {M L : ℕ} (ω : State M) (W : Finset Site) (h : cube L ⊆ W) :
    expect ω ((staggeredAverage M L)^2) =
    expect ω (V := W) (Matrix.diagonal (fun s => (eigenvalue M L (restrictConfig h s))^2)) := by
  unfold expect
  rw [←ω.compatible h,staggered_diagonal,sq,Matrix.diagonal_mul_diagonal,extend_diagonal]
  simp only [sq]

end
end AKLT.DiamondLocalAlgebra
