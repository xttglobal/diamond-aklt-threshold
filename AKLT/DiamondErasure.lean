/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondExpansion

/-! Exposing a strand from a distinguished mark. The remaining labels may be
marks, edge ends, or repeated colours at the same site. Deleting a specified
partner means replacing its coordinate factor by one. -/
namespace AKLT.DiamondErasure
open MeasureTheory DiamondStars DiamondSphereMoments DiamondExpansion
noncomputable section

private theorem fin_step (n : ℕ) (a : Fin 3) (c : Fin n → Fin 3) :
    ((n:ℝ)+2) * (∫ s : Spin, s.val a * ∏ i, s.val (c i) ∂area) =
    ∑ i, (if a=c i then (1:ℝ) else 0) *
      ∫ s : Spin, ∏ j, (if j=i then 1 else s.val (c j)) ∂area := by
  cases n with
  | zero =>
    have h := sphere_moment_odd (fun _ : Fin 1 => a) (by decide)
    simpa using congrArg (fun x : ℝ => 2*x) h
  | succ n =>
    have h := sphere_moment_erase_pair (Fin.cons a c)
    have prod (s : Spin) :
        (∏ k : Fin (n+2), s.val ((Fin.cons (α := fun _ => Fin 3) a c) k)) = s.val a * ∏ i, s.val (c i) := by
      rw [Fin.prod_univ_succ]; simp
    have rest (i : Fin (n+1)) (s : Spin) : (∏ j, if j=i then 1 else s.val (c j)) =
        ∏ j : Fin n, s.val (c (i.succAbove j)) := by
      rw [Fin.prod_univ_succAbove (fun j => if j=i then 1 else s.val (c j)) i]
      simp
    simp only [prod, Fin.cons_zero, Fin.cons_succ] at h
    simpa only [Nat.cast_succ, show (n:ℝ)+1+2=n+3 by ring,rest] using h

/-- Sphere integration by parts for an arbitrary finite labelled slot set.
The distinguished slot may connect to any of the others of the same colour. -/
theorem distinguished {I : Type*} [Fintype I] [DecidableEq I] (a : Fin 3) (c : I → Fin 3) :
    ((Fintype.card I:ℝ)+2) * (∫ s : Spin, s.val a * ∏ i, s.val (c i) ∂area) =
    ∑ i, (if a=c i then (1:ℝ) else 0) *
      ∫ s : Spin, ∏ j, (if j=i then 1 else s.val (c j)) ∂area := by
  let e := (Fintype.equivFin I).symm
  have h := fin_step (Fintype.card I) a (c ∘ e)
  have prod (s : Spin) := e.prod_comp (fun i => s.val (c i))
  simp only [Function.comp_apply, prod] at h
  rw [← e.sum_comp]
  refine h.trans (Finset.sum_congr rfl fun i _ => congrArg ((if a=c (e i) then (1:ℝ) else 0) * ·) ?_)
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s
  simpa only [e.injective.eq_iff] using e.prod_comp (fun j => if j=e i then 1 else s.val (c j))

theorem coordinate_nonneg {I : Type*} [Fintype I] (c : I → Fin 3) :
    0 ≤ ∫ s : Spin, ∏ i, s.val (c i) ∂area := by
  let e := (Fintype.equivFin I).symm
  let l := List.ofFn (c ∘ e)
  have he (s : Spin) : monomial l s = ∏ i, s.val (c i) := by
    simpa [monomial,l, List.map_ofFn, List.prod_ofFn, Function.comp_def] using e.prod_comp (fun i => s.val (c i))
  simpa only [← he, integral_monomial] using wick_nonneg l

/-- Erasing one local pair costs at most 1/3, independently of the number
of previous visits to this site. -/
theorem erase_bound {I : Type*} [Fintype I] [DecidableEq I] (a : Fin 3) (c : I → Fin 3) :
    3*(∫ s : Spin, s.val a * ∏ i, s.val (c i) ∂area) ≤
    ∑ i, (if a=c i then (1:ℝ) else 0) *
      ∫ s : Spin, ∏ j, (if j=i then 1 else s.val (c j)) ∂area := by
  rw [← distinguished]
  cases isEmpty_or_nonempty I with
  | inl h =>
    have := sphere_moment_odd (fun _ : Fin 1 => a) (by decide)
    simp_all
  | inr h =>
    have hc : 1 ≤ Fintype.card I := Fintype.card_pos
    have hpos := coordinate_nonneg (fun j : Option I => j.elim a c)
    simp only [Fintype.prod_option, Option.elim_none, Option.elim_some] at hpos
    apply mul_le_mul_of_nonneg_right _ hpos
    exact_mod_cast (show 3 ≤ Fintype.card I + 2 by omega)

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A missing edge or nonincident label has the constant factor one. -/
def moment (c : I → Color) : ℝ := ∫ s, ∏ i, leg (c i) s ∂area

def remove (c : I → Color) (i j : I) : Color := if j=i then none else c j

private theorem only_active (c : I → Color) (f : I → ℝ) (hf : ∀ i, c i=none → f i=1) :
    ∏ i : {i // (c i).isSome}, f i = ∏ i, f i := by
  let S := Finset.univ.filter fun i => (c i).isSome
  rw [← Finset.prod_subtype S (by simp [S]) f]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  apply hf
  cases e : c i with
  | none => rfl
  | some k => exact (hi (by simp [S,e])).elim

private theorem active_leg (c : I → Color) (i : {i // (c i).isSome}) (s : Spin) :
    s.val ((c i.val).getD 0) = leg (c i.val) s := by
  have h := i.property
  cases e : c i.val <;> simp_all [leg]

theorem moment_nonneg (c : I → Color) : 0 ≤ moment c := by
  have h := coordinate_nonneg (fun i : {i // (c i).isSome} => (c i.val).getD 0)
  have hp (s : Spin) := only_active c (fun i => leg (c i) s) (fun i h => by simp [h,leg])
  simpa only [moment,active_leg,hp] using h

/-- The optional-slot version applies without relabelling as bonds are
removed. The sum ranges over partners of the distinguished colour. -/
theorem optional_erase (a : Fin 3) (c : I → Color) :
    3*(∫ s : Spin, s.val a * ∏ i, leg (c i) s ∂area) ≤
    ∑ i, if c i=some a then moment (remove c i) else 0 := by
  let S := Finset.univ.filter fun i => (c i).isSome
  let A := {i // (c i).isSome}
  have hp (s : Spin) := only_active c (fun i => leg (c i) s) (fun i h => by simp [h,leg])
  have he := erase_bound a (fun i : A => (c i.val).getD 0)
  dsimp only [A] at he
  simp only [active_leg,hp] at he
  apply he.trans_eq
  calc
    _ = ∑ i : A, (if c i.val=some a then moment (remove c i.val) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      have h := i.property
      obtain ⟨k,hk⟩ : ∃ k, c i.val=some k := by cases hh : c i.val <;> simp_all
      by_cases eq : a=k
      · subst k
        simp only [hk,Option.getD_some,ite_true,one_mul,moment]
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro s
        dsimp only
        rw [← only_active c (fun j => leg (remove c i.val j) s) (by
          intro j hj; by_cases eq : j=i.val <;> simp [remove,eq,hj,leg])]
        apply Finset.prod_congr rfl
        intro j _
        by_cases eq : j=i
        · subst j; simp [remove,leg]
        · simp [remove,eq,show j.val ≠ i.val from fun h => eq (Subtype.ext h)]
      · simp [hk,eq,Ne.symm eq]
    _ = ∑ i ∈ S, (if c i=some a then moment (remove c i) else 0) :=
      (Finset.sum_subtype (p := fun i => (c i).isSome) S (by simp [S])
        (fun j => if c j=some a then moment (remove c j) else 0)).symm
    _ = _ := Finset.sum_subset (Finset.subset_univ _) (by
      intro i _ hi
      have hn : c i ≠ some a := fun h => hi (by simp [S,h])
      simp [hn])

end
end AKLT.DiamondErasure
