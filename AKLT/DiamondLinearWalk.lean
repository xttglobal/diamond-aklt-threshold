/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondLinearMarks
import AKLT.DiamondResponse

/-! Incidence enumeration for arbitrary finite subgraphs of the physical
diamond net. A bond is identified by its A endpoint and its direction. -/
namespace AKLT.DiamondLinearWalk
open DiamondWalk DiamondTrails DiamondMarkedGraph DiamondLinearMarks
noncomputable section

def endpoint (e : Edge) (b : Bool) : Site := if b then next (e.1,false) e.2 else (e.1,false)

theorem endpoint_eq (x : Site) (e : Edge) (b : Bool) :
    endpoint e b=x ↔ b=x.2 ∧ e=edge x e.2 := by
  rcases e with ⟨p,i⟩
  rcases x with ⟨q,_|_⟩ <;> cases b <;> simp [endpoint,next,edge,←eq_sub_iff_add_eq]

theorem opposite (e : Edge) (b : Bool) :
    endpoint e (!b) = next (endpoint e b) e.2 := by cases b <;> simp [endpoint,next_involution]

theorem directions (G : Finset Edge) (x : Site) (F : Edge → Bool → ℝ) :
    (∑ e : G, ∑ b : Bool, if endpoint e.val b=x then F e.val b else 0) =
      ∑ i, if edge x i ∈ G then F (edge x i) x.2 else 0 := by
  rw [← Fintype.sum_prod_type (fun eb : G × Bool => if endpoint eb.1.val eb.2=x then F eb.1.val eb.2 else 0), ← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_bij (fun eb _ => eb.1.val.2)
  · rintro ⟨e,b⟩ h
    obtain ⟨_,he⟩ := (endpoint_eq ..).mp (Finset.mem_filter.mp h).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he ▸ e.property⟩
  · rintro ⟨e,b⟩ h ⟨e',b'⟩ h' hi
    obtain ⟨hb,he⟩ := (endpoint_eq ..).mp (Finset.mem_filter.mp h).2
    obtain ⟨hb',he'⟩ := (endpoint_eq ..).mp (Finset.mem_filter.mp h').2
    exact Prod.ext (Subtype.ext (he.trans ((congrArg (edge x) hi).trans he'.symm))) (hb.trans hb'.symm)
  · intro i hi
    let e : G := ⟨edge x i,(Finset.mem_filter.mp hi).2⟩
    exact ⟨(e,x.2),Finset.mem_filter.mpr ⟨Finset.mem_univ _,(endpoint_eq ..).mpr ⟨rfl,rfl⟩⟩,rfl⟩
  · rintro ⟨e,b⟩ h
    obtain ⟨hb,he⟩ := (endpoint_eq ..).mp (Finset.mem_filter.mp h).2
    exact congrArg₂ F he hb

variable (V : Finset Site) (G : Finset Edge) (inside : ∀ e ∈ G, ∀ b, endpoint e b ∈ V)

def ends (e : G) : V × V :=
  (⟨endpoint e.val false,inside _ e.property false⟩,⟨endpoint e.val true,inside _ e.property true⟩)

theorem site_endpoint (e : G) (b : Bool) : (endAt (ends V G inside) e b).val = endpoint e.val b := by
  cases b <;> rfl

theorem simple (e : G) : ((ends V G inside) e).1 ≠ ((ends V G inside) e).2 := by
  intro he
  have := congrArg (fun x : V => x.val.2) he
  simpa [ends,endpoint,next] using this

def deleted (G : Finset Edge) (h : List Edge) : Finset G := Finset.univ.filter fun e => e.val ∈ h

theorem deleted_cons (G : Finset Edge) (h : List Edge) (e : G) :
    deleted G (e.val::h)=insert e (deleted G h) := by
  ext q
  simp only [deleted,Finset.mem_filter,Finset.mem_univ,true_and,List.mem_cons,Finset.mem_insert,Subtype.val_inj]

def f (w : V → ℝ) (a : Fin 3) (r : ℕ) : DiamondResponse.Field :=
  fun h => if hx : h.1 ∈ V then response (ends V G inside) w a r ⟨h.1,hx⟩ (deleted G h.2) else 0

theorem bounded (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (a : Fin 3) (r : ℕ) :
    ∃ K : ℝ, f V G inside w a r ≤ K • (1:DiamondResponse.Field) := by
  let g := response (ends V G inside) w a r
  have nn (x : V) (D : Finset G) : 0 ≤ g x D := response_nonneg _ _ hw ..
  refine ⟨∑ x,∑ D : Finset G, g x D,?_⟩
  rintro ⟨x,h⟩
  simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,f]
  by_cases hx : x ∈ V
  · rw [dif_pos hx]
    exact (Finset.single_le_sum (fun D _ => nn ⟨x,hx⟩ D) (Finset.mem_univ (deleted G h))).trans
      (Finset.single_le_sum (fun y _ => Finset.sum_nonneg fun D _ => nn y D) (Finset.mem_univ (⟨x,hx⟩ : V)))
  · rw [dif_neg hx]
    exact Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun D _ => nn y D

private theorem f_nonneg (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (a r) (h : DiamondResponse.History) :
    0 ≤ f V G inside w a r h := by
  unfold f
  split <;> first | exact response_nonneg _ _ hw .. | exact le_rfl

private theorem outgoing (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (a r) (x : V) (h : List Edge) :
    (∑ e : G, ∑ b : Bool, if endAt (ends V G inside) e b=x ∧ e ∉ deleted G h then
      response (ends V G inside) w a r (endAt (ends V G inside) e (!b)) (insert e (deleted G h)) else 0)
      ≤ ∑ i : Label, if edge x.val i ∈ h then 0 else f V G inside w a r (next x.val i,edge x.val i::h) := by
  let F (e : Edge) (b : Bool) := if e ∈ h then 0 else f V G inside w a r (endpoint e (!b),e::h)
  calc
    _ = ∑ e : G, ∑ b : Bool, if endpoint e.val b=x.val then F e.val b else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro b _
      have eq : endAt (ends V G inside) e b = x ↔ endpoint e.val b=x.val := by
        rw [Subtype.ext_iff,site_endpoint]
      have point : (⟨endpoint e.val (!b),inside _ e.property (!b)⟩ : V) =
          endAt (ends V G inside) e (!b) := Subtype.ext (site_endpoint ..).symm
      have mem : e ∈ deleted G h ↔ e.val ∈ h := by simp [deleted]
      by_cases hx : endpoint e.val b=x.val <;> by_cases he : e.val ∈ h <;>
        simp [eq,hx,he,mem,F,f,inside _ e.property,deleted_cons,point]
    _ = _ := directions G x.val F
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have pt : endpoint (edge x.val i) x.val.2=x.val := (endpoint_eq ..).mpr ⟨rfl,rfl⟩
      by_cases he : edge x.val i ∈ G
      · simp only [if_pos he,F,opposite,pt,show (edge x.val i).2=i from rfl,le_refl]
      · simp only [if_neg he]
        split_ifs <;> first | exact le_rfl | exact f_nonneg _ _ _ _ hw ..

theorem local_source (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (hw1 : ∀ v, w v ≤ 1) (a : Fin 3) (r : ℕ) :
    let c := (r+1:ℝ) * raw (ends V G inside) w a r / 3
    f V G inside w a (r+1) ≤ c • (1:DiamondResponse.Field) +
      DiamondResponse.step (f V G inside w a (r+1)) := by
  dsimp only
  rintro ⟨x,h⟩
  change f V G inside w a (r+1) (x,h) ≤ _ * 1 +
    (∑ i : Label, if edge x i ∈ h then 0 else f V G inside w a (r+1) (next x i,edge x i::h))/3
  rw [mul_one]
  by_cases hx : x ∈ V
  · rw [f,dif_pos hx]
    have H := response_step (ends V G inside) (simple V G inside) w hw a r ⟨x,hx⟩ (deleted G h)
    have out := outgoing V G inside w hw a (r+1) ⟨x,hx⟩ h
    have coef := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (raw_nonneg (ends V G inside) w hw a r) (hw1 ⟨x,hx⟩))
      (by positivity : 0 ≤ (r+1:ℝ))
    linarith [H.trans (add_le_add coef out)]
  · rw [f,dif_neg hx]
    have nn := raw_nonneg (ends V G inside) w hw a r
    apply add_nonneg (by positivity)
    exact div_nonneg (Finset.sum_nonneg (fun i _ => by
      split_ifs <;> first | exact le_rfl | exact f_nonneg _ _ _ _ hw ..)) (by norm_num)

/-- Closed recurrence for the finite reference integral of every
nonnegative weighted linear spin statistic on a diamond subgraph. -/
theorem moment_recursion (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (hw1 : ∀ v, w v ≤ 1) (a r) :
    raw (ends V G inside) w a (r+2) ≤ (∑ x, w x) *
      (973 * ((r+1:ℝ) * raw (ends V G inside) w a r / 3)) := by
  rw [raw_succ, Finset.sum_mul]
  obtain ⟨K,hK⟩ := bounded V G inside w hw a (r+1)
  have nn := raw_nonneg (ends V G inside) w hw a r
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (hw x)
  have H := DiamondResponse.response_bound _ _ K (by positivity) hK
    (local_source V G inside w hw hw1 a r) x.val
  simpa [f,x.property,deleted] using H

theorem even_moment (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (hw1 : ∀ v, w v ≤ 1) (a : Fin 3) (k : ℕ) :
    raw (ends V G inside) w a (2*k) ≤ raw (ends V G inside) w a 0 *
      ((2*(k:ℝ))*((973/3:ℝ)*∑ v, w v))^k := by
  let R := raw (ends V G inside) w a
  let C := (973/3:ℝ)*∑ v, w v
  have hC : 0≤C := mul_nonneg (by norm_num) (Finset.sum_nonneg fun v _ => hw v)
  have induct (j : ℕ) (hj : j≤k) : R (2*j) ≤ R 0 * ((2*(k:ℝ))*C)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have recurrence := moment_recursion V G inside w hw hw1 a (2*j)
      have step : R (2*(j+1)) ≤ ((2*(j:ℝ)+1)*C)*R (2*j) := by
        dsimp only [C,R]
        rw [Nat.mul_succ]
        push_cast at recurrence
        linarith only [recurrence]
      have cnt : 2*(j:ℝ)+1 ≤ 2*(k:ℝ) := by exact_mod_cast (show 2*j+1≤2*k by omega)
      calc
        _ ≤ _ := step
        _ ≤ (2*(k:ℝ)*C) * (R 0*((2*(k:ℝ))*C)^j) :=
          mul_le_mul (mul_le_mul_of_nonneg_right cnt hC) (ih (by omega))
            (raw_nonneg _ _ hw ..) (by positivity)
        _ = _ := by rw [pow_succ]; ring
  exact induct k le_rfl

end
end AKLT.DiamondLinearWalk
