/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondErasure

/-! Labelled mark and edge slots on a finite graph. Products of one-site
moments use a fixed index set, so removing an edge leaves every other
slot identifiable. -/
namespace AKLT.DiamondMarkedGraph
open MeasureTheory DiamondStars DiamondExpansion DiamondErasure
open scoped InnerProductSpace
noncomputable section
variable {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J]

abbrev Slot (J E : Type*) := J ⊕ (E × Bool)
def endAt (ends : E → V × V) (e : E) (b : Bool) := if b then (ends e).2 else (ends e).1
def localColor (ends : E → V × V) (atMark : J → V) (m : J → Color) (c : E → Color)
    (v : V) : Slot J E → Color
  | .inl j => if atMark j=v then m j else none
  | .inr (e,b) => if endAt ends e b=v then c e else none

def marked (atMark : J → V) (m : J → Color) (v : V) : C(Spin,ℝ) where
  toFun s := ∏ j, if atMark j=v then leg (m j) s else 1
  continuous_toFun := by
    apply continuous_finsetProd _; intro j _
    by_cases h : atMark j=v
    · cases hc : m j <;> simp [h, leg] <;> fun_prop
    · simp [h,continuous_const]

theorem product_local (ends : E → V × V) (atMark : J → V) (m : J → Color) (c : E → Color)
    (v : V) (s : Spin) : (∏ k, leg (localColor ends atMark m c v k) s) =
      siteTerm ends (marked atMark m) c v s := by
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  unfold siteTerm
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    by_cases h : atMark j = v <;> simp [localColor, h, marked, leg]
  · apply Finset.prod_congr rfl
    intro e _
    rw [Fintype.prod_bool]
    by_cases h : (ends e).1=v <;> by_cases h' : (ends e).2=v <;>
      simp [localColor,endAt,h,h',atSite,leg,mul_comm] <;> grind

def diagram (ends : E → V × V) (atMark : J → V) (m : J → Color) (c : E → Color) :=
  ∏ v, moment (localColor ends atMark m c v)

theorem diagram_nonneg (ends : E → V × V) (atMark : J → V) (m : J → Color) (c : E → Color) :
    0 ≤ diagram ends atMark m c :=
  Finset.prod_nonneg fun _ _ => moment_nonneg _

theorem graph_integral (ends : E → V × V) (atMark : J → V) (m : J → Color) :
    (∫ s : V → Spin, (∏ j, leg (m j) (s (atMark j))) *
      ∏ e, (1 + inner ℝ (s (ends e).1).val (s (ends e).2).val)
        ∂Measure.pi (fun _ : V => area)) = ∑ c, diagram ends atMark m c := by
  have regroup (s : V → Spin) :
      ∏ v, marked atMark m v (s v) = ∏ j, leg (m j) (s (atMark j)) := by
    change (∏ v, ∏ j, if atMark j=v then leg (m j) (s v) else 1) = _
    rw [Finset.prod_comm]
    simp
  simp_rw [← regroup]
  rw [reference_integral]
  simp only [diagram,moment,product_local]

/-- An exposed mark at a prescribed site, with every other site carrying
its original unmarked local moment. -/
def exposed (a : Fin 3) (x : V) (l : V → Slot J E → Color) :=
  (∫ s : Spin, s.val a * ∏ i, leg (l x i) s ∂area) *
    ∏ v ∈ Finset.univ.erase x, moment (l v)

theorem exposed_nonneg (a : Fin 3) (x : V) (l : V → Slot J E → Color) :
    0 ≤ exposed a x l := by
  apply mul_nonneg _ (Finset.prod_nonneg fun _ _ => moment_nonneg _)
  let extended : Option (Slot J E) → Color := fun i => i.elim (some a) (l x)
  simpa [extended,moment,Fintype.prod_option,leg] using moment_nonneg extended

theorem exposed_le (a : Fin 3) (x : V) (l : V → Slot J E → Color) :
    3 * exposed a x l ≤
      ∑ k : Slot J E, if l x k = some a then
        moment (remove (l x) k) * ∏ v ∈ Finset.univ.erase x, moment (l v) else 0 := by
  let other := ∏ v ∈ Finset.univ.erase x, moment (l v)
  have hn : 0 ≤ other := Finset.prod_nonneg fun _ _ => moment_nonneg _
  have h := mul_le_mul_of_nonneg_right (optional_erase a (l x)) hn
  simpa only [exposed, other, mul_assoc, Finset.sum_mul, ite_mul,zero_mul] using h

private theorem split_vertex (l : V → Slot J E → Color) (x : V) :
    (∏ v, moment (l v)) = moment (l x) * ∏ v ∈ Finset.univ.erase x, moment (l v) :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ x)).symm

private theorem restore (l : Slot J E → Color) (k : Slot J E) (a : Fin 3) (h : l k=some a) :
    moment l = ∫ s : Spin, s.val a * ∏ j, leg (remove l k j) s ∂area := by
  unfold moment
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s
  dsimp only
  rw [← Finset.mul_prod_erase Finset.univ (fun j => leg (l j) s) (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ (fun j => leg (remove l k j) s) (Finset.mem_univ k)]
  simp only [h,remove,ite_true,leg,one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp [(Finset.mem_erase.mp hj).1]

private theorem mark_site (ends : E → V × V) (p : J → V) (m : J → Color) (c : E → Color)
    (j : J) (v : V) :
    localColor ends p (remove m j) c v =
      if p j=v then remove (localColor ends p m c v) (.inl j) else localColor ends p m c v := by
  funext k
  cases k with
  | inl j' => by_cases h : j'=j <;> by_cases hv : p j=v <;> simp_all [localColor,remove]
  | inr e => obtain ⟨e,b⟩ := e; by_cases hv : p j=v <;> simp [localColor,remove,hv]

theorem terminate_at_mark (ends : E → V × V) (p : J → V) (m : J → Color) (c : E → Color)
    (j : J) (x : V) (hx : p j=x) :
    moment (remove (localColor ends p m c x) (.inl j)) *
      (∏ v ∈ Finset.univ.erase x, moment (localColor ends p m c v)) =
      diagram ends p (remove m j) c := by
  rw [diagram, split_vertex _ x, mark_site, if_pos hx]
  congr 1
  apply Finset.prod_congr rfl
  intro v hv
  have h : p j ≠ v := hx ▸ Ne.symm (Finset.mem_erase.mp hv).1
  rw [mark_site,if_neg h]

private theorem edge_site (ends : E → V × V) (p : J → V) (m : J → Color) (c : E → Color)
    (e : E) (b : Bool) (h : endAt ends e b ≠ endAt ends e (!b)) (v : V) :
    localColor ends p m (remove c e) v =
      if endAt ends e b=v then remove (localColor ends p m c v) (.inr (e,b)) else
      if endAt ends e (!b)=v then remove (localColor ends p m c v) (.inr (e,!b)) else
      localColor ends p m c v := by
  funext k
  by_cases hx : endAt ends e b=v <;> by_cases hy : endAt ends e (!b)=v
  all_goals try exact (h (hx.trans hy.symm)).elim
  all_goals cases k with
  | inl j => simp [hx,hy,localColor,remove]
  | inr pair =>
    obtain ⟨e',b'⟩ := pair
    by_cases he : e'=e
    · subst e'
      cases b <;> cases b' <;> simp_all [localColor,remove]
    · simp [he,hx,hy,localColor,remove]

/-- Tracing a selected physical edge deletes that edge and moves the
distinguished mark to its opposite endpoint. The colours of all other
edges are held fixed. -/
theorem cross_edge (ends : E → V × V) (p : J → V) (m : J → Color) (c : E → Color)
    (e : E) (b : Bool) (a : Fin 3) (ha : c e=some a)
    (hxy : endAt ends e b ≠ endAt ends e (!b)) :
    let x := endAt ends e b
    let y := endAt ends e (!b)
    let l := localColor ends p m c
    moment (remove (l x) (.inr (e,b))) * (∏ v ∈ Finset.univ.erase x, moment (l v)) =
      exposed a y (localColor ends p m (remove c e)) := by
  let x := endAt ends e b
  let y := endAt ends e (!b)
  let l := localColor ends p m c
  let l' := localColor ends p m (remove c e)
  have atX : l' x = remove (l x) (.inr (e,b)) := by
    simpa [x,l',l] using edge_site ends p m c e b hxy x
  have atY : l' y = remove (l y) (.inr (e,!b)) := by
    simpa [y,l',l,hxy] using edge_site ends p m c e b hxy y
  have same (v : V) (hx : v≠x) (hy : v≠y) : l' v = l v := by
    have h₁ : endAt ends e b ≠ v := hx.symm
    have h₂ : endAt ends e (!b) ≠ v := hy.symm
    simpa [l',l,h₁,h₂] using edge_site ends p m c e b hxy v
  have hcol : l y (.inr (e,!b)) = some a := by simp [l,y,localColor,ha]
  have atOther := restore (l y) (.inr (e,!b)) a hcol
  change moment (remove (l x) (.inr (e,b))) * (∏ v ∈ Finset.univ.erase x, moment (l v)) =
    (∫ s, s.val a * ∏ i, leg (l' y i) s ∂area) * ∏ v ∈ Finset.univ.erase y, moment (l' v)
  rw [← atX, atY, ← atOther,
      ← Finset.mul_prod_erase (Finset.univ.erase x) (fun v => moment (l v)) (by simpa [x,y] using hxy.symm),
      ← Finset.mul_prod_erase (Finset.univ.erase y) (fun v => moment (l' v)) (by simpa [x,y] using hxy)]
  change moment (l' x) * (moment (l y) * ∏ v ∈ (Finset.univ.erase x).erase y, moment (l v)) =
    moment (l y) * (moment (l' x) * ∏ v ∈ (Finset.univ.erase y).erase x, moment (l' v))
  rw [Finset.erase_right_comm (a := x) (b := y), mul_left_comm]
  congr 2
  apply Finset.prod_congr rfl
  intro v hv
  rw [same v (Finset.mem_erase.mp hv).1 (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1]

/-- The local alternatives are hitting another marked slot at the exposed
site and following a previously unused edge to its opposite endpoint. -/
theorem strand_step (ends : E → V × V) (simple : ∀ e, (ends e).1 ≠ (ends e).2)
    (p : J → V) (m : J → Color) (c : E → Color) (a : Fin 3) (x : V) :
    3 * exposed a x (localColor ends p m c) ≤
      (∑ j, if p j=x ∧ m j=some a then diagram ends p (remove m j) c else 0) +
      ∑ e, ∑ b : Bool, if endAt ends e b=x ∧ c e=some a then
        exposed a (endAt ends e (!b)) (localColor ends p m (remove c e)) else 0 := by
  apply (exposed_le a x (localColor ends p m c)).trans_eq
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hp : p j=x <;> by_cases hm : m j=some a <;>
      simp [localColor,hp,hm,terminate_at_mark ends p m c j x]
  · apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro b _
    have distinct : endAt ends e b ≠ endAt ends e (!b) := by
      cases b <;> simp [endAt,simple,Ne.symm (simple e)]
    by_cases hx : endAt ends e b=x
    · subst x
      by_cases hc : c e=some a
      · simpa [localColor,hc] using cross_edge ends p m c e b a hc distinct
      · simp [localColor,hc]
    · simp [localColor,hx]

def assignments (D : Finset E) : Finset (E → Color) :=
  Finset.univ.filter fun c => ∀ e ∈ D, c e=none

private theorem erased_sum (D : Finset E) (e : E) (he : e ∉ D) (a : Fin 3)
    (F : (E → Color) → ℝ) :
    (∑ c ∈ assignments D, if c e=some a then F (remove c e) else 0) =
      ∑ c ∈ assignments (insert e D), F c := by
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun c => remove c e) (fun c => Function.update c e (some a))
  · intro c hc
    simp only [assignments, Finset.mem_filter, Finset.mem_univ, true_and] at *
    intro j hj
    by_cases h : j=e
    · simp [remove,h]
    · exact (if_neg h).trans (hc.1 _ ((Finset.mem_insert.mp hj).resolve_left h))
  · intro c hc
    simp only [assignments,Finset.mem_filter,Finset.mem_univ,true_and] at *
    refine ⟨?_,Function.update_self ..⟩
    intro j hj
    have h : j≠e := fun h => he (h ▸ hj)
    rw [Function.update_of_ne h,hc j (Finset.mem_insert_of_mem hj)]
  · intro c hc
    have ha := (Finset.mem_filter.mp hc).2
    funext j
    by_cases h : j=e <;> simp_all [Function.update,remove]
  · intro c hc
    have hn := (Finset.mem_filter.mp hc).2 e (Finset.mem_insert_self ..)
    funext j
    by_cases h : j=e <;> simp_all [Function.update,remove]
  · intro _ _; rfl

/-- Summing coloured diagrams leaves no multiplicity factor at a crossed
edge. Its colour before deletion is prescribed by the incoming mark. -/
theorem restricted_step (ends : E → V × V) (simple : ∀ e, (ends e).1 ≠ (ends e).2)
    (p : J → V) (m : J → Color) (a : Fin 3) (x : V) (D : Finset E) :
    3 * (∑ c ∈ assignments D, exposed a x (localColor ends p m c)) ≤
      (∑ j, if p j=x ∧ m j=some a then
        ∑ c ∈ assignments D, diagram ends p (remove m j) c else 0) +
      ∑ e, ∑ b : Bool, if endAt ends e b=x ∧ e ∉ D then
        ∑ c ∈ assignments (insert e D), exposed a (endAt ends e (!b)) (localColor ends p m c)
        else 0 := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun c _ => strand_step ends simple p m c a x).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := assignments D) (t := Finset.univ),
    Finset.sum_comm (s := assignments D) (t := Finset.univ)]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    by_cases h : p j=x ∧ m j=some a <;> simp [h]
  · apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hx : endAt ends e b=x
    · by_cases he : e ∈ D
      · simp only [hx,true_and,he,not_true_eq_false,if_false]
        apply Finset.sum_eq_zero
        intro c hc
        simp [(Finset.mem_filter.mp hc).2 e he]
      · simp only [hx,true_and,he,not_false_eq_true,if_true]
        exact erased_sum D e he a (fun c => exposed a (endAt ends e (!b)) (localColor ends p m c))
    · simp [hx]

end
end AKLT.DiamondMarkedGraph
