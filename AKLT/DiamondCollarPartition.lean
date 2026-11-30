/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondPhysicalCollar
import AKLT.DiamondTrails

/-! The three disjoint physical site sets used to integrate out the collar.
Every deleted B site is indexed by an unsaturated A site and a direction.
The surviving edges are a labelled subgraph of the infinite diamond walk. -/
namespace AKLT.DiamondCollarPartition
open DiamondState DiamondWalk DiamondCollar DiamondPhysicalCollar Finset
noncomputable section

def badCenters (L : ℕ) := centers L ∩ (((unsaturated L) ×ˢ (univ : Finset (Fin 4))).image
  (fun e : Cell × Fin 4 => e.1+axis e.2))

theorem bad_iff (L : ℕ) (q : Cell) : q∈badCenters L ↔
    q∈centers L ∧ ∃ i, q-axis i∈unsaturated L := by
  constructor
  · intro h
    obtain ⟨hq,hx⟩ := mem_inter.mp h
    obtain ⟨⟨p,i⟩,hp,he⟩ := mem_image.mp hx
    change p+axis i=q at he
    exact ⟨hq,i,by rw [←he,add_sub_cancel_right]; exact (mem_product.mp hp).1⟩
  · rintro ⟨hq,i,hp⟩
    exact mem_inter.mpr ⟨hq,mem_image.mpr ⟨(q-axis i,i),mem_product.mpr ⟨hp,mem_univ _⟩,sub_add_cancel ..⟩⟩

theorem bad_card (L : ℕ) : (badCenters L).card≤4*(unsaturated L).card := by
  apply (card_le_card (inter_subset_right (s₁ := centers L) (s₂ := _))).trans
  exact card_image_le.trans_eq (by simp [card_product,Nat.mul_comm])

def A (p : Cell) : Site := (primitive p,false)
def B (q : Cell) : Site := (primitive q,true)
def pins (L : ℕ) := (unsaturated L).image A
def deleted (L : ℕ) := (badCenters L).image B
def bulk (L : ℕ) := patch L \ (pins L ∪ deleted L)
def keep (L : ℕ) := centers L \ badCenters L

theorem mem_pins (L : ℕ) (p : Cell) : A p∈pins L ↔ p∈unsaturated L := by
  simp [pins,A,primitive_inj.eq_iff]
theorem mem_deleted (L : ℕ) (q : Cell) : B q∈deleted L ↔ q∈badCenters L := by
  simp [deleted,B,primitive_inj.eq_iff]
theorem pin_Apart (L : ℕ) (q : Cell) : B q∉pins L := by simp [B,pins,A]
theorem deleted_Apart (L : ℕ) (p : Cell) : A p∉deleted L := by simp [A,deleted,B]

theorem pin_patch (L : ℕ) : pins L ⊆ patch L := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  exact mem_image_of_mem (site L) (mem_univ (Sum.inl (⟨p,(mem_filter.mp hp).1⟩ : neighbors L)))
theorem deleted_patch (L : ℕ) : deleted L ⊆ patch L := by
  intro x hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
  exact mem_image_of_mem (site L) (mem_univ (Sum.inr (⟨q,((bad_iff L q).mp hq).1⟩ : centers L)))

theorem cube_bulk (L : ℕ) : cube L ⊆ bulk L := by
  intro x hx
  refine mem_sdiff.mpr ⟨cube_in_patch L hx,?_⟩
  obtain ⟨⟨⟨i,j,k⟩,b⟩,_,rfl⟩ := mem_image.mp hx
  let p : Cell := (i.val,j.val,k.val)
  have hp : p∈box 0 ((L:ℤ)-1) := (box_mem ..).mpr (by dsimp [p]; omega)
  obtain ⟨left,right⟩ := measured_separated L p hp
  cases b
  · change A p ∉ pins L ∪ deleted L
    simpa [mem_pins,deleted_Apart,left]
  · change B p ∉ pins L ∪ deleted L
    simp [pin_Apart,mem_deleted,bad_iff,right]

theorem deleted_card (L : ℕ) : (deleted L).card ≤ 4*(6*L^2+24*L+26) :=
  card_image_le.trans ((bad_card L).trans (Nat.mul_le_mul_left _ (shell_bound L)))

def edgeAt (q : Cell) (i : Fin 4) : DiamondTrails.Edge := (primitive (q-axis i),i)
def freeEdges (L : ℕ) : Finset DiamondTrails.Edge :=
  ((keep L) ×ˢ univ).image (fun e : Cell × Fin 4 => edgeAt e.1 e.2)

theorem edgeAt_left (q : Cell) (i : Fin 4) :
    ((edgeAt q i).1,false)=A (q-axis i) := rfl
theorem edgeAt_right (q : Cell) (i : Fin 4) :
    next ((edgeAt q i).1,false) i=B q := by simpa [edgeAt,B] using (actual_step (q-axis i) i).1

theorem free_endpoints (L : ℕ) (q : Cell) (hq : q∈keep L) (i : Fin 4) :
    A (q-axis i)∈bulk L ∧ B q∈bulk L := by
  obtain ⟨hm,hd⟩ := mem_sdiff.mp hq
  have ha := (neighbour L ⟨q,hm⟩ i).property
  have hl : A (q-axis i)∈patch L := mem_image_of_mem (site L)
    (mem_univ (Sum.inl (⟨q-axis i,ha⟩ : neighbors L)))
  have hr : B q∈patch L := mem_image_of_mem (site L) (mem_univ (Sum.inr (⟨q,hm⟩ : centers L)))
  have hn : q-axis i∉unsaturated L := fun h => hd ((bad_iff L q).mpr ⟨hm,i,h⟩)
  exact ⟨mem_sdiff.mpr ⟨hl,by simp [mem_pins,deleted_Apart,hn]⟩,
    mem_sdiff.mpr ⟨hr,by simp [pin_Apart,mem_deleted,hd]⟩⟩

theorem edgeAt_inj : Function.Injective (fun e : Cell × Fin 4 => edgeAt e.1 e.2) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ he
  obtain rfl : i=j := congrArg Prod.snd he
  have h := primitive_inj (congrArg Prod.fst he)
  exact Prod.ext (sub_left_inj.mp h) rfl

abbrev Blocks (L : ℕ) := ((pins L) ⊕ (bulk L)) ⊕ (badCenters L)
def packedSite (L : ℕ) : Blocks L → Site :=
  Sum.elim (Sum.elim Subtype.val Subtype.val) (fun q => B q.val)
theorem packed_mem (L : ℕ) (i : Blocks L) : packedSite L i∈patch L := by
  rcases i with (p|x)|q
  · exact pin_patch L p.property
  · exact (mem_sdiff.mp x.property).1
  · exact deleted_patch L ((mem_deleted L q.val).mpr q.property)

private theorem pins_disjoint (L : ℕ) (p : pins L) : p.val∉deleted L := by
  obtain ⟨q,_,he⟩ := mem_image.mp p.property
  rw [←he]
  exact deleted_Apart L q
private theorem bulk_excludes (L : ℕ) (x : bulk L) : x.val∉pins L ∧ x.val∉deleted L := by
  simpa only [mem_union,not_or] using (mem_sdiff.mp x.property).2

def packedVertex (L : ℕ) (i : Blocks L) : patch L := ⟨packedSite L i,packed_mem L i⟩

theorem packed_bijective (L : ℕ) : Function.Bijective (packedVertex L) := by
  constructor
  · intro i j he
    have e := congrArg Subtype.val he
    rcases i with (p|x)|q <;> rcases j with (p'|x')|q' <;>
      simp only [packedVertex,packedSite,Sum.elim_inl,Sum.elim_inr] at e
    · exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext e)
    · exact ((bulk_excludes L x').1 (e ▸ p.property)).elim
    · exact (pins_disjoint L p (e.symm ▸ (mem_deleted L q'.val).mpr q'.property)).elim
    · exact ((bulk_excludes L x).1 (e.symm ▸ p'.property)).elim
    · exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext e)
    · exact ((bulk_excludes L x).2 (e.symm ▸ (mem_deleted L q'.val).mpr q'.property)).elim
    · exact (pins_disjoint L p' (e ▸ (mem_deleted L q.val).mpr q.property)).elim
    · exact ((bulk_excludes L x').2 (e ▸ (mem_deleted L q.val).mpr q.property)).elim
    · exact congrArg Sum.inr (Subtype.ext (primitive_inj (congrArg Prod.fst e)))
  · intro v
    by_cases hp : v.val∈pins L
    · exact ⟨.inl (.inl ⟨_,hp⟩),Subtype.ext rfl⟩
    by_cases hd : v.val∈deleted L
    · obtain ⟨q,hq,he⟩ := mem_image.mp hd
      exact ⟨.inr ⟨q,hq⟩,Subtype.ext he⟩
    exact ⟨.inl (.inr ⟨v.val,mem_sdiff.mpr ⟨v.property,by simp [hp,hd]⟩⟩),Subtype.ext rfl⟩

def partition (L : ℕ) : Blocks L ≃ patch L := Equiv.ofBijective _ (packed_bijective L)

/-- A site with a nonconstant residual polynomial lies in the pin block. -/
theorem residual_pin (L : ℕ) (v : patch L) (h : graphSpinDegree (edges L) v<4) :
    v.val∈pins L := by
  obtain ⟨i,rfl⟩ := (vertex_bijective L).2 v
  cases i with
  | inl p =>
    rw [degree_neighbour] at h
    exact (mem_pins L p.val).mpr (mem_filter.mpr ⟨p.property,h⟩)
  | inr q =>
    rw [degree_center] at h
    omega

end
end AKLT.DiamondCollarPartition
