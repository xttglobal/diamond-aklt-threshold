/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondCollar
import AKLT.DiamondPatchLaw

/-! The collar as a finite set in the physical algebra. Its polynomial
degrees count the four labelled bonds at a center and precisely the
retained incident directions at each of its neighbours. -/
namespace AKLT.DiamondPhysicalCollar
open Finset DiamondWalk DiamondState DiamondCollar DiamondPatch Foundations.Spin
noncomputable section

abbrev Index (L : ℕ) := (neighbors L) ⊕ (centers L)
def site (L : ℕ) : Index L → Site
  | .inl p => (primitive p.val,false)
  | .inr p => (primitive p.val,true)

theorem primitive_inj : Function.Injective primitive := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  simp [primitive,Prod.ext_iff] at h ⊢
  omega

theorem site_inj (L : ℕ) : Function.Injective (site L) := by
  intro x y h
  cases x <;> cases y <;> simp [site,primitive_inj.eq_iff] at h ⊢ <;> exact h

def patch (L : ℕ) := univ.image (site L)
def vertex (L : ℕ) (x : Index L) : patch L := ⟨site L x,mem_image_of_mem _ (mem_univ _)⟩
theorem vertex_bijective (L : ℕ) : Function.Bijective (vertex L) := by
  refine ⟨fun _ _ h => site_inj L (congrArg Subtype.val h),?_⟩
  rintro ⟨_,hx⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact ⟨i,rfl⟩

def neighbour (L : ℕ) (q : centers L) (i : Fin 4) : neighbors L :=
  ⟨q.val-axis i,mem_image.mpr ⟨(q.val,i),mem_product.mpr ⟨q.property,mem_univ _⟩,rfl⟩⟩

def endpoints (L : ℕ) (e : centers L × Fin 4) : patch L × patch L :=
  (vertex L (.inl (neighbour L e.1 e.2)),vertex L (.inr e.1))
def edges (L : ℕ) : Finset (patch L × patch L) := by classical exact univ.image (endpoints L)

theorem endpoint_inj (L : ℕ) : Function.Injective (endpoints L) := by
  rintro ⟨q,i⟩ ⟨t,j⟩ h
  have e := (vertex_bijective L).1 (congrArg Prod.snd h)
  change Sum.inr q=Sum.inr t at e
  obtain rfl : q=t := Sum.inr.inj e
  have h' := (vertex_bijective L).1 (congrArg Prod.fst h)
  have hcell := congrArg Subtype.val (Sum.inl.inj h')
  change q.val-axis i=q.val-axis j at hcell
  have ha : axis i=axis j := by simpa using hcell
  have inj : Function.Injective axis := by decide +kernel
  rw [inj ha]

theorem bonds (L : ℕ) (e : patch L × patch L) (he : e ∈ edges L) :
    IsBond e.1.val e.2.val := by
  classical
  obtain ⟨⟨q,i⟩,_,rfl⟩ := mem_image.mp he
  refine ⟨i,rfl,?_⟩
  simpa [endpoints,vertex,neighbour,site] using ((actual_step (q.val-axis i) i).1).symm

private theorem degree (L : ℕ) (x : Index L) : graphSpinDegree (edges L) (vertex L x) =
    ∑ q : centers L, ∑ i : Fin 4, ((if x = Sum.inl (neighbour L q i) then 1 else 0) +
      (if x = Sum.inr q then 1 else 0)) := by
  classical
  simp only [graphSpinDegree,Finset.sum_apply,edges,Finset.sum_image (fun _ _ _ _ h => endpoint_inj L h),
    Fintype.sum_prod_type,endpoints,edgeSpinDegree,(vertex_bijective L).1.eq_iff]

theorem degree_center (L : ℕ) (q : centers L) : graphSpinDegree (edges L) (vertex L (.inr q))=4 := by
  rw [degree]
  simp

theorem degree_neighbour (L : ℕ) (p : neighbors L) :
    graphSpinDegree (edges L) (vertex L (.inl p))=(incident L p.val).card := by
  rw [degree,Finset.sum_comm]
  simp only [Sum.inl.injEq,Sum.inl_ne_inr,if_false,add_zero]
  rw [incident,Finset.card_filter]
  apply sum_congr rfl
  intro i _
  have e (q : centers L) : p=neighbour L q i ↔ p.val+axis i=q.val := by
    rw [Subtype.ext_iff]
    exact eq_sub_iff_add_eq
  simp only [e]
  by_cases hp : p.val+axis i ∈ centers L
  · let q : centers L := ⟨_,hp⟩
    have he (k : centers L) : p.val+axis i=k.val ↔ k=q :=
      ⟨fun h => Subtype.ext h.symm,fun h => by subst k; rfl⟩
    simp [he,hp]
  · have he (k : centers L) : p.val+axis i ≠ k.val := fun h => hp (h ▸ k.property)
    simp [he,hp]

theorem cube_in_patch (L : ℕ) : cube L ⊆ patch L := by
  intro x hx
  obtain ⟨⟨⟨i,j,k⟩,b⟩,_,rfl⟩ := mem_image.mp hx
  let p : Cell := (i.val,j.val,k.val)
  have hp : p ∈ centers L := by rw [centers,box_mem]; dsimp [p]; omega
  cases b
  · have hn : p∈neighbors L := by
      have h := (neighbour L ⟨p,hp⟩ 3).property
      have hz : axis 3=0 := rfl
      change p-axis 3 ∈ neighbors L at h
      simpa [hz] using h
    exact mem_image_of_mem (site L) (mem_univ (Sum.inl (⟨p,hn⟩ : neighbors L)))
  · exact mem_image_of_mem (site L) (mem_univ (Sum.inr (⟨p,hp⟩ : centers L)))

end
end AKLT.DiamondPhysicalCollar
