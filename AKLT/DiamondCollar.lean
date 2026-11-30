/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondState
import Mathlib.Data.Int.Interval

/-! The finite patch of all B stars surrounding a physical cell cube.
All unsaturated A sites and all their incident B sites lie outside the
measured cube. The enlarged patch has an explicit quadratic shell bound. -/
namespace AKLT.DiamondCollar
open DiamondWalk DiamondState Finset
noncomputable section

def axis (i : Fin 4) : Cell := ![(1,0,0),(0,1,0),(0,0,1),(0,0,0)] i

theorem actual_step (p : Cell) (i : Fin 4) :
    next (primitive p,false) i = (primitive (p+axis i),true) ∧
    next (primitive p,true) i = (primitive (p-axis i),false) := by
  rcases p with ⟨x,y,z⟩
  fin_cases i <;> simp [next,primitive,axis,offset] <;> omega

def box (l u : ℤ) : Finset Cell := Icc l u ×ˢ (Icc l u ×ˢ Icc l u)

theorem box_mem (l u : ℤ) (p : Cell) : p∈box l u ↔
    (l≤p.1 ∧ p.1≤u) ∧ (l≤p.2.1 ∧ p.2.1≤u) ∧ (l≤p.2.2 ∧ p.2.2≤u) := by simp [box]
theorem box_card (l u : ℤ) : (box l u).card = (u+1-l).toNat^3 := by
  simp [box,Int.card_Icc]; ring

def centers (L : ℕ) := box (-1) L
def neighbors (L : ℕ) := ((centers L) ×ˢ (univ : Finset (Fin 4))).image
  (fun e : Cell × Fin 4 => e.1-axis e.2)
def incident (L : ℕ) (p : Cell) : Finset (Fin 4) := univ.filter fun i => p+axis i ∈ centers L
def unsaturated (L : ℕ) := (neighbors L).filter fun p => (incident L p).card < 4

theorem core_saturated (L : ℕ) (p : Cell) (hp : p ∈ box (-1) ((L:ℤ)-1)) :
    incident L p=univ := by
  apply Finset.eq_univ_of_forall
  intro i
  rw [incident,mem_filter]
  refine ⟨mem_univ _,?_⟩
  rw [centers,box_mem]
  rw [box_mem] at hp
  rcases p with ⟨x,y,z⟩
  fin_cases i <;> simp_all [axis] <;> omega

theorem neighbors_enclosed (L : ℕ) : neighbors L ⊆ box (-2) L := by
  intro p hp
  obtain ⟨⟨q,i⟩,hq,rfl⟩ := mem_image.mp hp
  have hc := (box_mem ..).mp ((mem_product.mp hq).1)
  rw [box_mem]
  rcases q with ⟨x,y,z⟩
  fin_cases i <;> simp_all [axis] <;> omega

theorem shell_bound (L : ℕ) : (unsaturated L).card ≤ 6*L^2+24*L+26 := by
  let shell := box (-2) L \ box (-1) ((L:ℤ)-1)
  have hs : unsaturated L ⊆ shell := by
    intro p hp
    obtain ⟨hm,hc⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨neighbors_enclosed L hm, fun h => ?_⟩
    rw [core_saturated L p h] at hc
    simpa using hc
  have sub : box (-1) ((L:ℤ)-1) ⊆ box (-2) L := by
    intro p; simp only [box_mem]; omega
  apply (card_le_card hs).trans_eq
  rw [show shell.card = (box (-2) L).card - (box (-1) ((L:ℤ)-1)).card from card_sdiff_of_subset sub,
    box_card,box_card]
  have h₁ : ((L:ℤ)+1-(-2)).toNat = L+3 := by omega
  have h₂ : ((L:ℤ)-1+1-(-1)).toNat = L+1 := by omega
  rw [h₁,h₂]
  have eq : (L+3)^3 = (L+1)^3+(6*L^2+24*L+26) := by ring
  omega

/-- Every neighbour of a measured B site is saturated. This leaves all
measured spins out of both the pins and the deleted B stars. -/
theorem measured_separated (L : ℕ) (p : Cell) (hp : p ∈ box 0 ((L:ℤ)-1)) :
    p ∉ unsaturated L ∧ ∀ i, p-axis i ∉ unsaturated L := by
  have no (q : Cell) (hq : q∈box (-1) ((L:ℤ)-1)) : q ∉ unsaturated L := by
    intro h
    have hn := (mem_filter.mp h).2
    rw [core_saturated L q hq] at hn
    simpa using hn
  rw [box_mem] at hp
  refine ⟨no _ ((box_mem ..).mpr (by omega)),?_⟩
  intro i
  apply no
  rw [box_mem]
  rcases p with ⟨x,y,z⟩
  fin_cases i <;> simp_all [axis] <;> omega

end
end AKLT.DiamondCollar
