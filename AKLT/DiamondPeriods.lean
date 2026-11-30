/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondCollar
import Mathlib.GroupTheory.OrderOfElement

/-! Disjoint translates of any fixed local support occur with positive
density in a cell cube, even when periodicity is given by an arbitrary
finite-index subgroup. -/
namespace AKLT.DiamondPeriods
open DiamondWalk DiamondState DiamondCollar Finset
noncomputable section
def coord (p : Cell) : Cell := (p.2.1,p.1-p.2.1,p.2.2)
theorem coord_inv (p : Cell) : primitive (coord p)=p := by
  rcases p with ⟨a,b,c⟩; simp [coord,primitive]
theorem inv_coord (p : Cell) : coord (primitive p)=p := by
  rcases p with ⟨a,b,c⟩; simp [coord,primitive]

def radius (x : Site) : ℕ :=
  (coord x.1).1.natAbs + (coord x.1).2.1.natAbs + (coord x.1).2.2.natAbs
def bound (S : Finset Site) := ∑ x ∈ S, radius x
theorem enclosed {S : Finset Site} {x : Site} (h : x∈S) :
    coord x.1 ∈ box (-(bound S:ℤ)) (bound S) := by
  have hs : radius x≤bound S := single_le_sum (fun _ _ => Nat.zero_le _) h
  rw [box_mem]
  unfold radius at hs
  omega

def width (H : AddSubgroup Cell) (S : Finset Site) := H.index*(2*bound S+1)
theorem wide (H : AddSubgroup Cell) [H.FiniteIndex] (S : Finset Site) : 2*bound S < width H S := by
  have hh : 1≤H.index := Nat.one_le_iff_ne_zero.mpr AddSubgroup.FiniteIndex.index_ne_zero
  have h : 2*bound S+1 ≤ width H S := by simpa [width] using Nat.mul_le_mul_right (2*bound S+1) hh
  omega

abbrev Positions (N : ℕ) := Fin N × Fin N × Fin N
def position {N : ℕ} (j : Positions N) : Cell := (j.1.val+1,j.2.1.val+1,j.2.2.val+1)
def period (H : AddSubgroup Cell) (S : Finset Site) {N : ℕ} (j : Positions N) :=
  width H S • primitive (position j)
theorem period_mem (H : AddSubgroup Cell) (S : Finset Site) {N : ℕ} (j : Positions N) :
    period H S j ∈ H := by
  simpa [period,width,mul_nsmul,mul_assoc] using H.nsmul_index_mem ((2*bound S+1) • primitive (position j))

def translate (p : Cell) (x : Site) : Site := (p+x.1,x.2)
theorem translate_coord (H : AddSubgroup Cell) (S : Finset Site) {N : ℕ} (j : Positions N) (s : Site) :
    coord (translate (period H S j) s).1=width H S • position j+coord s.1 := by
  rcases s with ⟨⟨a,b,c⟩,q⟩
  simp [translate,period,primitive,coord,position,Prod.ext_iff,nsmul_eq_mul]
  <;> ring

private theorem distinguish {d R a b x y : ℤ} (hd : 2*R<d)
    (hx : -R≤x ∧ x≤R) (hy : -R≤y ∧ y≤R) (he : d*a+x=d*b+y) : a=b := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with h | h
  · have := mul_le_mul_of_nonneg_left (show a+1≤b by omega) (by omega : 0≤d)
    linarith
  · have := mul_le_mul_of_nonneg_left (show b+1≤a by omega) (by omega : 0≤d)
    linarith

theorem disjoint_translates (H : AddSubgroup Cell) [H.FiniteIndex] (S : Finset Site) (N : ℕ) :
    Function.Injective (fun p : Positions N × S => translate (period H S p.1) p.2.val) := by
  rintro ⟨⟨a,b,c⟩,s⟩ ⟨⟨a',b',c'⟩,t⟩ he
  have eq := congrArg (fun x : Site => coord x.1) he
  simp only [translate_coord,position,Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,
    Prod.snd_add,nsmul_eq_mul] at eq
  have hs := (box_mem ..).mp (enclosed s.property)
  have ht := (box_mem ..).mp (enclosed t.property)
  have hd : 2*(bound S:ℤ)<width H S := by exact_mod_cast wide H S
  have e₁ : (a.val:ℤ)+1=(a'.val:ℤ)+1 := distinguish hd hs.1 ht.1 eq.1
  have e₂ : (b.val:ℤ)+1=(b'.val:ℤ)+1 := distinguish hd hs.2.1 ht.2.1 eq.2.1
  have e₃ : (c.val:ℤ)+1=(c'.val:ℤ)+1 := distinguish hd hs.2.2 ht.2.2 eq.2.2
  obtain rfl : a=a' := Fin.ext (by omega)
  obtain rfl : b=b' := Fin.ext (by omega)
  obtain rfl : c=c' := Fin.ext (by omega)
  have cell := congrArg (fun x : Site => x.1) he
  have side := congrArg (fun x : Site => x.2) he
  have et : s=t := Subtype.ext (Prod.ext (add_left_cancel cell) side)
  rw [et]

private theorem inside {d R x j N : ℤ} (hd : 2*R<d) (hr : 0≤R) (hx : -R≤x ∧ x≤R)
    (hj : 0≤j ∧ j<N) : 0≤d*(j+1)+x ∧ d*(j+1)+x<d*(N+2) := by
  have h₁ := mul_nonneg (by omega : 0≤d) hj.1
  have h₂ := mul_le_mul_of_nonneg_left (by omega : j+1≤N) (by omega : 0≤d)
  constructor <;> linarith

theorem within (H : AddSubgroup Cell) [H.FiniteIndex] (S : Finset Site) {N : ℕ}
    (j : Positions N) (s : S) :
    translate (period H S j) s.val∈cube (width H S*(N+2)) := by
  let x := translate (period H S j) s.val
  let L := width H S*(N+2)
  have hd : 2*(bound S:ℤ)<width H S := by exact_mod_cast wide H S
  have hs := (box_mem ..).mp (enclosed s.property)
  have h (i : Fin N) : 0≤(i.val:ℤ) ∧ (i.val:ℤ)<N := by omega
  have Hx : (0≤(coord x.1).1 ∧ (coord x.1).1<L) ∧
      (0≤(coord x.1).2.1 ∧ (coord x.1).2.1<L) ∧
      (0≤(coord x.1).2.2 ∧ (coord x.1).2.2<L) := by
    dsimp only [x,L]
    rw [translate_coord]
    push_cast
    exact ⟨inside hd (by positivity) hs.1 (h j.1),inside hd (by positivity) hs.2.1 (h j.2.1),
      inside hd (by positivity) hs.2.2 (h j.2.2)⟩
  let fin (v : ℤ) (hv : 0≤v ∧ v<L) : Fin L := ⟨v.toNat,by omega⟩
  apply mem_image.mpr
  refine ⟨((fin _ Hx.1,fin _ Hx.2.1,fin _ Hx.2.2),x.2),mem_univ _,?_⟩
  simpa [fin,Int.toNat_of_nonneg Hx.1.1,Int.toNat_of_nonneg Hx.2.1.1,
    Int.toNat_of_nonneg Hx.2.2.1] using congrArg (fun p => (p,x.2)) (coord_inv x.1)

end
end AKLT.DiamondPeriods
