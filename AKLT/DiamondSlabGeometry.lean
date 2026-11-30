/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondFold
import Mathlib.Data.ZMod.Basic

/-! Integer coordinates for the direction-adapted torus. The transverse
coordinate is corrected by half the level, so each integer reflection
fixes both transverse indices pointwise, including at the closing wall. -/
namespace AKLT.DiamondSlabGeometry
open DiamondFold
noncomputable section
abbrev Slab := ℤ × ℤ × ℤ

def coordinates (x : Coord) : Slab :=
  (x 0-x 1,x 1+(x 0-x 1)/2,x 2)
def fromCoordinates (p : Slab) (b : ℤ) : Coord :=
  let a := p.2.1-p.1/2
  ![p.1+a,a,p.2.2,b-(p.1+a)-a-p.2.2]

theorem coordinates_inverse (p : Slab) (b : ℤ) :
    coordinates (fromCoordinates p b)=p := by
  rcases p with ⟨t,r,k⟩
  simp [coordinates,fromCoordinates]

theorem from_inverse (x : Coord) :
    fromCoordinates (coordinates x) (∑ i, x i)=x := by
  funext i
  fin_cases i <;> simp [coordinates,fromCoordinates,Fin.sum_univ_four] <;> omega

def mirror (k : ℤ) (x : Coord) := x-(level 0 1 x-k) • root 0 1

theorem mirror_in_frame (k : ℤ) (x : Coord) :
    coordinates (mirror k x) = (2*k-(coordinates x).1,(coordinates x).2) := by
  simp [mirror,coordinates,level,root,unit,Pi.single_apply,Prod.ext_iff]
  omega

theorem pure_period (L : ℤ) (x : Coord) :
    coordinates (x+L • root 0 1) = ((coordinates x).1+2*L,(coordinates x).2) := by
  simp [coordinates,root,unit,Pi.single_apply,Prod.ext_iff]
  omega

def tangent₁ : Coord := ![1,1,0,-2]
def tangent₂ : Coord := ![0,0,1,-1]

theorem tangential_periods (L : ℤ) (x : Coord) :
    coordinates (x+L • tangent₁) =
      ((coordinates x).1,(coordinates x).2.1+L,(coordinates x).2.2) ∧
    coordinates (x+L • tangent₂) =
      ((coordinates x).1,(coordinates x).2.1,(coordinates x).2.2+L) := by
  simp [coordinates,tangent₁,tangent₂,Prod.ext_iff] <;> omega

def endOf (p : Slab) (i : Fin 4) : Slab :=
  ![(p.1+1,p.2.1+p.1%2,p.2.2),(p.1-1,p.2.1+p.1%2,p.2.2),
    (p.1,p.2.1,p.2.2+1),p] i

theorem actual_edges (x : Coord) (i : Fin 4) : coordinates (x+unit i)=endOf (coordinates x) i := by
  fin_cases i <;> simp [coordinates,endOf,unit,Pi.single_apply,Prod.ext_iff] <;> omega

def residue (L : ℕ) (p : Slab) : ZMod (2*(L+1)) × ZMod (L+1) × ZMod (L+1) :=
  (p.1,p.2.1,p.2.2)

theorem closing_wall (L : ℕ) (x : Coord) :
    residue L (coordinates (x+((L+1:ℕ):ℤ) • root 0 1)) = residue L (coordinates x) := by
  rw [pure_period]
  simp only [residue,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  congr 2
  have h : (2:ZMod (2*(L+1)))*(L+1)=0 := by exact_mod_cast ZMod.natCast_self (2*(L+1))
  rw [Nat.cast_add_one,h,add_zero]

theorem folded_on_levels (k : ℤ) (x : Coord) :
    coordinates (fold 0 1 k x) = (k+((coordinates x).1-k)%2,(coordinates x).2) := by
  simp [fold,level,coordinates,root,unit,Pi.single_apply,Prod.ext_iff] <;> omega

end
end AKLT.DiamondSlabGeometry
