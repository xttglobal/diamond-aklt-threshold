/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondRepeatedSlab

/-! Every incident star of the reflected array is read at a single
incident star of the input. Its two longitudinal bonds have one image,
on either sublattice. This includes the closing slab of the cyclic torus. -/
namespace AKLT.DiamondFoldIncidence
open DiamondSlabTransfer DiamondRepeatedSlab DiamondCycleCut
noncomputable section
variable {J : Type*} {n : ℕ}

def backR (t : Vertex n) (p : Cross n) : Cross n := (p.1-(t.val%2:ℕ),p.2)
def backK (p : Cross n) : Cross n := (p.1,p.2-1)

def incoming (t : Vertex n) (p : Cross n) (j : Fin 4) : Vertex n × Cross n :=
  ![(previous t,backR (previous t) p),(successor t,backR (successor t) p),(t,backK p),(t,p)] j

def incident (g : DiamondSlabTransfer.Array n J) (b : Bool) (t : Vertex n) (p : Cross n) (j : Fin 4) :=
  if b then g (incoming t p j).1 (incoming t p j).2 j else g t p j

def parent (k t : Vertex n) := if t.val%2=k.val%2 then k else successor k
def direction (k t : Vertex n) (b : Bool) (j : Fin 4) : Fin 4 :=
  if j.val<2 then if t.val%2=k.val%2 then (if b then 1 else 0) else (if b then 0 else 1) else j

private theorem nextParity (t : Vertex n) : (successor t).val%2=1-t.val%2 := by
  have := t.isLt
  simp only [successor]
  split <;> omega
private theorem prevParity (t : Vertex n) : (previous t).val%2=1-t.val%2 := by
  have h := nextParity (previous t)
  rw [(successor_previous t).1] at h
  omega

theorem read (g : DiamondSlabTransfer.Array n J) (k t : Vertex n) (p : Cross n) (b : Bool) (j : Fin 4) :
    incident (folded g k) b t p j=incident g b (parent k t) p (direction k t b j) := by
  rcases Nat.mod_two_eq_zero_or_one t.val with ht|ht <;>
    rcases Nat.mod_two_eq_zero_or_one k.val with hk|hk <;>
    cases b <;> fin_cases j <;>
    simp [incident,incoming,parent,direction,folded,backR,prevParity,nextParity,(successor_previous k).2,ht,hk]

theorem longitudinal (g : DiamondSlabTransfer.Array n J) (k t : Vertex n) (p : Cross n) (b : Bool) :
    incident (folded g k) b t p 0=incident (folded g k) b t p 1 := by
  simp only [read,direction]
  rfl

end
end AKLT.DiamondFoldIncidence
