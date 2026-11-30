/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondChessboard

/-! Two opposite walls cut an even cycle into two paths. The last edge
is present, and the reflected path has the opposite orientation at each
edge. Spin values on both shared walls are single variables. -/
namespace AKLT.DiamondCycleCut
open DiamondChessboard

abbrev Vertex (n : ℕ) := Fin (2*(n+1))
abbrev Step (n : ℕ) := Fin (n+1)
abbrev PathVertex (n : ℕ) := Fin (n+2)
abbrev Split (n : ℕ) := Bool ⊕ (Fin n ⊕ Fin n)
variable {n b : ℕ}

def posV (hb : b≤n+1) (i : PathVertex n) : Vertex n :=
  ⟨if b+i.val < 2*(n+1) then b+i.val else 0,by split <;> omega⟩
def negV (hb : b≤n+1) (i : PathVertex n) : Vertex n :=
  ⟨if i.val≤b then b-i.val else 2*(n+1)+b-i.val,by split <;> omega⟩
def posE (hb : b≤n+1) (i : Step n) : Vertex n := ⟨b+i.val,by omega⟩
def negE (hb : b≤n+1) (i : Step n) : Vertex n := negV hb i.succ
def successor (i : Vertex n) : Vertex n :=
  ⟨if i.val+1<2*(n+1) then i.val+1 else 0,by split <;> omega⟩

theorem walls (hb : b≤n+1) : posV hb 0=negV hb 0 ∧
    posV hb (Fin.last (n+1))=negV hb (Fin.last (n+1)) := by
  constructor <;> apply Fin.ext <;> simp only [posV,negV, Fin.val_zero,Fin.val_last] <;> split_ifs <;> omega

theorem path_edges (hb : b≤n+1) (i : Step n) :
    posE hb i=posV hb i.castSucc ∧ successor (posE hb i)=posV hb i.succ ∧
    negE hb i=negV hb i.succ ∧ successor (negE hb i)=negV hb i.castSucc := by
  refine ⟨?_,?_,rfl,?_⟩ <;> apply Fin.ext <;>
    simp only [posE,negE,posV,negV,successor,Fin.val_castSucc,Fin.val_succ] <;> split_ifs <;> omega

theorem reflected_edges (hb : b≤n+1) (i : Step n) :
    mirror (n+1) b hb (posE hb i)=negE hb i ∧
    mirror (n+1) b hb (negE hb i)=posE hb i := by
  have h : mirror (n+1) b hb (posE hb i)=negE hb i := by
    apply Fin.ext
    simp only [mirror,posE,negE,negV,Fin.val_succ]
    split_ifs <;> omega
  exact ⟨h,by rw [←h,mirror_involution (n+1) b hb]⟩

theorem sides (hb : b≤n+1) (i : Step n) :
    ¬leftSide (n+1) b (posE hb i) ∧ leftSide (n+1) b (negE hb i) := by
  simp only [leftSide,posE,negE,negV,Fin.val_succ]
  split_ifs <;> omega

theorem parity (hb : b≤n+1) (i : Step n) :
    ((negE hb i).val%2=0 ↔ (posE hb i).val%2≠0) := by
  simp only [negE,negV,posE,Fin.val_succ]
  split_ifs <;> omega

def edgeFun (hb : b≤n+1) : Bool × Step n → Vertex n
  | (false,j) => posE hb j
  | (true,j) => negE hb j

theorem edges_bijective (hb : b≤n+1) : Function.Bijective (edgeFun hb) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp⟩
  rintro ⟨a,i⟩ ⟨c,j⟩ h
  have he := congrArg Fin.val h
  cases a <;> cases c <;> simp only [edgeFun,negE,negV,posE,Fin.val_succ] at he <;>
    simp only [Prod.mk.injEq,Fin.ext_iff,true_and,Bool.false_ne_true,Bool.true_eq_false,false_and] <;>
    (try split_ifs at he) <;> omega

def whereAt (hb : b≤n+1) : Split n → Vertex n
  | .inl false => posV hb 0
  | .inl true => posV hb (Fin.last (n+1))
  | .inr (.inl j) => posV hb ⟨j.val+1,by omega⟩
  | .inr (.inr j) => negV hb ⟨j.val+1,by omega⟩

theorem vertices_bijective (hb : b≤n+1) : Function.Bijective (whereAt hb) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp; omega⟩
  intro a c h
  have he := congrArg Fin.val h
  rcases a with (a|j) | (i|j) <;> rcases c with (b'|c) | (k|l) <;>
    simp only [whereAt,posV,negV,Fin.val_zero,Fin.val_last] at he <;>
    simp only [Sum.inl.injEq,Sum.inr.injEq,Sum.inr_ne_inl,Sum.inl_ne_inr,
      Fin.ext_iff,Bool.false_ne_true,Bool.true_eq_false] <;> (try split_ifs at he) <;> omega

end AKLT.DiamondCycleCut
