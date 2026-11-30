/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondSeamComparison

/-! Away from two planes the direction-adapted torus is two copies of
the ordinary torus. On each sheet the ordinary cell coordinates are
the level, the second primitive coordinate, and the third. -/
namespace AKLT.DiamondAdaptedCover
open DiamondSlabTransfer DiamondCycleCut
noncomputable section
abbrev Ordinary (n : ℕ) := Fin (n+1) × Cross n
abbrev Adapted (n : ℕ) := Vertex n × Cross n

def level {n : ℕ} (j : Fin 2) (l : Fin (n+1)) : Vertex n := finProdFinEquiv (j,l)

def pack (n : ℕ) : Fin 2 × Ordinary n ≃ Adapted n where
  toFun := fun ⟨j,l,y,z⟩ =>
    let t := level j l
    (t,y+(t.val/2:ℕ),z)
  invFun := fun ⟨t,r,z⟩ =>
    let p := finProdFinEquiv.symm t
    (p.1,p.2,r-(t.val/2:ℕ),z)
  left_inv := by rintro ⟨j,l,y,z⟩; simp [level]
  right_inv := by
    rintro ⟨t,r,z⟩
    have h : level (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2=t := finProdFinEquiv.apply_symm_apply t
    dsimp only
    rw [h,sub_add_cancel]

def ordinaryDest {n : ℕ} (p : Ordinary n) (i : Fin 4) : Ordinary n :=
  ![(p.1+1,p.2),(p.1-1,p.2.1+1,p.2.2),(p.1,destK p.2),p] i
def adaptedDest {n : ℕ} (p : Adapted n) (i : Fin 4) : Adapted n :=
  ![(successor p.1,destR p.1 p.2),(previous p.1,destR p.1 p.2),(p.1,destK p.2),p] i

private theorem next_level {n : ℕ} (j : Fin 2) (l : Fin (n+1)) (ht : l.val<n) :
    successor (level j l)=level j (l+1) ∧ (level j (l+1)).val=(level j l).val+1 := by
  have he := Fin.val_add_one_of_lt (show l<Fin.last n from ht)
  have val (a : Fin (n+1)) : (level j a).val=a.val+(n+1)*j.val := rfl
  have hh : (level j (l+1)).val=(level j l).val+1 := by rw [val,val,he]; omega
  refine ⟨Fin.ext ?_,hh⟩
  have hi := (level j (l+1)).isLt
  change (if _ then _ else _)=_
  rw [if_pos (by omega),hh]

private theorem prior_level {n : ℕ} (j : Fin 2) (l : Fin (n+1)) (ht : l≠0) :
    previous (level j l)=level j (l-1) ∧ (level j (l-1)).val+1=(level j l).val := by
  have h₀ : 0<l.val := Nat.pos_of_ne_zero (by intro h; exact ht (Fin.ext h))
  have he := Fin.val_sub_one_of_ne_zero ht
  have hi : (l-1).val<n := by have := l.isLt; omega
  have h := next_level j (l-1) hi
  rw [sub_add_cancel] at h
  exact ⟨(congrArg previous h.1).symm.trans (successor_previous _).2,h.2.symm⟩

def seam (n : ℕ) : Finset (Fin 2 × Ordinary n) :=
  Finset.univ ×ˢ (({0,Fin.last n} : Finset (Fin (n+1))) ×ˢ Finset.univ)

theorem card_seam (n : ℕ) : (seam n).card≤4*(n+1)^2 := by
  have h : ({0,Fin.last n} : Finset (Fin (n+1))).card ≤ 2 :=
    (Finset.card_insert_le ..).trans_eq (by simp)
  simp only [seam,Finset.card_product,Finset.card_univ,Fintype.card_fin,Fintype.card_prod,ZMod.card,Cross]
  nlinarith only [Nat.mul_le_mul_right ((n+1)*(n+1)) h]

theorem away {n : ℕ} (a : Fin 2 × Ordinary n) (ha : a∉seam n) (i : Fin 4) :
    adaptedDest (pack n a) i=pack n (a.1,ordinaryDest a.2 i) := by
  rcases a with ⟨j,l,y,z⟩
  have outside : l≠0 ∧ l≠Fin.last n := by simpa [seam] using ha
  have hl : l.val<n := by
    have hx : l.val≠n := fun h => outside.2 (Fin.ext h)
    exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ l.isLt) hx
  obtain ⟨hs,es⟩ := next_level j l hl
  obtain ⟨hp,ep⟩ := prior_level j l outside.1
  let t := level j l
  have eu : (level j (l+1)).val/2=t.val/2+t.val%2 := by dsimp [t]; omega
  have ed : 1+(level j (l-1)).val/2=t.val/2+t.val%2 := by dsimp [t]; omega
  fin_cases i
  · refine Prod.ext hs (Prod.ext ?_ rfl)
    change y+(t.val/2:ℕ)+(t.val%2:ℕ)=y+((level j (l+1)).val/2:ℕ)
    rw [eu,Nat.cast_add,add_assoc]
  · refine Prod.ext hp (Prod.ext ?_ rfl)
    change y+(t.val/2:ℕ)+(t.val%2:ℕ)=y+1+((level j (l-1)).val/2:ℕ)
    have he : (1:ZMod (n+1))+(((level j (l-1)).val/2:ℕ):ZMod (n+1))=
        ((t.val/2:ℕ):ZMod (n+1))+((t.val%2:ℕ):ZMod (n+1)) := by
      simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun k : ℕ => (k : ZMod (n+1))) ed
    simp only [add_assoc,he]
  · rfl
  · rfl

theorem compare_sheets {J : Type*} (M : ℕ) (a b : ℝ) (ha : 0<a) (hb : a≤b) :
    ∃ K : ℝ, 0≤K ∧ ∀ (H : J → C(DiamondStars.Spin × DiamondStars.Spin,ℝ)),
      (∀ j q, a≤H j q ∧ H j q≤b) → ∀ (n : ℕ) (c : Ordinary n → Fin 4 → J),
      |Real.log (DiamondSeamComparison.Z M H adaptedDest (fun t => c (((pack n).symm t).2)))-
        2*Real.log (DiamondSeamComparison.Z M H ordinaryDest c)| ≤ (4*(n+1:ℝ)^2)*K := by
  obtain ⟨K,hK,h⟩ := DiamondSeamComparison.log_comparison (J := J) M a b ha hb
  refine ⟨K,hK,?_⟩
  intro H hH n c
  let e := pack n
  have cut := h H hH (fun x i => e.symm (adaptedDest (e x) i))
    (fun p : Fin 2 × Ordinary n => fun i => (p.1,ordinaryDest p.2 i))
    (fun x => c x.2) (fun x => c x.2) (seam n) (fun x hx => ⟨funext (fun i => by
      rw [away x hx i,e.symm_apply_apply]),rfl⟩)
  have blocks := DiamondSeamComparison.blocks M H (fun _ : Fin 2 => @ordinaryDest n) (fun _ : Fin 2 => c)
  rw [DiamondSeamComparison.relabel e]
  simp only [e,Equiv.symm_apply_apply] at *
  rw [blocks,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Real.log_pow] at cut
  refine cut.trans (mul_le_mul_of_nonneg_right ?_ hK)
  exact_mod_cast card_seam n

end
end AKLT.DiamondAdaptedCover
