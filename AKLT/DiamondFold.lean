/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondWalk

/-! The width-one slab folds in four-coordinate diamond geometry.
An input period may double after a fold. Labels live on oriented A-to-B
edges even on a reflected slab. -/

namespace AKLT.DiamondFold
open DiamondWalk

abbrev Label := Fin 4
abbrev Coord := Label → ℤ

def unit (k : Label) : Coord := Pi.single k 1

def embed (v : Site) : Coord :=
  ![v.1.2.1, v.1.1-v.1.2.1, v.1.2.2, (if v.2 then 1 else 0)-v.1.1-v.1.2.2]

theorem embed_injective : Function.Injective embed := by
  rintro ⟨⟨a,b,c⟩,p⟩ ⟨⟨a',b',c'⟩,q⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  cases p <;> cases q <;> simp [embed] at * <;> omega

theorem embed_step (x : Site) (k : Label) :
    embed (next x k) = if x.2 then embed x - unit k else embed x + unit k := by
  rcases x with ⟨⟨a,b,c⟩,_|_⟩ <;> funext l <;> fin_cases k <;> fin_cases l <;>
    simp [next, embed, unit, offset, Pi.single_apply] <;> omega

def root (i j : Label) := unit i - unit j
def level (i j : Label) (x : Coord) := x i - x j

def fold (i j : Label) (b : ℤ) (x : Coord) : Coord :=
  x - ((level i j x - b)/2) • root i j

theorem level_fold (i j : Label) (h : i ≠ j) (b : ℤ) (x : Coord) :
    level i j (fold i j b x) = b + (level i j x - b)%2 := by
  simp [fold, level, root, unit, Pi.single_apply, h, Ne.symm h]
  omega

theorem fold_preserves_sublattice (i j : Label) (b : ℤ) (x : Coord) :
    ∑ k, fold i j b x k = ∑ k, x k := by
  simp [fold, root, unit, Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum, Pi.single_apply]

private theorem level_unit (i j k : Label) (x : Coord) :
    level i j (x + unit k) = level i j x +
      ((if k=i then 1 else 0) - (if k=j then 1 else 0)) := by
  simp [level, unit, Pi.single_apply, eq_comm]
  ring

/-- An edge remains an oriented bond. At an odd wall a longitudinal
direction can switch to the other longitudinal direction. -/
theorem fold_edge (i j : Label) (h : i ≠ j) (b : ℤ) (x : Coord) (k : Label) :
    ∃ l : Label, fold i j b (x+unit k) = fold i j b x + unit l := by
  let q := (level i j x-b)/2
  let q' := (level i j (x+unit k)-b)/2
  have he : fold i j b (x+unit k) = fold i j b x + (unit k - (q'-q) • root i j) := by
    unfold fold
    change x + unit k - q' • root i j = x - q • root i j + (unit k - (q'-q) • root i j)
    rw [sub_smul]; abel
  rw [he]
  by_cases hi : k=i
  · subst k
    have hq : q'=q ∨ q'=q+1 := by dsimp [q,q']; rw [level_unit]; simp [h]; omega
    rcases hq with e | e
    · exact ⟨i,by simp [e]⟩
    · exact ⟨j,by simp [e,root]⟩
  · by_cases hj : k=j
    · subst k
      have hq : q'=q ∨ q'=q-1 := by dsimp [q,q']; rw [level_unit]; simp [hi]; omega
      rcases hq with e | e
      · exact ⟨j,by simp [e]⟩
      · exact ⟨i,by simp [e,root]⟩
    · have e : q'=q := by dsimp [q,q']; simp [level_unit,hi,hj]
      exact ⟨k,by simp [e]⟩

/-- Pointwise longitudinal closure of the repeated slab. This identity
also proves the collapse of the pair of outer endpoints at either
sublattice by translating one endpoint by the root. -/
theorem fold_root_period (i j : Label) (h : i ≠ j) (b : ℤ) (x : Coord) (a : ℤ) :
    fold i j b (x + a • root i j) = fold i j b x := by
  have hl : level i j (x+a • root i j) = level i j x+2*a := by
    simp [level,root,unit,Pi.single_apply,h,Ne.symm h]; ring
  have hq : (level i j (x+a • root i j)-b)/2 = (level i j x-b)/2 + a := by rw [hl]; omega
  simp only [fold, hq, add_smul]
  abel

theorem fold_incident_pair (i j : Label) (h : i ≠ j) (b : ℤ) (x : Coord) :
    fold i j b (x+unit i) = fold i j b (x+unit j) ∧
    fold i j b (x-unit i) = fold i j b (x-unit j) := by
  constructor
  · simpa [root, add_sub_cancel_right] using fold_root_period i j h b (x+unit j) 1
  · convert fold_root_period i j h b (x-unit j) (-1) using 2 <;> simp [root] <;> abel

theorem fold_period_transport (i j : Label) (b q : ℤ) (x a : Coord) :
    fold i j b (x+(2*q) • a) =
      fold i j b x + q • ((2:ℤ) • a - level i j a • root i j) := by
  have hl : level i j (x+(2*q) • a) = level i j x + 2*(q * level i j a) := by
    simp [level]; ring
  have hq : (level i j (x+(2*q) • a)-b)/2 = (level i j x-b)/2 + q*level i j a := by
    rw [hl]; omega
  simp only [fold, hq, add_smul, smul_sub, smul_smul, mul_comm q 2]
  abel

end AKLT.DiamondFold
