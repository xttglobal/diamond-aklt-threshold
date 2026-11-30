/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondReturn
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! Count nearest-neighbour paths by convolution. A primitive cell is
indexed by three integers. In these coordinates the four positive half-step
offsets are (1,1,0), (1,0,0), (0,0,1), (0,0,0). The first three form
an integral basis, and the last bond stays within the cell. -/

namespace AKLT.DiamondWalk

open Finset
abbrev Cell := ℤ × ℤ × ℤ
abbrev Site := Cell × Bool
abbrev Kernel := AddMonoidAlgebra ℕ Cell

def offset : Fin 4 → Cell := ![(1,1,0), (1,0,0), (0,0,1), (0,0,0)]

/-- False is the A site. Crossing the same labelled edge twice is the identity. -/
def next (x : Site) (i : Fin 4) : Site :=
  (if x.2 then x.1 - offset i else x.1 + offset i, !x.2)

theorem next_involution (x : Site) (i : Fin 4) : next (next x i) i = x := by
  rcases x with ⟨x, _ | _⟩ <;> simp [next]

noncomputable section

private def atom (p : Cell) : Kernel := AddMonoidAlgebra.single p 1

/-- Displacement counting measure for one step from the indicated sublattice. -/
def step (s : ℤ) : Kernel :=
  (atom (s,s,0) + atom (s,0,0)) + (atom (0,0,s) + atom (0,0,0))

theorem step_from_site (b : Bool) :
    step (if b then -1 else 1) =
      ∑ i : Fin 4, atom (next ((0 : Cell),b) i).1 := by
  cases b <;> simp [step, next, offset, Fin.sum_univ_four, add_assoc]

/-- Unnormalized cell law after n individual steps from the A origin.
Multiplication is convolution of finitely supported counting measures. -/
def paths : ℕ → Kernel
  | 0 => 1
  | n+1 => paths n * step (if n % 2 = 0 then 1 else -1)

def returnProb (n : ℕ) : ℚ :=
  if n % 2 = 0 then ((paths n).coeff 0 : ℚ) / 4^n else 0

theorem odd_return (k : ℕ) : returnProb (2*k+1) = 0 := by simp [returnProb]

private theorem paths_even (k : ℕ) : paths (2*k) = step 1 ^ k * step (-1) ^ k := by
  induction k with
  | zero => simp [paths]
  | succ k ih =>
    rw [Nat.mul_succ]
    simp [paths, ih, pow_succ]
    ac_rfl

private theorem binomial (x y : Kernel) (k : ℕ) :
    (x+y)^k = ∑ j ∈ range (k+1), k.choose j • (x^j*y^(k-j)) := by
  rw [add_pow]
  simp [nsmul_eq_mul, mul_comm]

private def count (k j a b : ℕ) := k.choose j * j.choose a * (k-j).choose b
private def position (s : ℤ) (j a b : ℕ) : Cell := (j*s,a*s,b*s)

private lemma atom_nsmul (n : ℕ) (p : Cell) (c : ℕ) :
    n • (AddMonoidAlgebra.single p c : Kernel) = AddMonoidAlgebra.single p (n*c) := by
  simp [AddMonoidAlgebra.smul_single]

private theorem expand (s : ℤ) (k : ℕ) :
    step s ^ k = ∑ j ∈ range (k+1), ∑ a ∈ range (j+1), ∑ b ∈ range (k-j+1),
      AddMonoidAlgebra.single (position s j a b) (count k j a b) := by
  rw [step, binomial]
  apply sum_congr rfl
  intro j _
  rw [binomial, binomial]
  simp only [sum_mul, mul_sum, Finset.smul_sum, smul_mul_assoc, mul_smul_comm]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b _
  have ha' := mem_range_succ_iff.mp ha
  simp only [atom, AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_mul_single,
    mul_one, atom_nsmul, count]
  congr 1
  · ext <;> simp [position, Nat.cast_sub ha', sub_mul]
  · ring

private lemma evaluate_negative (k j a b : ℕ) (hj : j ≤ k) (ha : a ≤ j) (hb : b ≤ k-j) :
    (step (-1) ^ k).coeff (-position 1 j a b) = count k j a b := by
  rw [expand]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single_apply]
  have eqpos (i c d : ℕ) : position (-1) i c d = -position 1 j a b ↔
      i=j ∧ c=a ∧ d=b := by simp [position, Prod.ext_iff]
  simp_rw [eqpos]
  simp [Finset.sum_ite_irrel, hj, ha, hb, ite_and]

private theorem even_count (k : ℕ) :
    (paths (2*k)).coeff 0 = ∑ j ∈ range (k+1),
      k.choose j ^ 2 * j.centralBinom * (k-j).centralBinom := by
  rw [paths_even, expand 1]
  simp only [sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply sum_congr rfl
  intro j hj
  calc
    _ = ∑ a ∈ range (j+1), ∑ b ∈ range (k-j+1), (count k j a b)^2 := by
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      rw [AddMonoidAlgebra.coeff_single_mul_apply]
      simp only [add_zero, evaluate_negative k j a b (mem_range_succ_iff.mp hj)
        (mem_range_succ_iff.mp ha) (mem_range_succ_iff.mp hb), sq]
    _ = _ := by
      simp only [count, mul_pow, ← mul_sum, Nat.sum_range_choose_sq, Nat.centralBinom]
      rw [← sum_mul, ← mul_sum, Nat.sum_range_choose_sq]

/-- Identification with the grouped binomial expression, including k=0. -/
theorem even_return (k : ℕ) : returnProb (2*k) = DiamondReturn.groupedReturn k := by
  simp only [returnProb, Nat.mul_mod_right, if_true, even_count, DiamondReturn.groupedReturn]
  push_cast
  rw [pow_mul]
  norm_num

def green : ℝ := ∑' n, (returnProb n : ℝ)

theorem return_hasSum : HasSum (fun n => (returnProb n : ℝ))
    (∑' k, (DiamondReturn.groupedReturn k : ℝ)) := by
  have he : HasSum (fun k => (returnProb (2*k) : ℝ)) (∑' k, (DiamondReturn.groupedReturn k : ℝ)) := by
    simpa only [even_return] using DiamondReturn.grouped_summable.hasSum
  have ho : HasSum (fun k => (returnProb (2*k+1) : ℝ)) 0 := by
    simpa only [odd_return, Rat.cast_zero] using (hasSum_zero (β := ℕ) (α := ℝ))
  simpa only [add_zero] using HasSum.even_add_odd (f := fun n => (returnProb n : ℝ)) he ho

theorem green_lt : green < 9/4 := by
  rw [green, return_hasSum.tsum_eq]
  exact DiamondReturn.grouped_green_lt

theorem moment_floor_pos (M : ℕ) (hM : 2 ≤ M) : 0 < 1 - 4*green/(4*M+2) := by
  have hm : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hd : 0 < 4*(M:ℝ)+2 := by positivity
  rw [sub_pos, div_lt_one hd]
  linarith [green_lt]

end
end AKLT.DiamondWalk
