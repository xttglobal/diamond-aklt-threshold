/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic

namespace AKLT.DiamondReturn

/-- Normalized central binomial mass on a one-dimensional walk. -/
noncomputable def mass (m : ℕ) : ℝ := (m.centralBinom : ℝ) / 4 ^ m

theorem mass_succ (m : ℕ) :
    mass (m + 1) = mass m * (2 * m + 1) / (2 * m + 2) := by
  have h : ((m : ℝ) + 1) * ((m+1).centralBinom : ℝ) =
      2 * (2 * m + 1) * (m.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  unfold mass
  rw [pow_succ]
  field_simp
  linear_combination 2 * h

/-- Uniform squared central-binomial estimate used for the Green-function tail. -/
theorem mass_sq_bound (m : ℕ) : (3 * (m : ℝ) + 1) * mass m ^ 2 ≤ 1 := by
  induction m with
  | zero => norm_num [mass, Nat.centralBinom]
  | succ m ih =>
    rw [mass_succ, Nat.cast_succ, div_pow]
    rw [← mul_div_assoc, div_le_one (by positivity)]
    have hcoeff : (3 * ((m : ℝ) + 1) + 1) * (2 * m + 1)^2 ≤
        (3 * m + 1) * (2 * m + 2)^2 := by nlinarith
    calc
      _ ≤ mass m ^ 2 * ((3 * m + 1) * (2 * m + 2)^2) := by
        simpa only [mul_pow, mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left hcoeff (sq_nonneg (mass m))
      _ ≤ _ := by
        simpa only [one_mul, mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_right ih (sq_nonneg (2 * (m : ℝ) + 2))

/-- Exact initial contribution, grouping four edge labels into two pairs. -/
def groupedReturn (k : ℕ) : ℚ :=
  (∑ j ∈ Finset.range (k+1), ((k.choose j : ℚ)^2 *
    (j.centralBinom : ℚ) * ((k-j).centralBinom : ℚ))) / 16^k

theorem first_sixteen :
    ∑ k ∈ Finset.range 16, groupedReturn k =
      (453705094875661 : ℚ) / 281474976710656 := by decide +kernel

theorem mass_nonneg (m : ℕ) : 0 ≤ mass m := by unfold mass; positivity

private theorem mass_sq_le (m : ℕ) : mass m ^ 2 ≤ 1 / ((m : ℝ) + 1) := by
  apply (le_div_iff₀ (by positivity)).2
  have h := mass_sq_bound m
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg (mass m))]

/-- Vandermonde with one extra choice in the second row. -/
private theorem shifted_vandermonde (k : ℕ) :
    ∑ j ∈ Finset.range (k+1), k.choose j * (k+1).choose (j+1) =
      (k+(k+1)).choose k := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range_succ_iff.mp hj
  have h := Nat.choose_symm (show j+1 ≤ k+1 by omega)
  simpa [Nat.add_sub_add_right] using congrArg (k.choose j * ·) h.symm

private noncomputable def weight (k j : ℕ) : ℝ := (k.choose j : ℝ)^2 / 4^k

private theorem grouped_factorization (k : ℕ) :
    (groupedReturn k : ℝ) =
      ∑ j ∈ Finset.range (k+1), weight k j * (mass j * mass (k-j)) := by
  unfold groupedReturn weight mass
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range_succ_iff.mp hj
  have hpow : (4:ℝ)^j * 4^(k-j) = 4^k := by
    rw [← pow_add, Nat.add_sub_of_le hj']
  have h16 : (16:ℝ)^k = 4^k * 4^k := by rw [← mul_pow]; norm_num
  rw [h16]
  field_simp
  linear_combination (k.choose j : ℝ)^2 * j.centralBinom * (k-j).centralBinom * hpow

theorem grouped_nonneg (k : ℕ) : 0 ≤ (groupedReturn k : ℝ) := by
  rw [grouped_factorization]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (by unfold weight; positivity)
    (mul_nonneg (mass_nonneg _) (mass_nonneg _))

/-- A telescoping majorant for the whole tail. Symmetry in the two label
groups turns the arithmetic mean of the squared masses into one reciprocal
binomial moment. -/
theorem grouped_le_difference (k : ℕ) :
    (groupedReturn k : ℝ) ≤ 4 * (mass k - mass (k+1)) := by
  let f (j : ℕ) := weight k j / ((j:ℝ)+1)
  have point (j : ℕ) (hj : j ≤ k) :
      weight k j * (mass j * mass (k-j)) ≤ (f j + f (k-j))/2 := by
    have hw : weight k (k-j) = weight k j := by simp [weight, Nat.choose_symm hj]
    have h := mul_le_mul_of_nonneg_left (show mass j * mass (k-j) ≤
        (1/((j:ℝ)+1) + 1/(((k-j:ℕ):ℝ)+1))/2 by
      nlinarith [sq_nonneg (mass j - mass (k-j)), mass_sq_le j, mass_sq_le (k-j)])
      (show 0 ≤ weight k j by unfold weight; positivity)
    dsimp [f]
    rw [hw]
    exact h.trans_eq (by ring)
  have hsum : (groupedReturn k : ℝ) ≤ ∑ j ∈ Finset.range (k+1), f j := by
    rw [grouped_factorization]
    refine (Finset.sum_le_sum fun j hj => point j (Finset.mem_range_succ_iff.mp hj)).trans_eq ?_
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    have hr := Finset.sum_range_reflect f (k+1)
    simp only [Nat.add_sub_cancel] at hr
    rw [hr]
    ring
  have hsum' : (∑ j ∈ Finset.range (k+1), f j) =
      ((k+(k+1)).choose k : ℝ) / (((k:ℝ)+1)*4^k) := by
    rw [← shifted_vandermonde]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    have h : ((k:ℝ)+1) * k.choose j = ((k+1).choose (j+1):ℝ) * ((j:ℝ)+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq k j
    dsimp [f, weight]
    field_simp
    linear_combination (k.choose j : ℝ) * h
  have hmid : (k+(k+1)).choose k ≤ 2 * k.centralBinom := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · decide
    rw [show k+(k+1) = (2*k)+1 by omega, Nat.choose_succ_left _ _ hk]
    exact (by
      have h := Nat.choose_le_centralBinom (k-1) k
      change _ ≤ 2 * (2*k).choose k
      unfold Nat.centralBinom at h
      omega)
  have hmid' : ((k+(k+1)).choose k : ℝ) ≤ 2 * (k.centralBinom:ℝ) := by exact_mod_cast hmid
  rw [hsum'] at hsum
  refine hsum.trans ((div_le_div_of_nonneg_right hmid' (by positivity)).trans_eq ?_)
  rw [mass_succ]
  unfold mass
  field_simp
  ring

private theorem tail_bound (n : ℕ) :
    ∑ j ∈ Finset.range n, (groupedReturn (16+j) : ℝ) ≤
      4 * (mass 16 - mass (16+n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (add_le_add ih (grouped_le_difference (16+n))).trans_eq (by rw [← Nat.add_assoc]; ring)

theorem grouped_summable : Summable (fun k => (groupedReturn k : ℝ)) := by
  apply (summable_nat_add_iff 16).mp
  apply summable_of_sum_range_le (c := 4 * mass 16) (fun j => grouped_nonneg _)
  intro n
  simpa only [Nat.add_comm 16] using (tail_bound n).trans
    (show 4 * (mass 16 - mass (16+n)) ≤ 4 * mass 16 by linarith [mass_nonneg (16+n)])

theorem grouped_green_lt : ∑' k, (groupedReturn k : ℝ) < 9/4 := by
  rw [← grouped_summable.sum_add_tsum_nat_add 16]
  have head : (∑ k ∈ Finset.range 16, (groupedReturn k : ℝ)) =
      (453705094875661 : ℝ) / 281474976710656 := by
    simpa using congrArg (fun q : ℚ => (q : ℝ)) first_sixteen
  have tail : ∑' j, (groupedReturn (j+16) : ℝ) ≤ 4 * mass 16 := by
    apply Real.tsum_le_of_sum_range_le (fun j => grouped_nonneg _)
    intro n
    simpa only [Nat.add_comm 16] using (tail_bound n).trans
      (show 4 * (mass 16 - mass (16+n)) ≤ 4 * mass 16 by linarith [mass_nonneg (16+n)])
  have m := mass_sq_bound 16
  norm_num at m
  rw [head]
  have hm : mass 16 ≤ 1/7 := by nlinarith [mass_nonneg 16]
  linarith

end AKLT.DiamondReturn
