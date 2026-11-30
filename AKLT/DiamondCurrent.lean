/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondWalk
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Finitely supported electrical current, oriented in both directions with
the undirected energy equal to one half of the directed sum. -/

noncomputable section
namespace AKLT.DiamondCurrent

open DiamondWalk Finset
abbrev Mass := Site →₀ ℝ
abbrev Label := Fin 4
def origin : Site := (0,false)
def delta : Mass := Finsupp.single origin 1

private def flip (i : Label) : Site ≃ Site where
  toFun x := next x i
  invFun x := next x i
  left_inv x := next_involution x i
  right_inv x := next_involution x i

def shift (i : Label) : Mass →ₗ[ℝ] Mass := (Finsupp.domLCongr (flip i)).toLinearMap

theorem shift_apply (i : Label) (f : Mass) (x : Site) : shift i f x = f (next x i) :=
  Finsupp.equivMapDomain_apply ..

def transition : Mass →ₗ[ℝ] Mass := (1/4 : ℝ) • ∑ i, shift i

theorem transition_apply (f : Mass) (x : Site) :
    transition f x = (∑ i, f (next x i))/4 := by
  simp [transition, shift_apply, div_eq_inv_mul]

def dot : Mass →ₗ[ℝ] Mass →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun x => Finsupp.lapply x)

@[simp] private theorem dot_single (x : Site) (a : ℝ) (g : Mass) :
    dot (Finsupp.single x a) g = a * g x := by simp [dot]

theorem dot_value (f g : Mass) : dot f g = f.sum fun x a => a * g x := by
  simp [dot, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]

theorem dot_comm (f g : Mass) : dot f g = dot g f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f h hf hh => simp [hf, hh]
  | single x a =>
    rw [dot_single, dot_value]
    rw [Finsupp.sum_eq_single x]
    · simp [mul_comm]
    · intro y _ hy
      simp [Ne.symm hy]
    · simp

private theorem shift_single (i : Label) (x : Site) (a : ℝ) :
    shift i (Finsupp.single x a) = Finsupp.single (next x i) a := by
  exact Finsupp.domLCongr_single ..

private theorem dot_shift (i : Label) (f g : Mass) : dot (shift i f) g = dot f (shift i g) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f h hf hh => simp [hf, hh]
  | single x a => simp [shift_single, shift_apply]

private theorem dot_transition (f g : Mass) : dot (transition f) g = dot f (transition g) := by
  simp [transition, Finset.sum_apply, dot_shift]

def law (n : ℕ) := (transition ^ n) delta

private theorem law_succ (n : ℕ) : law (n+1) = transition (law n) := by
  simp [law, pow_succ', Module.End.mul_apply]

private def side (n : ℕ) : Bool := decide (n%2 ≠ 0)

private theorem side_succ (n : ℕ) : side (n+1) = !side n := by
  by_cases h : n%2 = 0
  · simp [side, h, show (n+1)%2 = 1 by omega]
  · simp [side, h, show (n+1)%2 = 0 by omega]

private theorem path_succ (n : ℕ) (x : Cell) :
    (paths (n+1)).coeff x = ∑ i : Label,
      (paths n).coeff (if side n then x+offset i else x-offset i) := by
  rw [paths, show (if n%2=0 then (1:ℤ) else -1) =
      (if side n then -1 else 1) by by_cases h : n%2=0 <;> simp [side,h]]
  rw [step_from_site, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (paths n * AddMonoidAlgebra.single (next ((0:Cell),side n) i).1 1).coeff x = _
  cases side n <;> simp [next, sub_eq_add_neg]

private theorem law_coeff (n : ℕ) (x : Cell) (b : Bool) :
    law n (x,b) = if b = side n then ((paths n).coeff x : ℝ)/4^n else 0 := by
  induction n generalizing b x with
  | zero =>
    cases b <;> simp [law, delta, origin, Finsupp.single_apply, side, paths,
      AddMonoidAlgebra.one_def]
  | succ n ih =>
    rw [law_succ, transition_apply, path_succ, side_succ, Nat.cast_sum, pow_succ]
    cases h : side n <;> cases b <;>
      simp [next, ih, h, Finset.sum_div, div_div]

theorem law_origin (n : ℕ) : law n origin = (returnProb n : ℝ) := by
  rw [origin, law_coeff, returnProb]
  split_ifs <;> simp_all [side]

theorem law_nonneg (n : ℕ) (x : Site) : 0 ≤ law n x := by
  rcases x with ⟨p,b⟩
  rw [law_coeff]
  split_ifs <;> positivity

theorem square_law (n : ℕ) : dot (law n) (law n) = (returnProb (2*n) : ℝ) := by
  have move (k l : ℕ) : dot (law k) (law l) = dot delta (law (k+l)) := by
    induction k generalizing l with
    | zero => simp [law, zero_add]
    | succ k ih => rw [law_succ, dot_transition, ← law_succ, ih, Nat.succ_add, Nat.add_succ]
  rw [move, delta, dot_single, one_mul, ← two_mul, law_origin]

theorem square_law_tends_to_zero :
    Filter.Tendsto (fun n => dot (law n) (law n)) Filter.atTop (nhds 0) := by
  simp only [square_law, even_return]
  exact DiamondReturn.grouped_summable.tendsto_atTop_zero

def potential (T : ℕ) : Mass := ∑ j ∈ range T, law j

def current (T : ℕ) (i : Label) : Mass := (1/4:ℝ) • (potential T - shift i (potential T))

theorem current_apply (T : ℕ) (i : Label) (x : Site) :
    current T i x = (potential T x - potential T (next x i))/4 := by
  simp [current, shift_apply, div_eq_inv_mul]

theorem current_reverse (T : ℕ) (i : Label) (x : Site) :
    current T i (next x i) = -current T i x := by
  rw [current_apply, current_apply, next_involution]
  ring

private theorem telescopes (T : ℕ) : potential T - transition (potential T) = delta - law T := by
  induction T with
  | zero => simp [potential,law]
  | succ T ih =>
    rw [potential, sum_range_succ, map_add, ← law_succ]
    change (potential T + law T) - (transition (potential T) + law (T+1)) = _
    rw [show potential T + law T - (transition (potential T) + law (T+1)) =
      potential T - transition (potential T) + law T - law (T+1) by abel, ih]
    abel

theorem divergence (T : ℕ) : ∑ i, current T i = delta - law T := by
  rw [← telescopes, transition, LinearMap.smul_apply, LinearMap.sum_apply]
  simp [current, smul_sub, sum_sub_distrib, Finset.smul_sum]
  module

/-- Count both oriented ends and divide by two. -/
def energy (T : ℕ) : ℝ := (∑ i, dot (current T i) (current T i))/2

private theorem shift_shift (i : Label) (f : Mass) : shift i (shift i f) = f := by
  ext x
  simp [shift_apply, next_involution]

theorem energy_identity (T : ℕ) : energy T = dot (potential T) (delta - law T)/4 := by
  have h (i : Label) : dot (current T i) (current T i) = dot (potential T) (current T i)/2 := by
    simp [current, map_sub, dot_shift, shift_shift]
    ring
  simp only [energy, h, ← Finset.sum_div, ← map_sum, divergence]
  ring

theorem energy_bound (T : ℕ) : energy T ≤ green/4 := by
  rw [energy_identity, map_sub, dot_comm (potential T) delta, delta, dot_single, one_mul]
  have hp (x : Site) : 0 ≤ potential T x := by
    simp only [potential, Finsupp.finsetSum_apply]
    exact sum_nonneg fun j _ => law_nonneg j x
  have hc : 0 ≤ dot (potential T) (law T) := by
    rw [dot_value]
    exact sum_nonneg fun x _ => mul_nonneg (hp x) (law_nonneg T x)
  have hG : potential T origin ≤ green := by
    simp only [potential, Finsupp.finsetSum_apply, law_origin, green]
    exact return_hasSum.summable.sum_le_tsum _ fun n _ => law_origin n ▸ law_nonneg n origin
  linarith

end AKLT.DiamondCurrent
