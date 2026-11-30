/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondWalk

/-! Count trails by deleting each bond immediately after crossing it. A bond
is identified by its A endpoint and its direction. Recentring at the walker
makes the six-step computation independent of the starting vertex. -/

namespace AKLT.DiamondTrails
open DiamondWalk Finset

abbrev Label := Fin 4
abbrev Edge := Cell × Label

def edge (x : Site) (i : Label) : Edge :=
  (if x.2 then x.1-offset i else x.1, i)

def trailCount (x : Site) (used : List Edge) : ℕ → ℕ
  | 0 => 1
  | n+1 => ∑ i : Label, if edge x i ∈ used then 0 else
      trailCount (next x i) (edge x i :: used) n

private def localize (x : Site) (e : Edge) : Edge :=
  (if x.2 then x.1-e.1-offset e.2 else e.1-x.1, e.2)

private def move (i : Label) (e : Edge) : Edge := (offset i - e.1 - offset e.2, e.2)

private theorem localize_inj (x : Site) : Function.Injective (localize x) := by
  rcases x with ⟨x,_|_⟩ <;> rintro ⟨p,i⟩ ⟨q,j⟩ h <;>
    simp [localize] at h <;> obtain ⟨h,rfl⟩ := h <;> simp_all

private theorem localized_edge (x : Site) (i : Label) : localize x (edge x i) = (0,i) := by
  rcases x with ⟨x,_|_⟩ <;> simp [edge,localize]

private theorem localized_next (x : Site) (i : Label) (e : Edge) :
    localize (next x i) e = move i (localize x e) := by
  rcases x with ⟨x,_|_⟩ <;> rcases e with ⟨p,j⟩ <;> simp [localize,next,move] <;> abel

private def advance (u : List Edge) (i : Label) := (0,i) :: u.map (move i)

private def count (u : List Edge) : ℕ → ℕ
  | 0 => 1
  | n+1 => ∑ i : Label, if (0,i) ∈ u then 0 else count (advance u i) n

private theorem count_eq (n : ℕ) (x : Site) (u : List Edge) :
    trailCount x u n = count (u.map (localize x)) n := by
  induction n generalizing x u with
  | zero => rfl
  | succ n ih =>
    simp only [trailCount, count]
    apply sum_congr rfl
    intro i _
    have hm : (0,i) ∈ u.map (localize x) ↔ edge x i ∈ u := by
      rw [← localized_edge x i]
      exact List.mem_map_of_injective (localize_inj x)
    simp only [hm]
    split_ifs
    · rfl
    · rw [ih]
      congr 1
      simp only [List.map_cons, localized_next, localized_edge, move, sub_zero, sub_self,
        advance, List.map_map]
      rw [show localize (next x i) = move i ∘ localize x from funext (localized_next x i)]

private theorem count_antitone (n : ℕ) {u v : List Edge} (h : u ⊆ v) : count v n ≤ count u n := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    simp only [count]
    apply sum_le_sum
    intro i _
    split_ifs with hv hu hu
    · rfl
    · exact Nat.zero_le _
    · exact (hv (h hu)).elim
    · apply ih
      exact List.cons_subset_cons _ (List.map_subset _ h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem six_count (i : Label) : count [(0,i)] 6 ≤ 723 := by
  fin_cases i <;> decide +kernel

/-- Forgetting earlier edges only enlarges the set of admissible continuations. -/
private theorem prefix_le (p q B : ℕ) (h : ∀ (i : Label) u, (0,i) ∈ u → count u q ≤ B)
    (u : List Edge) (live : ∃ i : Label, (0,i) ∈ u) :
    count u (p+q) ≤ count u p * B := by
  induction p generalizing u with
  | zero => simpa [count] using h live.choose u live.choose_spec
  | succ p ih =>
    rw [Nat.succ_add, count, count, sum_mul]
    apply sum_le_sum
    intro i _
    split_ifs
    · simp
    · exact ih (advance u i) ⟨i, List.mem_cons_self ..⟩

private lemma one_le (i : Label) (u : List Edge) (h : (0,i) ∈ u) : count u 1 ≤ 3 := by
  refine (count_antitone 1 (u := [(0,i)]) (by simpa using h)).trans ?_
  fin_cases i <;> decide +kernel

private theorem blocks (b r : ℕ) (u : List Edge) (live : ∃ i : Label, (0,i) ∈ u) :
    count u (6*b+r) ≤ 723^b * 3^r := by
  induction b generalizing u with
  | zero =>
    simp only [Nat.mul_zero, zero_add, pow_zero, one_mul]
    induction r generalizing u with
    | zero => simp [count]
    | succ r ih =>
      rw [pow_succ]
      exact (prefix_le r 1 3 one_le u live).trans (Nat.mul_le_mul_right 3 (ih u live))
  | succ b ih =>
    rw [show 6*(b+1)+r = 6*b+r+6 by omega, pow_succ]
    refine (prefix_le (6*b+r) 6 723 (fun i v hi => ?_) u live).trans ?_
    · exact (count_antitone 6 (u := [(0,i)]) (by simpa using hi)).trans (six_count i)
    · calc
        _ ≤ (723^b*3^r)*723 := Nat.mul_le_mul_right _ (ih u live)
        _ = _ := by ring

/-- Bound for all trails from any physical site, with a final partial block. -/
theorem trail_blocks (x : Site) (b r : ℕ) :
    trailCount x [] (6*b+r+1) ≤ 4 * (723^b * 3^r) := by
  rw [count_eq]
  simp only [List.map_nil, count, List.not_mem_nil, if_false]
  calc
    _ ≤ ∑ _ : Label, 723^b * 3^r :=
      sum_le_sum fun i _ => blocks b r (advance [] i) ⟨i, List.mem_cons_self ..⟩
    _ = _ := by simp

noncomputable def weight (x : Site) (n : ℕ) : ℝ := trailCount x [] n / (3:ℝ)^n

theorem weight_blocks (x : Site) (b r : ℕ) :
    weight x (6*b+r+1) ≤ (4/3:ℝ)*(723/729)^b := by
  unfold weight
  have h : (trailCount x [] (6*b+r+1):ℝ) ≤ 4*(723^b*3^r) := by exact_mod_cast trail_blocks x b r
  apply (div_le_iff₀ (by positivity)).2
  refine h.trans_eq ?_
  rw [pow_succ, pow_add, pow_mul, div_pow]
  norm_num only
  field_simp

private theorem partial_blocks (x : Site) (b : ℕ) :
    ∑ j ∈ range (6*b), weight x (j+1) ≤ 972 * (1-(723/729:ℝ)^b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add]
    have block := sum_le_sum (s := range 6) (fun r _ => weight_blocks x b r)
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat] at block
    refine (add_le_add ih block).trans_eq ?_
    rw [pow_succ]
    ring

private theorem partial_bound (x : Site) (n : ℕ) :
    ∑ j ∈ range n, weight x j ≤ 973 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    have h := sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show n ≤ 6*n by omega))
      (f := fun j => weight x (j+1)) (by intros; unfold weight; positivity)
    have h0 : weight x 0 = 1 := by simp [weight, trailCount]
    rw [h0]
    linarith [h.trans (partial_blocks x n), pow_nonneg (by norm_num : 0 ≤ (723/729:ℝ)) n]

theorem weight_summable (x : Site) : Summable (weight x) :=
  summable_of_sum_range_le (fun _ => by unfold weight; positivity) (partial_bound x)

/-- Uniform row sum, including the empty trail. -/
theorem row_sum_le (x : Site) : ∑' n, weight x n ≤ 973 :=
  (weight_summable x).tsum_le_of_sum_range_le (partial_bound x)

end AKLT.DiamondTrails
