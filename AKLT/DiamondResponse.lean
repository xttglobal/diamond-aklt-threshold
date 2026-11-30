/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondTrails

/-! Iteration of a one-mark inequality on the edge-deleting walk.
The remainder after N steps tends to zero even on the full infinite lattice. -/
namespace AKLT.DiamondResponse
open DiamondWalk DiamondTrails Finset Filter
open scoped Topology
noncomputable section
abbrev History := Site × List Edge
abbrev Field := History → ℝ

def step : Field →ₗ[ℝ] Field where
  toFun f h := (∑ i : Label, if edge h.1 i ∈ h.2 then 0 else f (next h.1 i, edge h.1 i :: h.2))/3
  map_add' f g := by
    funext h
    simp only [Pi.add_apply,← add_div, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  map_smul' a f := by
    funext h
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_div_assoc']
    rw [Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by split_ifs <;> simp

theorem step_mono : Monotone step := by
  intro f g h p
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ)≤3)
  exact sum_le_sum fun i _ => by split_ifs <;> first | exact le_rfl | exact h _

theorem iterated_count (N : ℕ) (h : History) :
    (step^N) (1:Field) h = (trailCount h.1 h.2 N : ℝ)/3^N := by
  induction N generalizing h with
  | zero => simp [trailCount]
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    change (∑ i : Label, if edge h.1 i ∈ h.2 then 0 else
      (step^n) 1 (next h.1 i,edge h.1 i :: h.2))/3 = _
    simp only [ih, trailCount,pow_succ,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
    rw [← div_div]
    apply congrArg (fun t : ℝ => t/3)
    rw [Finset.sum_div]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp

private theorem unroll (f : Field) (c K : ℝ) (hb : f ≤ K • (1:Field))
    (h : f ≤ c • (1:Field) + step f) (N : ℕ) :
    f ≤ c • (∑ j ∈ range N, (step^j) (1:Field)) + K • ((step^N) (1:Field)) := by
  induction N with
  | zero => simpa using hb
  | succ n ih =>
    have hi := add_le_add (le_refl (c • (1:Field))) (step_mono ih)
    refine h.trans (hi.trans_eq ?_)
    simp only [map_add,map_smul,map_sum,Finset.sum_range_succ',pow_succ',Module.End.mul_apply,
      pow_zero,Module.End.one_apply,smul_add]
    abel

/-- A uniformly bounded edge-deletion response satisfying the local source
inequality is at most 973 times the size of its source. -/
theorem response_bound (f : Field) (c K : ℝ) (hc : 0 ≤ c)
    (bounded : f ≤ K • (1:Field)) (source : f ≤ c • (1:Field) + step f) (x : Site) :
    f (x,[]) ≤ 973*c := by
  have finiteBound (n : ℕ) : f (x,[]) ≤ 973*c + K * weight x n := by
    have h := unroll f c K bounded source n (x,[])
    simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul,Finset.sum_apply,iterated_count] at h
    have H := (weight_summable x).sum_le_tsum (range n) (fun k _ => by unfold weight; positivity)
    have B := H.trans (row_sum_le x)
    change f (x,[]) ≤ c*(∑ j ∈ range n, weight x j)+K*weight x n at h
    have hh := mul_le_mul_of_nonneg_left B hc
    linarith
  have ht : Tendsto (fun n => 973*c+K*weight x n) atTop (𝓝 (973*c)) := by
    simpa using (tendsto_const_nhds (x := 973*c)).add ((weight_summable x).tendsto_atTop_zero.const_mul K)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht finiteBound

end
end AKLT.DiamondResponse
