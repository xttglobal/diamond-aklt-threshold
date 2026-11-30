/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondSlabTransfer

/-! Identification of each disseminated transfer integral with the physical
partition function of its reflected width-one label array. The two
longitudinal bonds at an A site acquire the same label. -/
namespace AKLT.DiamondRepeatedSlab
open MeasureTheory DiamondStars DiamondSlabTransfer DiamondCycleCut DiamondCycleIntegral
noncomputable section
variable {J : Type*} {n : ℕ}

def folded (c : DiamondSlabTransfer.Array n J) (k : Vertex n) : DiamondSlabTransfer.Array n J :=
  fun t p i => if t.val%2=k.val%2 then c k p (if i.val<2 then 0 else i)
    else c (successor k) p (if i.val<2 then 1 else i)

theorem coalesced (c : DiamondSlabTransfer.Array n J) (k t : Vertex n) (p : Cross n) :
    folded c k t p 0=folded c k t p 1 := by simp [folded]

private theorem successor_parity (t : Vertex n) : (successor t).val%2=1-t.val%2 := by
  have := t.isLt
  simp only [successor]
  split <;> omega

private def factor (M : ℕ) (H : J → C(Spin × Spin,ℝ)) (c : DiamondSlabTransfer.Array n J)
    (t : Vertex n) (s u : Level n) := between M H c t s u *
      (Real.sqrt (wall M H c t s)*Real.sqrt (wall M H c (successor t) u))

private theorem transfer_apply (M : ℕ) (H : J → C(Spin × Spin,ℝ)) (c : DiamondSlabTransfer.Array n J)
    (t : Vertex n) (q : Level n × Level n) : transfer M H c t q =
      if t.val%2=0 then factor M H c t q.1 q.2 else factor M H c t q.2 q.1 := rfl

set_option maxHeartbeats 1600000 in
theorem folded_transfer (M : ℕ) (H : J → C(Spin × Spin,ℝ)) (c : DiamondSlabTransfer.Array n J)
    (k t : Vertex n) : transfer M H (folded c k) t = transfer M H c k := by
  ext q
  rcases Nat.mod_two_eq_zero_or_one t.val with ht|ht <;>
    rcases Nat.mod_two_eq_zero_or_one k.val with hk|hk <;>
    simp [transfer_apply,ht,hk,factor,wall,between,folded,destR,successor_parity] <;>
    congr 1
  all_goals first | exact mul_comm .. | (apply Finset.prod_congr rfl; intro x _; exact mul_comm ..)

theorem partition_folded (M : ℕ) (H : J → C(Spin × Spin,ℝ)) (hn : ∀ j q, 0≤H j q)
    (c : DiamondSlabTransfer.Array n J) (k : Vertex n) :
    Z (levelLaw n) (transfer M H c) (fun _ : Vertex n => k)=partition M H (folded c k) := by
  have he (s : Vertex n → Level n) : integrand (transfer M H c) (fun _ : Vertex n => k) s =
      integrand (transfer M H (folded c k)) id s := by simp [integrand,readEdge,folded_transfer]
  simp only [Z,he,physical_integrand M H hn,partition]

theorem physical_dissemination (M : ℕ) (H : J → C(Spin × Spin,ℝ)) (hp : ∀ j q, 0<H j q)
    (c : DiamondSlabTransfer.Array n J) :
    partition M H c ^ (2*(n+1)) ≤ ∏ t : Vertex n, partition M H (folded c t) := by
  simpa only [partition_folded M H (fun j q => (hp j q).le)] using dissemination M H hp c

end
end AKLT.DiamondRepeatedSlab
