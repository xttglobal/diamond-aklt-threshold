/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondNetwork
import Mathlib.Topology.Maps.Proper.Basic

/-! The symmetric spin tensor on individual binary slots and uniform stability
of all of its finite contractions under perturbations of the local entries. -/
namespace AKLT.DiamondSiteTensor
open DiamondNetwork DiamondPolarization
noncomputable section

def ones {n : ℕ} (b : Fin n → Bool) : ℕ := ∑ i, (b i).toNat

private theorem polar_eval (n : ℕ) (c : ℕ → ℂ) (z : Fin n → ℂ) :
    polar n c z = evalOn (fun b => c (ones b)) z := by
  induction n generalizing c with
  | zero => simp [polar,evalOn,ones]
  | succ n ih =>
    rw [polar, ih]
    unfold evalOn
    conv_rhs => rw [sum_bits]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    simp only [ones, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ↓reduceIte, zero_add, one_mul, Fin.tail]
    rw [Nat.add_comm 1]
    ring

abbrev Slots (n : ℕ) := Fin n ⊕ Fin n

def bare (n : ℕ) (b : Slots n → Bool) : ℂ :=
  symmetricEntry n (ones (b ∘ Sum.inl)) (ones (b ∘ Sum.inr))

theorem eval_bare (n : ℕ) (z : Slots n → ℂ) :
    evalOn (bare n) z = sitePoly n (z ∘ Sum.inl) (z ∘ Sum.inr) := by
  let e := Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) Bool
  unfold sitePoly
  simp_rw [polar_eval]
  unfold evalOn
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.prod_sum_type]
  change symmetricEntry n (ones a) (ones b) * (_ * _) = (_ * _) * _
  simp only [e, Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr,
    Function.comp_apply, mul_assoc]
  rfl

def tensor (n : ℕ) (δ : ℝ) (b : Slots n → Bool) : ℂ :=
  (Real.exp (n*δ) : ℂ) * bare n b * ∏ i, if b i then (Real.exp (-δ) : ℂ) else 1

theorem eval_tensor (n : ℕ) (δ : ℝ) (z : Slots n → ℂ) :
    evalOn (tensor n δ) z = boosted n δ (z ∘ Sum.inl) (z ∘ Sum.inr) := by
  unfold boosted
  let z' (i : Slots n) := (Real.exp (-δ) : ℂ) * z i
  change _ = _ * sitePoly n (z' ∘ Sum.inl) (z' ∘ Sum.inr)
  rw [← eval_bare]
  unfold evalOn tensor
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_assoc, mul_assoc, ← Finset.prod_mul_distrib]
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  cases b i <;> simp [z']

abbrev Disk (r : ℝ) := Metric.closedBall (0 : ℂ) r

theorem open_stable {J : Type*} [Fintype J] [DecidableEq J] (r : ℝ) :
    IsOpen {T : (J → Bool) → ℂ | ∀ z : J → Disk r, evalOn T (fun j => (z j).val) ≠ 0} := by
  letI : CompactSpace (Disk r) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) r)
  let f (p : ((J → Bool) → ℂ) × (J → Disk r)) := evalOn p.1 (fun j => (p.2 j).val)
  have hc : Continuous f := by
    unfold f evalOn
    apply continuous_finsetSum _; intro b _
    apply ((continuous_apply b).comp continuous_fst).mul
    apply continuous_finsetProd _; intro j _
    cases b j <;> simp <;> fun_prop
  have hz := isClosedMap_fst_of_compactSpace _ (isClosed_singleton.preimage hc :
    IsClosed (f ⁻¹' {0}))
  convert hz.isOpen_compl using 1
  ext T
  simp [Set.mem_image,f]

/-- A single tolerance in coefficient norm works for every vertex count
and wiring. The polynomial at the reference point is the boosted physical
spin tensor; the input tensor at each vertex may be different. -/
theorem uniform_network (n : ℕ) {δ r : ℝ} (hr : 1 < r) (hδ : r < Real.exp δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {V : Type} [Fintype V] {k : ℕ} (e : Fin (2*k) ≃ V × Slots n)
      (T : V → (Slots n → Bool) → ℂ), (∀ v, dist (T v) (tensor n δ) < ε) →
      (∑ b, ∏ v, T v (fun j => repeated k b (e.symm (v,j)))) ≠ 0 := by
  let G := {T : (Slots n → Bool) → ℂ | ∀ z : Slots n → Disk r, evalOn T (fun j => (z j).val) ≠ 0}
  have mem : tensor n δ ∈ G := by
    intro z
    rw [eval_tensor]
    have bound (j : Slots n) : ‖(z j).val‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using (z j).property
    exact boosted_ne_zero n hδ _ _ (fun i => bound (.inl i)) (fun i => bound (.inr i))
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (open_stable r) (tensor n δ) mem
  refine ⟨ε,hε,?_⟩
  intro V _ k e T hT
  apply network_ne_zero e hr T
  intro v z hz
  let w (j : Slots n) : Disk r := ⟨z j, by simpa using (hz j).le⟩
  exact hball (hT v) w

end
end AKLT.DiamondSiteTensor
