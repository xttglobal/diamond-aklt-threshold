/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.PairKernelDimension
import AKLT.PolynomialValence

/-! Residual degrees for a single edge in the fixed-spin model. -/
noncomputable section
namespace AKLT
open Foundations.Spin
variable {V : Type*} [Fintype V] [DecidableEq V]

def edgeResidualDegree (d : ℕ) (i j : V) : V → ℕ :=
  fun k => d - edgeSpinDegree i j k

omit [Fintype V] in
/-- An edge between distinct sites uses at most one polynomial degree at each physical site. -/
theorem edgeSpinDegree_le_one (i j : V) (distinct : i ≠ j) (k : V) :
    edgeSpinDegree i j k ≤ 1 := by
  by_cases ki : k = i <;> by_cases kj : k = j <;> simp_all [edgeSpinDegree]

omit [Fintype V] in
theorem edgeResidualDegree_add (d : ℕ) (positive : 1 ≤ d) (i j : V)
    (distinct : i ≠ j) :
    edgeSpinDegree i j + edgeResidualDegree d i j = fun _ => d := by
  funext k
  change edgeSpinDegree i j k + (d - edgeSpinDegree i j k) = d
  exact Nat.add_sub_of_le ((edgeSpinDegree_le_one i j distinct k).trans positive)

omit [Fintype V] in
theorem edgeResidualDegree_endpoint (d : ℕ) (i j : V) (distinct : i ≠ j) :
    edgeResidualDegree d i j i = d - 1 ∧ edgeResidualDegree d i j j = d - 1 := by
  simp [edgeResidualDegree, edgeSpinDegree, distinct, distinct.symm]

omit [Fintype V] in
theorem edgeResidualDegree_spectator (d : ℕ) (i j k : V) (ki : k ≠ i) (kj : k ≠ j) :
    edgeResidualDegree d i j k = d := by
  simp [edgeResidualDegree, edgeSpinDegree, ki, kj]

/-- The full product dimension splits into both endpoints and every spectator. -/
theorem full_product_eq_pair_spectator (f : V → ℕ) (i j : V) (distinct : i ≠ j) :
    (∏ k, f k) = f i * f j * ∏ k : {k : V // k ≠ i ∧ k ≠ j}, f k.val := by
  have hi : i ∈ (Finset.univ : Finset V) := Finset.mem_univ i
  have hj : j ∈ (Finset.univ : Finset V).erase i :=
    Finset.mem_erase.mpr ⟨distinct.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hj, ← mul_assoc]
  congr 1
  apply Finset.prod_subtype
  intro k
  simp [and_comm]

/-- Exact residual polynomial dimension, equal to the edge-kernel dimension. -/
theorem edgeResidualPolynomial_finrank (d : ℕ) (positive : 1 ≤ d) (i j : V)
    (distinct : i ≠ j) :
    Module.finrank ℂ (ManySpinPolynomial (edgeResidualDegree d i j)) =
      Fintype.card (Spectators d i j) * (d * d) := by
  rw [manySpinPolynomial_finrank,
    full_product_eq_pair_spectator (fun k => edgeResidualDegree d i j k + 1) i j distinct]
  rw [(edgeResidualDegree_endpoint d i j distinct).1,
    (edgeResidualDegree_endpoint d i j distinct).2]
  have subtract : d - 1 + 1 = d := by omega
  rw [subtract]
  have spectators : (∏ k : {k : V // k ≠ i ∧ k ≠ j}, (edgeResidualDegree d i j k.val + 1)) =
      (d + 1) ^ Fintype.card {k : V // k ≠ i ∧ k ≠ j} := by
    calc
      _ = ∏ _ : {k : V // k ≠ i ∧ k ≠ j}, (d + 1) := by
        apply Finset.prod_congr rfl
        intro k hk
        rw [edgeResidualDegree_spectator d i j k.val k.property.1 k.property.2]
      _ = _ := by simp
  rw [spectators]
  simp only [Spectators, Fintype.card_fun, Fintype.card_fin]
  ring

end AKLT
