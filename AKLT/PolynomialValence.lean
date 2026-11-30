/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.ManyPolynomial
import AKLT.GraphPolynomial

/-! Exact site degrees and injective valence-bond multiplication. -/
noncomputable section
namespace AKLT
open MvPolynomial
open scoped Pointwise
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem manySpinDegrees_add_subset (d r : V → ℕ) :
    manySpinDegrees d + manySpinDegrees r ⊆ manySpinDegrees (d + r) := by
  rintro e ⟨a, ha, b, hb, rfl⟩ v
  have h₁ := ha v
  have h₂ := hb v
  simp only [Finsupp.add_apply, Pi.add_apply]
  omega

omit [Fintype V] [DecidableEq V] in
/-- Polynomial multiplication retains every separately prescribed site degree. -/
theorem manySpinPolynomial_mul_mem (d r : V → ℕ)
    (p q : MvPolynomial (V × Fin 2) ℂ)
    (hp : p ∈ ManySpinPolynomial d) (hq : q ∈ ManySpinPolynomial r) :
    p * q ∈ ManySpinPolynomial (d + r) := by
  apply MvPolynomial.restrictSupport_mono ℂ (manySpinDegrees_add_subset d r)
  rw [MvPolynomial.restrictSupport_add]
  exact Submodule.mul_mem_mul hp hq

omit [Fintype V] in
/-- A bracket contributes one degree at each endpoint. -/
def edgeSpinDegree (i j : V) : V → ℕ :=
  fun v => (if v = i then 1 else 0) + (if v = j then 1 else 0)

omit [Fintype V] in
theorem graphSpinBracket_degree (i j : V) :
    graphSpinBracket i j ∈ ManySpinPolynomial (edgeSpinDegree i j) := by
  have hm (a b : Fin 2) (hab : a ≠ b) :
      X (i, a) * X (j, b) ∈ ManySpinPolynomial (edgeSpinDegree i j) := by
    rw [X, X, monomial_mul]
    apply (monomial_mem_restrictSupport ℂ).mpr
    left
    intro v
    simp only [Finsupp.add_apply, Finsupp.single_apply, edgeSpinDegree]
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm, add_comm]
  exact (ManySpinPolynomial (edgeSpinDegree i j)).sub_mem
    (hm 0 1 (by decide)) (hm 1 0 (by decide))

/-- Degree used by the edge product, counting each listed edge once. -/
def graphSpinDegree (edges : Finset (V × V)) : V → ℕ :=
  ∑ e ∈ edges, edgeSpinDegree e.1 e.2

omit [Fintype V] in
theorem graphBracketProduct_degree (edges : Finset (V × V)) :
    graphBracketProduct edges ∈ ManySpinPolynomial (graphSpinDegree edges) := by
  induction edges using Finset.induction_on with
  | empty =>
    simp only [graphBracketProduct, Finset.prod_empty, graphSpinDegree, Finset.sum_empty]
    rw [one_def]
    apply (monomial_mem_restrictSupport ℂ).mpr
    left
    intro v
    simp
  | @insert e edges he ih =>
    simp only [graphBracketProduct, Finset.prod_insert he, graphSpinDegree,
      Finset.sum_insert he] at *
    exact manySpinPolynomial_mul_mem _ _ _ _ (graphSpinBracket_degree e.1 e.2) ih

/-- Multiplication into the full space with the exact residual site degrees. -/
def graphPolynomialMultiply (edges : Finset (V × V)) (r : V → ℕ) :
    ManySpinPolynomial r →ₗ[ℂ] ManySpinPolynomial (graphSpinDegree edges + r) where
  toFun p := ⟨graphBracketProduct edges * p.val,
    manySpinPolynomial_mul_mem _ _ _ _ (graphBracketProduct_degree edges) p.property⟩
  map_add' p q := by apply Subtype.ext; exact mul_add _ _ _
  map_smul' a p := by apply Subtype.ext; simp

/-- Every residual polynomial survives multiplication by a simple graph's
bracket product, so this entire algebraic image has its exact dimension. -/
theorem graphPolynomialMultiply_injective (edges : Finset (V × V))
    (simple : ∀ e ∈ edges, e.1 ≠ e.2) (r : V → ℕ) :
    Function.Injective (graphPolynomialMultiply edges r) := by
  intro p q h
  apply Subtype.ext
  exact mul_left_cancel₀ (graphBracketProduct_ne_zero edges simple) (congrArg Subtype.val h)

theorem graphPolynomialMultiply_finrank_range (edges : Finset (V × V))
    (simple : ∀ e ∈ edges, e.1 ≠ e.2) (r : V → ℕ) :
    Module.finrank ℂ (graphPolynomialMultiply edges r).range = ∏ v, (r v + 1) := by
  rw [LinearMap.finrank_range_of_inj (graphPolynomialMultiply_injective edges simple r),
    manySpinPolynomial_finrank]

end AKLT
