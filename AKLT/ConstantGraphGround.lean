/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.GraphKernelDivisibility
import AKLT.PolynomialSiteHomogeneity

/-! Identification of the physical graph ground space in the coefficient-one
pure highest-spin fixed-spin model. -/
noncomputable section
set_option maxRecDepth 4000
namespace AKLT
open Foundations.Spin
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Full-degree graph multiplication with all residual coordinates. -/
def constantGraphPolynomialMultiply (d : ℕ) (edges : Finset (V × V)) (r : V → ℕ)
    (degree : graphSpinDegree edges + r = fun _ => d) :
    ManySpinPolynomial r →ₗ[ℂ] ManySpinPolynomial (fun _ : V => d) where
  toFun p := ⟨graphBracketProduct edges * p.val, by
    rw [← degree]
    exact manySpinPolynomial_mul_mem _ _ _ _ (graphBracketProduct_degree edges) p.property⟩
  map_add' p q := by apply Subtype.ext; exact mul_add _ _ _
  map_smul' c p := by apply Subtype.ext; simp

def constantGraphGroundMap (d : ℕ) (edges : Finset (V × V)) (r : V → ℕ)
    (degree : graphSpinDegree edges + r = fun _ => d) :
    ManySpinPolynomial r →ₗ[ℂ] SpinMany (fun _ : V => d) :=
  (manyPolynomialModel (fun _ : V => d)).symm.toLinearMap.comp
    (constantGraphPolynomialMultiply d edges r degree)

theorem constantGraphPolynomialMultiply_injective (d : ℕ) (edges : Finset (V × V))
    (r : V → ℕ) (degree : graphSpinDegree edges + r = fun _ => d)
    (simple : ∀ e ∈ edges, e.1 ≠ e.2) :
    Function.Injective (constantGraphPolynomialMultiply d edges r degree) := by
  intro p q equal
  apply Subtype.ext
  exact mul_left_cancel₀ (graphBracketProduct_ne_zero edges simple) (congrArg Subtype.val equal)

theorem constantGraphGroundMap_injective (d : ℕ) (edges : Finset (V × V)) (r : V → ℕ)
    (degree : graphSpinDegree edges + r = fun _ => d)
    (simple : ∀ e ∈ edges, e.1 ≠ e.2) :
    Function.Injective (constantGraphGroundMap d edges r degree) :=
  (manyPolynomialModel (fun _ : V => d)).symm.injective.comp
    (constantGraphPolynomialMultiply_injective d edges r degree simple)

/-- Every graph ground vector has exactly the residual-degree quotient. -/
theorem hamiltonian_ground_has_full_graph_factor (d : ℕ) (positive : 1 ≤ d)
    (edges : Finset (V × V)) (r : V → ℕ)
    (degree : graphSpinDegree edges + r = fun _ => d)
    (simple : ∀ e ∈ edges, e.1 ≠ e.2)
    (noReverse : ∀ e ∈ edges, (e.2,e.1) ∉ edges)
    (v : SpinMany (fun _ : V => d)) (ground : hamiltonian d edges v = 0) :
    ∃ q : ManySpinPolynomial r,
      (manyPolynomialModel (fun _ : V => d) v).val = graphBracketProduct edges * q.val := by
  obtain ⟨q, factor⟩ := hamiltonian_kernel_graph_product_dvd d positive edges simple noReverse v ground
  have homogeneous : q ∈ ManySpinPolynomial r := by
    apply manySpinPolynomial_factor_of_mul (graphSpinDegree edges) r
      (graphBracketProduct edges) q (graphBracketProduct_ne_zero edges simple)
      (graphBracketProduct_degree edges)
    rw [← factor, degree]
    exact (manyPolynomialModel (fun _ : V => d) v).property
  exact ⟨⟨q, homogeneous⟩, factor⟩

/-- The multiplication image lies in the physical graph kernel. -/
theorem constantGraphGroundMap_ground (d : ℕ) (edges : Finset (V × V)) (r : V → ℕ)
    (degree : graphSpinDegree edges + r = fun _ => d)
    (simple : ∀ e ∈ edges, e.1 ≠ e.2) (p : ManySpinPolynomial r) :
    hamiltonian d edges (constantGraphGroundMap d edges r degree p) = 0 := by
  apply (hamiltonian_zero_iff_edge_zero d edges simple _).mpr
  intro e he
  apply highestSpinLocal_kernel_of_bracket_factor (fun _ : V => d)
    (graphSpinDegree (edges.erase e) + r) e.1 e.2 (simple e he)
    (by rw [← degree, graphSpinDegree_eq_edge_add_erase edges e he, add_assoc])
    (constantGraphPolynomialMultiply d edges r degree p)
    (graphPolynomialMultiply (edges.erase e) r p)
  change graphBracketProduct edges * p.val =
    graphSpinBracket e.1 e.2 * (graphBracketProduct (edges.erase e) * p.val)
  rw [graphBracketProduct_eq_edge_mul_erase edges e he, mul_assoc]

/-- The multiplication image is the whole physical graph kernel. -/
theorem constantGraphGroundMap_range_eq_kernel (d : ℕ) (positive : 1 ≤ d)
    (edges : Finset (V × V)) (r : V → ℕ)
    (degree : graphSpinDegree edges + r = fun _ => d)
    (simple : ∀ e ∈ edges, e.1 ≠ e.2)
    (noReverse : ∀ e ∈ edges, (e.2,e.1) ∉ edges) :
    (constantGraphGroundMap d edges r degree).range = LinearMap.ker (hamiltonian d edges) := by
  apply le_antisymm
  · rintro v ⟨p, rfl⟩
    exact constantGraphGroundMap_ground d edges r degree simple p
  · intro v ground
    obtain ⟨q, factor⟩ := hamiltonian_ground_has_full_graph_factor d positive edges r degree simple
      noReverse v ground
    refine ⟨q, ?_⟩
    apply (manyPolynomialModel (fun _ : V => d)).injective
    change manyPolynomialModel (fun _ : V => d)
      ((manyPolynomialModel (fun _ : V => d)).symm _) = _
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    exact factor.symm

/-- Exact full ground-space dimension, including all residual spin coordinates. -/
theorem hamiltonian_finrank_kernel_of_graph_degree (d : ℕ) (positive : 1 ≤ d)
    (edges : Finset (V × V)) (r : V → ℕ)
    (degree : graphSpinDegree edges + r = fun _ => d)
    (simple : ∀ e ∈ edges, e.1 ≠ e.2)
    (noReverse : ∀ e ∈ edges, (e.2,e.1) ∉ edges) :
    Module.finrank ℂ (LinearMap.ker (hamiltonian d edges)) = ∏ v, (r v + 1) := by
  rw [← constantGraphGroundMap_range_eq_kernel d positive edges r degree simple noReverse,
    LinearMap.finrank_range_of_inj (constantGraphGroundMap_injective d edges r degree simple),
    manySpinPolynomial_finrank]

end AKLT
