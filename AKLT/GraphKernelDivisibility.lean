/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.ConstantEdgeGround
import AKLT.GroundKernelSum
import AKLT.GraphCoprime

/-! Physical graph kernels imply exact graph-product divisibility. -/
noncomputable section
set_option maxRecDepth 4000
namespace AKLT
open Foundations.Spin
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edge kernel is exactly a separately homogeneous bracket factor. -/
theorem physicalEdge_kernel_iff_polynomial_factor (d : ℕ) (positive : 1 ≤ d)
    (i j : V) (distinct : i ≠ j) (v : SpinMany (fun _ : V => d)) :
    spinManyLocalOperator (fun _ : V => d) i j (highestSpinProjection d d).toLinearMap v = 0 ↔
      ∃ q : ManySpinPolynomial (edgeResidualDegree d i j),
        (manyPolynomialModel (fun _ : V => d) v).val = graphSpinBracket i j * q.val := by
  constructor
  · intro zero
    have member : v ∈ (constantEdgeGroundMap d positive i j distinct).range := by
      rw [constantEdgeGroundMap_range_eq_kernel d positive i j distinct]
      exact zero
    obtain ⟨q, equal⟩ := member
    refine ⟨q, ?_⟩
    have polynomials : constantEdgePolynomialMultiply d positive i j distinct q =
        manyPolynomialModel (fun _ : V => d) v := by
      apply (manyPolynomialModel (fun _ : V => d)).symm.injective
      rw [LinearEquiv.symm_apply_apply]
      exact equal
    exact (congrArg Subtype.val polynomials).symm
  · rintro ⟨q, factor⟩
    have polynomials : manyPolynomialModel (fun _ : V => d) v =
        constantEdgePolynomialMultiply d positive i j distinct q := Subtype.ext factor
    have vector : v = constantEdgeGroundMap d positive i j distinct q := by
      apply (manyPolynomialModel (fun _ : V => d)).injective
      change _ = manyPolynomialModel (fun _ : V => d)
        ((manyPolynomialModel (fun _ : V => d)).symm _)
      rw [LinearEquiv.apply_symm_apply]
      exact polynomials
    rw [vector]
    exact constantEdgeGroundMap_physical_kernel d positive i j distinct q

/-- Edge annihilation forces bracket divisibility in the full polynomial ring. -/
theorem physicalEdge_kernel_polynomial_dvd (d : ℕ) (positive : 1 ≤ d)
    (i j : V) (distinct : i ≠ j) (v : SpinMany (fun _ : V => d))
    (zero : spinManyLocalOperator (fun _ : V => d) i j
      (highestSpinProjection d d).toLinearMap v = 0) :
    graphSpinBracket i j ∣ (manyPolynomialModel (fun _ : V => d) v).val := by
  obtain ⟨q, factor⟩ := (physicalEdge_kernel_iff_polynomial_factor d positive i j distinct v).mp zero
  exact ⟨q.val, factor⟩

/-- The graph kernel is exactly the simultaneous system of separately
homogeneous edge factorizations. -/
theorem hamiltonian_kernel_iff_edge_polynomial_factors (d : ℕ) (positive : 1 ≤ d)
    (edges : Finset (V × V)) (simple : ∀ e ∈ edges, e.1 ≠ e.2)
    (v : SpinMany (fun _ : V => d)) :
    hamiltonian d edges v = 0 ↔ ∀ e ∈ edges,
      ∃ q : ManySpinPolynomial (edgeResidualDegree d e.1 e.2),
        (manyPolynomialModel (fun _ : V => d) v).val = graphSpinBracket e.1 e.2 * q.val := by
  rw [hamiltonian_zero_iff_edge_zero d edges simple]
  constructor
  · intro ground e he
    exact (physicalEdge_kernel_iff_polynomial_factor d positive e.1 e.2 (simple e he) v).mp
      (ground e he)
  · intro factors e he
    exact (physicalEdge_kernel_iff_polynomial_factor d positive e.1 e.2 (simple e he) v).mpr
      (factors e he)

/-- Every physical graph ground vector has the full graph-bracket product
as a factor when each undirected edge is listed exactly once. -/
theorem hamiltonian_kernel_graph_product_dvd (d : ℕ) (positive : 1 ≤ d)
    (edges : Finset (V × V)) (simple : ∀ e ∈ edges, e.1 ≠ e.2)
    (noReverse : ∀ e ∈ edges, (e.2,e.1) ∉ edges)
    (v : SpinMany (fun _ : V => d)) (ground : hamiltonian d edges v = 0) :
    graphBracketProduct edges ∣ (manyPolynomialModel (fun _ : V => d) v).val := by
  apply (graphBracketProduct_dvd_iff edges simple noReverse _).mpr
  intro e he
  exact physicalEdge_kernel_polynomial_dvd d positive e.1 e.2 (simple e he) v
    ((hamiltonian_zero_iff_edge_zero d edges simple v).mp ground e he)

end AKLT
