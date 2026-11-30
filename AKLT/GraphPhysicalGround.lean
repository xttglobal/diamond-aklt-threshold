/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.BracketMonomial

/-! Full valence-bond multiplication into physical graph ground spaces.
The range consists of ground vectors. -/
noncomputable section
namespace AKLT
open Matrix Foundations.Spin
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Remove a single listed edge, retaining the exact degrees of all other edges. -/
theorem graphSpinDegree_eq_edge_add_erase (edges : Finset (V × V))
    (e : V × V) (he : e ∈ edges) :
    graphSpinDegree edges = edgeSpinDegree e.1 e.2 + graphSpinDegree (edges.erase e) := by
  exact (Finset.add_sum_erase edges (fun e : V × V => edgeSpinDegree e.1 e.2) he).symm

/-- The listed edge is a factor of the full graph polynomial. -/
theorem graphBracketProduct_eq_edge_mul_erase (edges : Finset (V × V))
    (e : V × V) (he : e ∈ edges) :
    graphBracketProduct edges = graphSpinBracket e.1 e.2 * graphBracketProduct (edges.erase e) := by
  exact (Finset.mul_prod_erase edges (fun e : V × V => graphSpinBracket e.1 e.2) he).symm

/-- A separately homogeneous bracket factor is annihilated by the full
physical edge projector, without any omitted spectator coordinates. -/
theorem highestSpinLocal_kernel_of_bracket_factor (d m : V → ℕ) (i j : V)
    (distinct : i ≠ j) (degree : d = edgeSpinDegree i j + m)
    (p : ManySpinPolynomial d) (q : ManySpinPolynomial m)
    (factor : p.val = graphSpinBracket i j * q.val) :
    spinManyMatrixOperator d
      (spinPairLocalMatrix d i j (highestSpinProjectionMatrix (d i) (d j)))
      ((manyPolynomialModel d).symm p) = 0 := by
  subst d
  have equal : p = edgePolynomialMultiply m i j q := Subtype.ext factor
  rw [equal]
  exact edgePolynomialMultiply_physical_kernel m i j distinct q

/-- The coefficient-one highest-spin Hamiltonian for possibly differing
site spins. For constant degrees this is exactly `hamiltonian`. -/
def graphPhysicalHamiltonian (d : V → ℕ) (edges : Finset (V × V)) :
    SpinMany d →ₗ[ℂ] SpinMany d :=
  ∑ e ∈ edges, spinManyLocalOperator d e.1 e.2
    (highestSpinProjection (d e.1) (d e.2)).toLinearMap

theorem graphPhysicalHamiltonian_const (d : ℕ) (edges : Finset (V × V)) :
    graphPhysicalHamiltonian (fun _ : V => d) edges = hamiltonian d edges := rfl

/-- The physical valence-bond map, with every residual coordinate. -/
def graphPhysicalGroundMap (edges : Finset (V × V)) (r : V → ℕ) :
    ManySpinPolynomial r →ₗ[ℂ] SpinMany (graphSpinDegree edges + r) :=
  (manyPolynomialModel (graphSpinDegree edges + r)).symm.toLinearMap.comp
    (graphPolynomialMultiply edges r)

theorem graphPhysicalGroundMap_injective (edges : Finset (V × V))
    (simple : ∀ e ∈ edges, e.1 ≠ e.2) (r : V → ℕ) :
    Function.Injective (graphPhysicalGroundMap edges r) :=
  (manyPolynomialModel (graphSpinDegree edges + r)).symm.injective.comp
    (graphPolynomialMultiply_injective edges simple r)

/-- Every edge of the graph annihilates every valence-bond vector. -/
theorem graphPhysicalGroundMap_edge_kernel (edges : Finset (V × V)) (r : V → ℕ)
    (e : V × V) (he : e ∈ edges) (distinct : e.1 ≠ e.2) (p : ManySpinPolynomial r) :
    spinManyLocalOperator (graphSpinDegree edges + r) e.1 e.2
      (highestSpinProjection ((graphSpinDegree edges + r) e.1)
        ((graphSpinDegree edges + r) e.2)).toLinearMap
      (graphPhysicalGroundMap edges r p) = 0 := by
  apply highestSpinLocal_kernel_of_bracket_factor _
    (graphSpinDegree (edges.erase e) + r) e.1 e.2 distinct
    (by rw [graphSpinDegree_eq_edge_add_erase edges e he, add_assoc])
    (graphPolynomialMultiply edges r p) (graphPolynomialMultiply (edges.erase e) r p)
  change graphBracketProduct edges * p.val =
    graphSpinBracket e.1 e.2 * (graphBracketProduct (edges.erase e) * p.val)
  rw [graphBracketProduct_eq_edge_mul_erase edges e he, mul_assoc]

/-- The physical graph Hamiltonian annihilates the whole multiplication image. -/
theorem graphPhysicalGroundMap_ground (edges : Finset (V × V)) (r : V → ℕ)
    (simple : ∀ e ∈ edges, e.1 ≠ e.2) (p : ManySpinPolynomial r) :
    graphPhysicalHamiltonian (graphSpinDegree edges + r) edges
      (graphPhysicalGroundMap edges r p) = 0 := by
  simp only [graphPhysicalHamiltonian, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro e he
  exact graphPhysicalGroundMap_edge_kernel edges r e he (simple e he) p

theorem graphPhysicalGroundMap_range_le_kernel (edges : Finset (V × V)) (r : V → ℕ)
    (simple : ∀ e ∈ edges, e.1 ≠ e.2) :
    (graphPhysicalGroundMap edges r).range ≤
      LinearMap.ker (graphPhysicalHamiltonian (graphSpinDegree edges + r) edges) := by
  rintro v ⟨p, rfl⟩
  exact graphPhysicalGroundMap_ground edges r simple p

/-- Exact dimension of the physical valence-bond image. This does not assert
that the image exhausts the graph Hamiltonian's kernel. -/
theorem graphPhysicalGroundMap_finrank_range (edges : Finset (V × V)) (r : V → ℕ)
    (simple : ∀ e ∈ edges, e.1 ≠ e.2) :
    Module.finrank ℂ (graphPhysicalGroundMap edges r).range = ∏ v, (r v + 1) := by
  rw [LinearMap.finrank_range_of_inj (graphPhysicalGroundMap_injective edges simple r),
    manySpinPolynomial_finrank]

/-- The full graph has a nonzero ground vector at every nonnegative
residual site degree, including residual degree zero and empty graphs. -/
theorem graphPhysicalHamiltonian_has_nonzero_ground (edges : Finset (V × V))
    (r : V → ℕ) (simple : ∀ e ∈ edges, e.1 ≠ e.2) :
    ∃ v : SpinMany (graphSpinDegree edges + r), v ≠ 0 ∧
      graphPhysicalHamiltonian (graphSpinDegree edges + r) edges v = 0 := by
  let s : SpinConfiguration r := fun _ => 0
  let p := manySpinMonomialBasis r s
  refine ⟨graphPhysicalGroundMap edges r p, ?_, graphPhysicalGroundMap_ground edges r simple p⟩
  intro zero
  have equal : graphPhysicalGroundMap edges r p = graphPhysicalGroundMap edges r 0 := by
    simpa only [map_zero] using zero
  have hp := graphPhysicalGroundMap_injective edges simple r equal
  exact (manySpinMonomialBasis r).ne_zero s hp

/-- The residual coordinates give a lower bound for the full
kernel dimension. -/
theorem graphPhysicalHamiltonian_finrank_kernel_lower_bound (edges : Finset (V × V))
    (r : V → ℕ) (simple : ∀ e ∈ edges, e.1 ≠ e.2) :
    (∏ v, (r v + 1)) ≤
      Module.finrank ℂ (LinearMap.ker (graphPhysicalHamiltonian (graphSpinDegree edges + r) edges)) := by
  have h := Submodule.finrank_mono (graphPhysicalGroundMap_range_le_kernel edges r simple)
  rw [graphPhysicalGroundMap_finrank_range edges r simple] at h
  exact h

/-- For the specified constant-spin model, a degree decomposition
supplies a nonzero physical ground vector. -/
theorem hamiltonian_has_nonzero_ground_of_graph_degree (d : ℕ) (edges : Finset (V × V))
    (r : V → ℕ) (simple : ∀ e ∈ edges, e.1 ≠ e.2)
    (degree : graphSpinDegree edges + r = fun _ => d) :
    ∃ v : SpinMany (fun _ : V => d), v ≠ 0 ∧ hamiltonian d edges v = 0 := by
  have h := graphPhysicalHamiltonian_has_nonzero_ground edges r simple
  rw [degree, graphPhysicalHamiltonian_const] at h
  exact h

theorem hamiltonian_finrank_kernel_lower_bound_of_graph_degree (d : ℕ)
    (edges : Finset (V × V)) (r : V → ℕ) (simple : ∀ e ∈ edges, e.1 ≠ e.2)
    (degree : graphSpinDegree edges + r = fun _ => d) :
    (∏ v, (r v + 1)) ≤ Module.finrank ℂ (LinearMap.ker (hamiltonian d edges)) := by
  have h := graphPhysicalHamiltonian_finrank_kernel_lower_bound edges r simple
  rw [degree, graphPhysicalHamiltonian_const] at h
  exact h

end AKLT
