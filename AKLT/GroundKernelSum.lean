/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.PhysicalPolynomialCoordinates
import Mathlib.Analysis.Matrix.Order

/-! The full kernel of a finite positive Hamiltonian is the common kernel
of all its interactions, including an empty edge family. -/
noncomputable section
set_option maxRecDepth 4000
namespace AKLT
open Matrix Foundations.Spin
open scoped ComplexOrder
variable {I n : Type*} [Fintype n]

/-- No cancellation of positive local energies can create an extra ground direction. -/
theorem positive_sum_mulVec_zero_iff (s : Finset I) (A : I → Matrix n n ℂ)
    (positive : ∀ i ∈ s, (A i).PosSemidef) (v : n → ℂ) :
    (∑ i ∈ s, A i) *ᵥ v = 0 ↔ ∀ i ∈ s, A i *ᵥ v = 0 := by
  constructor
  · intro zero
    have total : (∑ i ∈ s, star v ⬝ᵥ (A i *ᵥ v)) = 0 := by
      rw [← dotProduct_sum, ← Matrix.sum_mulVec, zero, dotProduct_zero]
    have each := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i hi => (positive i hi).dotProduct_mulVec_nonneg v)).mp total
    intro i hi
    exact (positive i hi).dotProduct_mulVec_zero_iff v |>.mp (each i hi)
  · intro zero
    rw [Matrix.sum_mulVec]
    exact Finset.sum_eq_zero zero

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The full coefficient-one pure highest-spin graph matrix has
precisely the common kernel of its embedded physical edge projections. -/
theorem hamiltonianMatrix_zero_iff_edge_zero (d : ℕ) (edges : Finset (V × V))
    (simple : ∀ e ∈ edges, e.1 ≠ e.2) (v : (V → Fin (d + 1)) → ℂ) :
    hamiltonianMatrix d edges *ᵥ v = 0 ↔
      ∀ e ∈ edges, edgeMatrix d e.1 e.2 *ᵥ v = 0 :=
  positive_sum_mulVec_zero_iff edges _
    (fun e he => edgeMatrix_psd d e.1 e.2 (simple e he)) v

/-- The same equality on the full physical tensor Hamiltonian. -/
theorem hamiltonian_zero_iff_edge_zero (d : ℕ) (edges : Finset (V × V))
    (simple : ∀ e ∈ edges, e.1 ≠ e.2) (v : SpinMany (fun _ : V => d)) :
    hamiltonian d edges v = 0 ↔ ∀ e ∈ edges,
      spinManyLocalOperator (fun _ : V => d) e.1 e.2
        (highestSpinProjection d d).toLinearMap v = 0 := by
  have equality : hamiltonian d edges =
      spinManyMatrixOperator (fun _ : V => d) (hamiltonianMatrix d edges) := by
    apply (LinearMap.toMatrix (spinManyBasis (fun _ : V => d))
      (spinManyBasis (fun _ : V => d))).injective
    rw [hamiltonian_toMatrix, spinManyMatrixOperator_toMatrix]
  rw [equality, spinManyMatrixOperator_zero_iff,
    hamiltonianMatrix_zero_iff_edge_zero d edges simple]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro he
  exact (spinManyMatrixOperator_zero_iff _ _ v).symm

end AKLT
