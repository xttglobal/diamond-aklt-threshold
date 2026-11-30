/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.KernelCoordinates

/-! Exact full physical edge-kernel dimensions with every spectator retained. -/
noncomputable section
set_option maxRecDepth 4000
namespace AKLT
open Matrix Foundations.Spin
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The full edge matrix kernel consists of pair-kernel fibers. -/
theorem edgeMatrix_finrank_kernel (d : ℕ) (i j : V) (distinct : i ≠ j) :
    Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (edgeMatrix d i j))) =
      Fintype.card (Spectators d i j) * (d * d) := by
  rw [edgeMatrix_eq_kronecker d i j distinct,
    submatrix_equiv_finrank_kernel, kronecker_identity_finrank_kernel,
    highestSpinProjectionMatrix_finrank_kernel]

/-- The same full edge-kernel dimension for the physical tensor operator. -/
theorem physicalEdge_finrank_kernel (d : ℕ) (i j : V) (distinct : i ≠ j) :
    Module.finrank ℂ (LinearMap.ker
      (spinManyLocalOperator (fun _ : V => d) i j (highestSpinProjection d d).toLinearMap)) =
      Fintype.card (Spectators d i j) * (d * d) := by
  change Module.finrank ℂ (LinearMap.ker
    (spinManyMatrixOperator (fun _ : V => d) (edgeMatrix d i j))) = _
  have h := (basisKernelEquiv (spinManyBasis (fun _ : V => d))
    (spinManyMatrixOperator (fun _ : V => d) (edgeMatrix d i j))).finrank_eq
  rw [spinManyMatrixOperator_toMatrix] at h
  exact h.trans (edgeMatrix_finrank_kernel d i j distinct)

end AKLT
