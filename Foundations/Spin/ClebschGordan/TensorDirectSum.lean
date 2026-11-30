/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.FiniteTensorAction
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Unitary distribution of physical tensor products over finite Hilbert sums

The algebraic tensor/product distributivity map
preserves the Hilbert metrics. This supplies the finite-sum step
for iterating the constructed unitary CG equivalence.
-/

noncomputable section
open scoped TensorProduct
namespace Foundations.Spin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Algebraic distribution over the finite sum of physical spin spaces. -/
def spinSumTensorLinearEquiv (n : ι → ℕ) (m : ℕ) :
    (PiLp 2 (fun i => SpinSpace (n i))) ⊗[ℂ] SpinSpace m ≃ₗ[ℂ]
      PiLp 2 (fun i => SpinPair (n i) m) :=
  ((WithLp.linearEquiv 2 ℂ (∀ i, SpinSpace (n i))).rTensor (SpinSpace m)).trans
    ((TensorProduct.piLeft ℂ (SpinSpace m) (fun i => SpinSpace (n i))).trans
      (WithLp.linearEquiv 2 ℂ (∀ i, SpinPair (n i) m)).symm)

/-- The distribution map is the coordinatewise pure-tensor map. -/
theorem spinSumTensorLinearEquiv_tmul (n : ι → ℕ) (m : ℕ)
    (v : PiLp 2 (fun i => SpinSpace (n i))) (w : SpinSpace m) (i : ι) :
    spinSumTensorLinearEquiv n m (v ⊗ₜ[ℂ] w) i = v i ⊗ₜ[ℂ] w := by
  simp [spinSumTensorLinearEquiv, TensorProduct.piLeft]

/-- The algebraic distribution preserves the physical inner product. -/
theorem spinSumTensorLinearEquiv_inner (n : ι → ℕ) (m : ℕ)
    (v w : (PiLp 2 (fun i => SpinSpace (n i))) ⊗[ℂ] SpinSpace m) :
    inner ℂ (spinSumTensorLinearEquiv n m v) (spinSumTensorLinearEquiv n m w) = inner ℂ v w := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul z u =>
      simp only [PiLp.inner_apply, spinSumTensorLinearEquiv_tmul, TensorProduct.inner_tmul,
        Finset.sum_mul]
    | add z u hz hu => simp only [map_add, inner_add_right, hz, hu]
  | add x y hx hy => simp only [map_add, inner_add_left, hx, hy]

/-- The constructed tensor/distribution equivalence is unitary. -/
def spinSumTensorIsometry (n : ι → ℕ) (m : ℕ) :
    (PiLp 2 (fun i => SpinSpace (n i))) ⊗[ℂ] SpinSpace m ≃ₗᵢ[ℂ]
      PiLp 2 (fun i => SpinPair (n i) m) :=
  (spinSumTensorLinearEquiv n m).isometryOfInner (spinSumTensorLinearEquiv_inner n m)

/-- One entire unitary CG iteration over any finite family of physical source spins. -/
def spinSumClebschGordan (n : ι → ℕ) (m : ℕ) :
    (PiLp 2 (fun i => SpinSpace (n i))) ⊗[ℂ] SpinSpace m ≃ₗᵢ[ℂ]
      PiLp 2 (fun i => CGSpace (n i) m) :=
  (spinSumTensorIsometry n m).trans
    (LinearIsometryEquiv.piLpCongrRight 2 (fun i => clebschGordan (n i) m))

/-- Exact coordinate formula for the finite-sum CG iteration on pure tensors. -/
theorem spinSumClebschGordan_tmul (n : ι → ℕ) (m : ℕ)
    (v : PiLp 2 (fun i => SpinSpace (n i))) (w : SpinSpace m) (i : ι) :
    spinSumClebschGordan n m (v ⊗ₜ[ℂ] w) i = clebschGordan (n i) m (v i ⊗ₜ[ℂ] w) := by
  change clebschGordan (n i) m (spinSumTensorLinearEquiv n m (v ⊗ₜ[ℂ] w) i) = _
  rw [spinSumTensorLinearEquiv_tmul]

end Foundations.Spin
