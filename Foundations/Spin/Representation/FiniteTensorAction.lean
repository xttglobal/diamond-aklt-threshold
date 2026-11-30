/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.SourceHighest

/-! # SU2 action on arbitrary finite physical spin tensors

The diagonal action is the finite
algebraic tensor product of the physical actions. The product Hilbert
metric makes this representation unitary, including the empty product.
-/

noncomputable section
open scoped TensorProduct
namespace Foundations.Spin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The diagonal representation on the finite physical tensor product. -/
def spinManyRep (n : ι → ℕ) : Representation ℂ SU2 (SpinMany n) where
  toFun g := PiTensorProduct.map fun i => spinRep (n i) g
  map_one' := by
    change PiTensorProduct.map (fun i => spinRep (n i) 1) = LinearMap.id
    simp only [map_one, Module.End.one_eq_id, PiTensorProduct.map_id]
  map_mul' g h := by
    change PiTensorProduct.map (fun i => spinRep (n i) (g * h)) =
      (PiTensorProduct.map fun i => spinRep (n i) g).comp (PiTensorProduct.map fun i => spinRep (n i) h)
    simp only [map_mul, Module.End.mul_eq_comp, PiTensorProduct.map_comp]

/-- The representation acts on each factor of every pure tensor. -/
theorem spinManyRep_tprod (n : ι → ℕ) (g : SU2) (v : ∀ i, SpinSpace (n i)) :
    spinManyRep n g (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun i => spinRep (n i) g (v i)) :=
  PiTensorProduct.map_tprod _ _

/-- The diagonal finite tensor representation preserves the physical inner product. -/
theorem spinManyRep_inner (n : ι → ℕ) (g : SU2) (v w : SpinMany n) :
    inner ℂ (spinManyRep n g v) (spinManyRep n g w) = inner ℂ v w := by
  rw [← (spinManyBasis n).sum_repr v, ← (spinManyBasis n).sum_repr w]
  simp only [map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun z : ℂ => ((spinManyBasis n).repr w i) * z)
  apply Finset.sum_congr rfl
  intro j _
  rw [spinManyBasis_tprod, spinManyBasis_tprod, spinManyRep_tprod, spinManyRep_tprod,
    spinMany_inner_tprod, spinMany_inner_tprod]
  simp only [spinRep_inner]

/-- The constructed finite tensor action is unitary. -/
def spinManyIsometry (n : ι → ℕ) (g : SU2) : SpinMany n →ₗᵢ[ℂ] SpinMany n :=
  (spinManyRep n g).isometryOfInner (spinManyRep_inner n g)

end Foundations.Spin
