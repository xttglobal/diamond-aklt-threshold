/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.PolynomialHilbert
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Finite Hilbert tensor powers of the defining SU(2) space

The algebraic tensor power carries the Hilbert
metric for which elementary coordinate tensors form an orthonormal basis.
The empty tensor power is included by the finite dependent tensor API.
-/

noncomputable section
open Module WithLp
open scoped TensorProduct InnerProductSpace
namespace Foundations.Spin

/-- The algebraic n-fold tensor power of the defining complex two-space. -/
abbrev SpinTensor (n : ℕ) := ⨂[ℂ] (_ : Fin n), EuclideanSpace ℂ (Fin 2)

/-- The elementary tensor basis, indexed by words in two letters. -/
def spinTensorBasis (n : ℕ) : Basis (Fin n → Fin 2) ℂ (SpinTensor n) :=
  Basis.piTensorProduct fun _ => (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis

/-- Elementary tensor coefficient coordinates. -/
def spinTensorCoordinates (n : ℕ) : SpinTensor n ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) :=
  (spinTensorBasis n).equivFun.trans (WithLp.linearEquiv 2 ℂ ((Fin n → Fin 2) → ℂ)).symm

instance spinTensorNormed (n : ℕ) : NormedAddCommGroup (SpinTensor n) :=
  NormedAddCommGroup.induced _ _ (spinTensorCoordinates n) (spinTensorCoordinates n).injective

instance spinTensorInner (n : ℕ) : InnerProductSpace ℂ (SpinTensor n) :=
  InnerProductSpace.induced (spinTensorCoordinates n)

instance spinTensorFinite (n : ℕ) : FiniteDimensional ℂ (SpinTensor n) :=
  Module.Finite.of_basis (spinTensorBasis n)

instance spinTensorComplete (n : ℕ) : CompleteSpace (SpinTensor n) := FiniteDimensional.complete ℂ _

theorem spinTensorCoordinates_tprod (n : ℕ) (v : Fin n → EuclideanSpace ℂ (Fin 2))
    (s : Fin n → Fin 2) :
    spinTensorCoordinates n (PiTensorProduct.tprod ℂ v) s = ∏ i, v i (s i) := by
  change (spinTensorBasis n).repr (PiTensorProduct.tprod ℂ v) s = _
  simp [spinTensorBasis, Basis.piTensorProduct_repr_tprod_apply]

/-- The transported metric is the Hilbert tensor metric on every pure tensor. -/
theorem spinTensor_inner_tprod (n : ℕ) (v w : Fin n → EuclideanSpace ℂ (Fin 2)) :
    inner ℂ (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
      ∏ i, inner ℂ (v i) (w i) := by
  change inner ℂ (spinTensorCoordinates n (PiTensorProduct.tprod ℂ v))
    (spinTensorCoordinates n (PiTensorProduct.tprod ℂ w)) = _
  simp only [PiLp.inner_apply, spinTensorCoordinates_tprod, RCLike.inner_apply,
    map_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => w i j * star (v i j))).symm

/-- The tensor-power action induced by a two by two matrix. -/
def spinTensorAction (n : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) : SpinTensor n →ₗ[ℂ] SpinTensor n :=
  PiTensorProduct.map fun _ => Matrix.toEuclideanLin g

theorem spinTensorAction_tprod (n : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin n → EuclideanSpace ℂ (Fin 2)) :
    spinTensorAction n g (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun i => Matrix.toEuclideanLin g (v i)) :=
  PiTensorProduct.map_tprod _ _

theorem su2_defining_inner (g : SU2) (v w : EuclideanSpace ℂ (Fin 2)) :
    inner ℂ (Matrix.toEuclideanLin g.val v) (Matrix.toEuclideanLin g.val w) = inner ℂ v w := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  have hg : g.val.conjTranspose * g.val = 1 := g.property.1.1
  rw [hg, Matrix.toLpLin_one, LinearMap.id_apply]

/-- The tensor-power SU(2) action preserves the Hilbert inner product. -/
theorem spinTensorAction_inner (n : ℕ) (g : SU2) (v w : SpinTensor n) :
    inner ℂ (spinTensorAction n g.val v) (spinTensorAction n g.val w) = inner ℂ v w := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    induction w using PiTensorProduct.induction_on with
    | smul_tprod d w =>
      simp only [map_smul, inner_smul_left, inner_smul_right, spinTensorAction_tprod,
        spinTensor_inner_tprod, su2_defining_inner]
    | add x y hx hy => simp only [map_add, inner_add_right, hx, hy]
  | add x y hx hy => simp only [map_add, inner_add_left, hx, hy]

/-- The tensor-power action as a linear isometry. -/
def spinTensorIsometry (n : ℕ) (g : SU2) : SpinTensor n →ₗᵢ[ℂ] SpinTensor n :=
  (spinTensorAction n g.val).isometryOfInner (spinTensorAction_inner n g)

end Foundations.Spin
