/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.Irreducible
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-! # Finite Hilbert tensor products of arbitrary physical spins

Elementary physical tensors form an
orthonormal basis. The Hilbert metric is the product metric on every
pure tensor, including the empty tensor product.
-/

noncomputable section
open Module WithLp
open scoped TensorProduct InnerProductSpace
namespace Foundations.Spin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Physical product-basis configurations for arbitrary finite spin degrees. -/
abbrev SpinConfiguration (n : ι → ℕ) := ∀ i, Fin (n i + 1)

/-- The algebraic finite tensor product of the declared physical spin spaces. -/
def SpinMany (n : ι → ℕ) := ⨂[ℂ] i, SpinSpace (n i)

instance spinManyAddCommGroup (n : ι → ℕ) : AddCommGroup (SpinMany n) :=
  inferInstanceAs (AddCommGroup (⨂[ℂ] i, SpinSpace (n i)))
instance spinManyModule (n : ι → ℕ) : Module ℂ (SpinMany n) :=
  inferInstanceAs (Module ℂ (⨂[ℂ] i, SpinSpace (n i)))

/-- The elementary physical tensor basis. -/
def spinManyBasis (n : ι → ℕ) : Basis (SpinConfiguration n) ℂ (SpinMany n) :=
  Basis.piTensorProduct fun i => (EuclideanSpace.basisFun (Fin (n i + 1)) ℂ).toBasis

/-- Physical orthonormal coordinates of the finite tensor product. -/
def spinManyCoordinates (n : ι → ℕ) : SpinMany n ≃ₗ[ℂ] EuclideanSpace ℂ (SpinConfiguration n) :=
  (spinManyBasis n).equivFun.trans (WithLp.linearEquiv 2 ℂ (SpinConfiguration n → ℂ)).symm

instance spinManyNormed (n : ι → ℕ) : NormedAddCommGroup (SpinMany n) :=
  NormedAddCommGroup.induced _ _ (spinManyCoordinates n) (spinManyCoordinates n).injective
instance spinManyInner (n : ι → ℕ) : InnerProductSpace ℂ (SpinMany n) :=
  InnerProductSpace.induced (spinManyCoordinates n)
instance spinManyFinite (n : ι → ℕ) : FiniteDimensional ℂ (SpinMany n) :=
  Module.Finite.of_basis (spinManyBasis n)
instance spinManyComplete (n : ι → ℕ) : CompleteSpace (SpinMany n) := FiniteDimensional.complete ℂ _

/-- Agreement with the algebraic finite tensor-product API. -/
def spinManyTensorEquiv (n : ι → ℕ) : SpinMany n ≃ₗ[ℂ] (⨂[ℂ] i, SpinSpace (n i)) :=
  LinearEquiv.refl ℂ _

/-- Exact physical coordinates on every pure tensor. -/
theorem spinManyCoordinates_tprod (n : ι → ℕ) (v : ∀ i, SpinSpace (n i)) (s : SpinConfiguration n) :
    spinManyCoordinates n (PiTensorProduct.tprod ℂ v) s = ∏ i, v i (s i) := by
  change (Basis.piTensorProduct (fun i =>
    (EuclideanSpace.basisFun (Fin (n i + 1)) ℂ).toBasis)).repr (PiTensorProduct.tprod ℂ v) s = _
  rw [Basis.piTensorProduct_repr_tprod_apply]
  simp

/-- The constructed Hilbert metric is the product inner product on pure tensors. -/
theorem spinMany_inner_tprod (n : ι → ℕ) (v w : ∀ i, SpinSpace (n i)) :
    @inner ℂ (SpinMany n) _ (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
      ∏ i, inner ℂ (v i) (w i) := by
  change inner ℂ (spinManyCoordinates n (PiTensorProduct.tprod ℂ v))
    (spinManyCoordinates n (PiTensorProduct.tprod ℂ w)) = _
  simp only [PiLp.inner_apply, spinManyCoordinates_tprod, RCLike.inner_apply,
    map_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => w i j * star (v i j))).symm

/-- The physical coordinate equivalence is unitary for the product Hilbert metric. -/
def spinManyPhysicalCoordinates (n : ι → ℕ) : SpinMany n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (SpinConfiguration n) :=
  { spinManyCoordinates n with norm_map' := fun _ => rfl }

end Foundations.Spin
