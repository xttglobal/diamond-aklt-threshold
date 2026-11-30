/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.GradedAlgebra.Basic

/-! Exact homogeneity of a quotient by a nonzero homogeneous polynomial. -/
noncomputable section
namespace AKLT
open MvPolynomial
variable {σ G : Type*} [AddCancelCommMonoid G] [DecidableEq G]

/-- A nonzero homogeneous factor cannot hide quotient components of other degrees. -/
theorem weightedHomogeneous_factor_of_mul (w : σ → G)
    (p q : MvPolynomial σ ℂ) (g r : G) (nonzero : p ≠ 0)
    (hp : IsWeightedHomogeneous w p g)
    (hproduct : IsWeightedHomogeneous w (p * q) (g + r)) :
    IsWeightedHomogeneous w q r := by
  let Γ := weightedHomogeneousSubmodule ℂ w
  letI : GradedAlgebra Γ := weightedGradedAlgebra ℂ w
  have first : p ∈ Γ g := hp
  have product : p * q ∈ Γ (g + r) := hproduct
  have other (k : G) (different : k ≠ r) : (DirectSum.decompose Γ q k : MvPolynomial σ ℂ) = 0 := by
    have degree : g + r ≠ g + k := by
      intro equal
      exact different (add_left_cancel equal).symm
    have zero := DirectSum.decompose_of_mem_ne Γ product degree
    rw [DirectSum.coe_decompose_mul_add_of_left_mem Γ first] at zero
    exact (mul_eq_zero.mp zero).resolve_left nonzero
  have reconstruct : q = (DirectSum.decompose Γ q r : MvPolynomial σ ℂ) := by
    apply (DirectSum.decompose Γ).injective
    apply DFinsupp.ext
    intro k
    apply Subtype.ext
    by_cases equal : k = r
    · subst k
      exact (DirectSum.decompose_of_mem_same Γ (DirectSum.decompose Γ q r).property).symm
    · rw [other k equal,
        DirectSum.decompose_of_mem_ne Γ (DirectSum.decompose Γ q r).property (Ne.symm equal)]
  rw [reconstruct]
  exact (DirectSum.decompose Γ q r).property

end AKLT
