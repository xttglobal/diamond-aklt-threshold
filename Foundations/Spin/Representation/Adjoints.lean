/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.Casimir
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Adjoint identities of physical spin operators

The positive ladder coefficients on opposite
adjacent steps give the adjoint relation in the Hilbert metric.
-/

noncomputable section
namespace Foundations.Spin

/-- The physical raising and lowering operators are mutual adjoints. -/
theorem Jplus_adjoint (n : ℕ) : (Jplus n).adjoint = Jminus n := by
  apply ContinuousLinearMap.coe_injective
  symm
  apply (LinearMap.eq_adjoint_iff_basis
    (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis _ _).mpr
  intro k l
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe]
  change inner ℂ (Jminus n (EuclideanSpace.single k 1)) (EuclideanSpace.single l 1) =
    inner ℂ (EuclideanSpace.single k 1) (Jplus n (EuclideanSpace.single l 1))
  rw [Jminus_single_sum, Jplus_single_sum]
  simp only [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left,
    map_one, one_mul, WithLp.ofLp_sum, Finset.sum_apply, map_sum]
  simp [apply_ite, ite_apply, Pi.smul_apply, Pi.single_apply]
  conv_lhs => arg 2; ext x; rw [ite_ite_distrib_right]
  conv_rhs => arg 2; ext x; rw [ite_ite_distrib_right]
  simp


/-- The physical magnetic operator is self-adjoint. -/
theorem Jz_adjoint (n : ℕ) : (Jz n).adjoint = Jz n := by
  apply ContinuousLinearMap.coe_injective
  symm
  apply (LinearMap.eq_adjoint_iff_basis
    (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis _ _).mpr
  intro k l
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe]
  change inner ℂ (Jz n (EuclideanSpace.single k 1)) (EuclideanSpace.single l 1) =
    inner ℂ (EuclideanSpace.single k 1) (Jz n (EuclideanSpace.single l 1))
  rw [Jz_single, Jz_single]
  simp only [inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left,
    map_one, one_mul, PiLp.single_apply]
  by_cases h : k = l
  · subst l; simp [map_ofNat]
  · simp [h]

end Foundations.Spin
