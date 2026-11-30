/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.InvariantSubspaces
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Spectral polynomial extraction of physical weights

Lagrange polynomials in the Jz operator
extract each physical coordinate from every state and preserve
SU(2) invariant subspaces.
-/

noncomputable section
namespace Foundations.Spin

/-- The physical magnetic weight. -/
def spinWeight (n : ℕ) (k : Fin (n + 1)) : ℂ := (n : ℂ) / 2 - k.val

theorem spinWeight_injective (n : ℕ) : Function.Injective (spinWeight n) := by
  intro k l h
  apply Fin.ext
  have hh : (k.val : ℂ) = (l.val : ℂ) := sub_right_injective h
  exact_mod_cast hh

/-- Spectral interpolation polynomial selecting one magnetic weight. -/
def spinWeightPolynomial (n : ℕ) (k : Fin (n + 1)) : Polynomial ℂ :=
  Lagrange.basis Finset.univ (spinWeight n) k

theorem spinWeightPolynomial_eval (n : ℕ) (k l : Fin (n + 1)) :
    (spinWeightPolynomial n k).eval (spinWeight n l) = if k = l then 1 else 0 := by
  by_cases h : k = l
  · subst l
    exact (Lagrange.eval_basis_self (spinWeight_injective n).injOn (Finset.mem_univ k)).trans (if_pos rfl).symm
  · rw [if_neg h]
    exact Lagrange.eval_basis_of_ne h (Finset.mem_univ l)

/-- The polynomial in Jz selecting one weight. -/
def spinWeightProjection (n : ℕ) (k : Fin (n + 1)) : SpinSpace n →ₗ[ℂ] SpinSpace n :=
  Polynomial.aeval (Jz n).toLinearMap (spinWeightPolynomial n k)

theorem spinWeightProjection_single (n : ℕ) (k l : Fin (n + 1)) :
    spinWeightProjection n k (EuclideanSpace.single l 1) =
      if k = l then EuclideanSpace.single l 1 else 0 := by
  rw [spinWeightProjection, Module.End.aeval_apply_of_mem_apply_eq_smul (Jz_single n l)]
  change (spinWeightPolynomial n k).eval (spinWeight n l) • _ = _
  rw [spinWeightPolynomial_eval]
  split <;> simp_all

/-- Spectral interpolation extracts the exact physical coordinate. -/
theorem spinWeightProjection_apply (n : ℕ) (k : Fin (n + 1)) (v : SpinSpace n) :
    spinWeightProjection n k v = v k • EuclideanSpace.single k 1 := by
  have hh := (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.sum_repr v
  conv_lhs => rw [← hh]
  simp only [map_sum, map_smul, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, spinWeightProjection_single]
  simp [EuclideanSpace.basisFun_repr]

/-- Every polynomial in Jz preserves an SU(2) invariant subspace. -/
theorem spinSubrepresentation_polynomial_mem {n : ℕ} (S : Subrepresentation (spinRep n))
    (p : Polynomial ℂ) {v : SpinSpace n} (hv : v ∈ S) :
    Polynomial.aeval (Jz n).toLinearMap p v ∈ S := by
  have hp : ∀ v ∈ S.toSubmodule, Polynomial.aeval (Jz n).toLinearMap p v ∈ S.toSubmodule := by
    refine p.induction_on ?_ ?_ ?_
    · intro a v hv
      simpa [Module.algebraMap_end_apply] using S.toSubmodule.smul_mem a hv
    · intro p q hp hq v hv
      simpa only [map_add, LinearMap.add_apply] using S.toSubmodule.add_mem (hp v hv) (hq v hv)
    · intro m a hm v hv
      rw [show Polynomial.C a * Polynomial.X ^ (m + 1) =
        Polynomial.X * (Polynomial.C a * Polynomial.X ^ m) by ring,
        map_mul, Module.End.mul_apply, Polynomial.aeval_X]
      exact spinSubrepresentation_Jz_mem S (hm v hv)
  exact hp v hv

/-- Every nonzero physical coordinate of an invariant vector supplies its basis vector. -/
theorem spinSubrepresentation_single_mem {n : ℕ} (S : Subrepresentation (spinRep n))
    {v : SpinSpace n} (hv : v ∈ S) (k : Fin (n + 1)) (hk : v k ≠ 0) :
    EuclideanSpace.single k 1 ∈ S := by
  have hh := spinSubrepresentation_polynomial_mem S (spinWeightPolynomial n k) hv
  change spinWeightProjection n k v ∈ S at hh
  rw [spinWeightProjection_apply] at hh
  exact (S.toSubmodule.smul_mem_iff hk).mp hh

end Foundations.Spin
