/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.Continuity
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! # Polynomial differential operators for spin

The polynomial raising and lowering operators are
x∂y and y∂x; the physical magnetic operator is (x∂x−y∂y)/2. These
operators preserve the homogeneous submodule, including degree
zero. Their SU(2) differentiation interpretation is proved separately.
-/

noncomputable section
open Module
namespace Foundations.Spin

theorem homogeneous_X_mul_pderiv {n : ℕ} {p : MvPolynomial (Fin 2) ℂ}
    (hp : p.IsHomogeneous n) (i j : Fin 2) :
    (MvPolynomial.X i * MvPolynomial.pderiv j p).IsHomogeneous n := by
  cases n with
  | zero =>
    rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
      MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp
    rw [hp, MvPolynomial.pderiv_C, mul_zero]
    exact MvPolynomial.isHomogeneous_zero (Fin 2) ℂ 0
  | succ n =>
    have hh := (MvPolynomial.isHomogeneous_X ℂ i).mul (hp.pderiv (i := j))
    simpa only [Nat.add_sub_cancel, Nat.add_comm] using hh

/-- The differential operator X_i ∂_j on homogeneous spin polynomials. -/
def polySpinDifferential (n : ℕ) (i j : Fin 2) : PolySpin n →ₗ[ℂ] PolySpin n where
  toFun p := ⟨MvPolynomial.X i * MvPolynomial.pderiv j p.val,
    homogeneous_X_mul_pderiv p.property i j⟩
  map_add' p q := by apply Subtype.ext; simp [map_add, mul_add]
  map_smul' c p := by apply Subtype.ext; simp

theorem polySpinDifferential_coe (n : ℕ) (i j : Fin 2) (p : PolySpin n) :
    (polySpinDifferential n i j p : MvPolynomial (Fin 2) ℂ) =
      MvPolynomial.X i * MvPolynomial.pderiv j p.val := rfl

/-- The polynomial raising operator. -/
def polyJplus (n : ℕ) : PolySpin n →ₗ[ℂ] PolySpin n := polySpinDifferential n 0 1
/-- The polynomial lowering operator. -/
def polyJminus (n : ℕ) : PolySpin n →ₗ[ℂ] PolySpin n := polySpinDifferential n 1 0
/-- The polynomial magnetic-weight operator. -/
def polyJz (n : ℕ) : PolySpin n →ₗ[ℂ] PolySpin n :=
  (1 / 2 : ℂ) • (polySpinDifferential n 0 0 - polySpinDifferential n 1 1)

theorem polySpinDifferential_diagonal_basis (n : ℕ) (i : Fin 2) (k : Fin (n + 1)) :
    polySpinDifferential n i i (polySpinMonomialBasis n k) =
      (spinExponent n k i : ℂ) • polySpinMonomialBasis n k := by
  apply Subtype.ext
  rw [polySpinDifferential_coe, polySpinMonomialBasis_coe, MvPolynomial.X_mul_pderiv_monomial]
  change _ = (spinExponent n k i : ℂ) • (polySpinMonomialBasis n k : MvPolynomial (Fin 2) ℂ)
  rw [polySpinMonomialBasis_coe, Nat.cast_smul_eq_nsmul]

/-- Magnetic weights of the ordinary polynomial monomials. -/
theorem polyJz_monomial (n : ℕ) (k : Fin (n + 1)) :
    polyJz n (polySpinMonomialBasis n k) = ((n : ℂ) / 2 - k.val) • polySpinMonomialBasis n k := by
  simp only [polyJz, LinearMap.smul_apply, LinearMap.sub_apply,
    polySpinDifferential_diagonal_basis, spinExponent_zero, spinExponent_one]
  rw [Nat.cast_sub (Nat.le_of_lt_succ k.isLt)]
  module

/-- The homogeneous Euler identity on every polynomial in the spin space. -/
theorem polySpinDifferential_euler (n : ℕ) (p : PolySpin n) :
    polySpinDifferential n 0 0 p + polySpinDifferential n 1 1 p = (n : ℂ) • p := by
  apply Subtype.ext
  have hh := p.property.sum_X_mul_pderiv
  change MvPolynomial.X 0 * MvPolynomial.pderiv 0 p.val +
    MvPolynomial.X 1 * MvPolynomial.pderiv 1 p.val = (n : ℂ) • p.val
  simpa only [Fin.sum_univ_two, Nat.cast_smul_eq_nsmul] using hh

end Foundations.Spin
