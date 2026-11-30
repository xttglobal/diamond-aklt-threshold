/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.Differentials

/-! # Exact polynomial ladder actions with guarded indices

The raising and lowering actions below are derived
from the polynomial derivations, with valid adjacent Fin indices.
Endpoint vectors are annihilated, including the degree-zero space.
-/

noncomputable section
open Module
namespace Foundations.Spin

theorem spinExponent_raise {n : ℕ} (k l : Fin (n + 1)) (h : l.val + 1 = k.val) :
    Finsupp.single 0 1 + (spinExponent n k - Finsupp.single 1 1) = spinExponent n l := by
  ext i
  fin_cases i <;> simp [spinExponent]
  · have hk := k.isLt
    omega
  · omega

theorem spinExponent_lower {n : ℕ} (k l : Fin (n + 1)) (h : k.val + 1 = l.val) :
    Finsupp.single 1 1 + (spinExponent n k - Finsupp.single 0 1) = spinExponent n l := by
  ext i
  fin_cases i <;> simp [spinExponent]
  · omega
  · omega

/-- Raising an ordinary homogeneous monomial has coefficient k. -/
theorem polyJplus_monomial {n : ℕ} (k l : Fin (n + 1)) (h : l.val + 1 = k.val) :
    polyJplus n (polySpinMonomialBasis n k) = (k.val : ℂ) • polySpinMonomialBasis n l := by
  apply Subtype.ext
  change MvPolynomial.X 0 * MvPolynomial.pderiv 1 (polySpinMonomialBasis n k : MvPolynomial (Fin 2) ℂ) = _
  rw [polySpinMonomialBasis_coe, MvPolynomial.pderiv_monomial, MvPolynomial.X, MvPolynomial.monomial_mul,
    spinExponent_raise k l h]
  simp [polySpinMonomialBasis_coe, spinExponent_one, MvPolynomial.smul_monomial]

/-- The highest-weight ordinary monomial is annihilated by raising. -/
theorem polyJplus_monomial_zero (n : ℕ) (k : Fin (n + 1)) (h : k.val = 0) :
    polyJplus n (polySpinMonomialBasis n k) = 0 := by
  apply Subtype.ext
  change MvPolynomial.X 0 * MvPolynomial.pderiv 1 (polySpinMonomialBasis n k : MvPolynomial (Fin 2) ℂ) = 0
  simp [polySpinMonomialBasis_coe, MvPolynomial.pderiv_monomial, spinExponent_one, h]

/-- Lowering an ordinary homogeneous monomial has coefficient n−k. -/
theorem polyJminus_monomial {n : ℕ} (k l : Fin (n + 1)) (h : k.val + 1 = l.val) :
    polyJminus n (polySpinMonomialBasis n k) = ((n - k.val : ℕ) : ℂ) • polySpinMonomialBasis n l := by
  apply Subtype.ext
  change MvPolynomial.X 1 * MvPolynomial.pderiv 0 (polySpinMonomialBasis n k : MvPolynomial (Fin 2) ℂ) = _
  rw [polySpinMonomialBasis_coe, MvPolynomial.pderiv_monomial, MvPolynomial.X, MvPolynomial.monomial_mul,
    spinExponent_lower k l h]
  simp [polySpinMonomialBasis_coe, spinExponent_zero, MvPolynomial.smul_monomial]

/-- The lowest-weight ordinary monomial is annihilated by lowering. -/
theorem polyJminus_monomial_last (n : ℕ) (k : Fin (n + 1)) (h : k.val = n) :
    polyJminus n (polySpinMonomialBasis n k) = 0 := by
  apply Subtype.ext
  change MvPolynomial.X 1 * MvPolynomial.pderiv 0 (polySpinMonomialBasis n k : MvPolynomial (Fin 2) ℂ) = 0
  simp [polySpinMonomialBasis_coe, MvPolynomial.pderiv_monomial, spinExponent_zero, h]

end Foundations.Spin
