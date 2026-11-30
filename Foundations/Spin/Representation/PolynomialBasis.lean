/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.PolynomialAction

/-! # Monomial coordinates for homogeneous spin polynomials

The monomial indexed by k has
exponent (n−k,k); the normalized physical basis uses √(n choose k).
All constructions include degree zero.
-/

noncomputable section
open Module
namespace Foundations.Spin

/-- Exponents of the ordinary monomial x^(n−k)y^k. -/
def spinExponent (n : ℕ) (k : Fin (n + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (n - k.val) + Finsupp.single 1 k.val

@[simp] theorem spinExponent_zero (n : ℕ) (k : Fin (n + 1)) : spinExponent n k 0 = n - k.val := by
  simp [spinExponent]

@[simp] theorem spinExponent_one (n : ℕ) (k : Fin (n + 1)) : spinExponent n k 1 = k.val := by
  simp [spinExponent]

theorem spinExponent_degree (n : ℕ) (k : Fin (n + 1)) : (spinExponent n k).degree = n := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, spinExponent_zero, spinExponent_one]
  exact Nat.sub_add_cancel (Nat.le_of_lt_succ k.isLt)

/-- Every degree-n monomial occurs exactly once, including n=0. -/
def spinExponentEquiv (n : ℕ) : {d : Fin 2 →₀ ℕ // d.degree = n} ≃ Fin (n + 1) where
  toFun d := ⟨d.val 1, by
    have hh := d.property
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hh
    omega⟩
  invFun k := ⟨spinExponent n k, spinExponent_degree n k⟩
  left_inv d := by
    apply Subtype.ext
    ext i
    fin_cases i
    · have hh := d.property
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hh
      change (spinExponent n ⟨d.val 1, _⟩) 0 = d.val 0
      rw [spinExponent_zero]
      change n - d.val 1 = d.val 0
      omega
    · change (spinExponent n ⟨d.val 1, _⟩) 1 = d.val 1
      simp
  right_inv k := by apply Fin.ext; simp

/-- The ordinary monomial basis of the homogeneous submodule. -/
def polySpinMonomialBasis (n : ℕ) : Basis (Fin (n + 1)) ℂ (PolySpin n) :=
  ((MvPolynomial.basisRestrictSupport ℂ {d : Fin 2 →₀ ℕ | d.degree = n}).map
    (LinearEquiv.ofEq _ _ (MvPolynomial.homogeneousSubmodule_eq_finsupp_supported
      (Fin 2) ℂ n).symm)).reindex (spinExponentEquiv n)

instance polySpinFinite (n : ℕ) : FiniteDimensional ℂ (PolySpin n) :=
  Module.Finite.of_basis (polySpinMonomialBasis n)

/-- The homogeneous polynomial space has exactly n+1 independent monomials. -/
theorem polySpin_finrank (n : ℕ) : Module.finrank ℂ (PolySpin n) = n + 1 := by
  simpa using Module.finrank_eq_card_basis (polySpinMonomialBasis n)

/-- The basis vectors are precisely the ordinary polynomial monomials. -/
theorem polySpinMonomialBasis_coe (n : ℕ) (k : Fin (n + 1)) :
    (polySpinMonomialBasis n k : MvPolynomial (Fin 2) ℂ) =
      MvPolynomial.monomial (spinExponent n k) 1 := by
  simp only [polySpinMonomialBasis, Basis.coe_reindex, Basis.coe_map, Function.comp_apply]
  change ((MvPolynomial.basisRestrictSupport ℂ {d : Fin 2 →₀ ℕ | d.degree = n})
    ⟨spinExponent n k, spinExponent_degree n k⟩ : MvPolynomial (Fin 2) ℂ) = _
  change ((AddMonoidAlgebra.supportedEquivFinsupp (R := ℂ) (S := ℂ) {d : Fin 2 →₀ ℕ | d.degree = n}).symm
    (Finsupp.single ⟨spinExponent n k, spinExponent_degree n k⟩ 1) : MvPolynomial (Fin 2) ℂ) = _
  simp [AddMonoidAlgebra.supportedEquivFinsupp, MvPolynomial.monomial]
  exact congrArg (fun f : (Fin 2 →₀ ℕ) →₀ ℂ => AddMonoidAlgebra.ofCoeff f)
    (Finsupp.extendDomain_single
      (⟨spinExponent n k, spinExponent_degree n k⟩ : {d : Fin 2 →₀ ℕ // d.degree = n}) (1 : ℂ))


end Foundations.Spin
