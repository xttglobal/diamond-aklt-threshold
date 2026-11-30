/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.Irreducible

/-! # Bidegree polynomial spaces for Clebsch–Gordan

The two factors use independent pairs of variables.
Bidegree is a weighted homogeneous submodule of the four-variable
polynomial ring, with a product-indexed monomial basis.
-/

noncomputable section
open Module
namespace Foundations.Spin

/-- The site and the coordinate within each two-dimensional factor. -/
abbrev SpinBiVariable := Fin 2 × Fin 2

/-- Separate degrees in the two pairs of variables. -/
def spinBiWeight (i : SpinBiVariable) : ℕ × ℕ :=
  (if i.1 = 0 then 1 else 0, if i.1 = 1 then 1 else 0)

/-- Polynomials of bidegree (n,m). -/
abbrev BiPolySpin (n m : ℕ) :=
  MvPolynomial.weightedHomogeneousSubmodule ℂ spinBiWeight (n, m)

theorem spinBiWeight_degree (d : SpinBiVariable →₀ ℕ) :
    Finsupp.weight spinBiWeight d = (d (0, 0) + d (0, 1), d (1, 0) + d (1, 1)) := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, spinBiWeight,
    Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The ordinary product monomial exponent. -/
def spinBiExponent (n m : ℕ) (k : Fin (n + 1) × Fin (m + 1)) : SpinBiVariable →₀ ℕ :=
  Finsupp.single (0, 0) (n - k.1.val) + Finsupp.single (0, 1) k.1.val +
    Finsupp.single (1, 0) (m - k.2.val) + Finsupp.single (1, 1) k.2.val

@[simp] theorem spinBiExponent_00 (n m : ℕ) (k : Fin (n + 1) × Fin (m + 1)) :
    spinBiExponent n m k (0, 0) = n - k.1.val := by simp [spinBiExponent]
@[simp] theorem spinBiExponent_01 (n m : ℕ) (k : Fin (n + 1) × Fin (m + 1)) :
    spinBiExponent n m k (0, 1) = k.1.val := by simp [spinBiExponent]
@[simp] theorem spinBiExponent_10 (n m : ℕ) (k : Fin (n + 1) × Fin (m + 1)) :
    spinBiExponent n m k (1, 0) = m - k.2.val := by simp [spinBiExponent]
@[simp] theorem spinBiExponent_11 (n m : ℕ) (k : Fin (n + 1) × Fin (m + 1)) :
    spinBiExponent n m k (1, 1) = k.2.val := by simp [spinBiExponent]

theorem spinBiExponent_degree (n m : ℕ) (k : Fin (n + 1) × Fin (m + 1)) :
    Finsupp.weight spinBiWeight (spinBiExponent n m k) = (n, m) := by
  rw [spinBiWeight_degree]
  simp only [spinBiExponent_00, spinBiExponent_01, spinBiExponent_10, spinBiExponent_11]
  rw [Nat.sub_add_cancel (Nat.le_of_lt_succ k.1.isLt),
    Nat.sub_add_cancel (Nat.le_of_lt_succ k.2.isLt)]

/-- Every admissible bidegree exponent has exactly one physical product index. -/
def spinBiExponentEquiv (n m : ℕ) :
    {d : SpinBiVariable →₀ ℕ // Finsupp.weight spinBiWeight d = (n, m)} ≃
      Fin (n + 1) × Fin (m + 1) where
  toFun d :=
    (⟨d.val (0, 1), by have hh := congrArg Prod.fst d.property; rw [spinBiWeight_degree] at hh; simp at hh; omega⟩,
     ⟨d.val (1, 1), by have hh := congrArg Prod.snd d.property; rw [spinBiWeight_degree] at hh; simp at hh; omega⟩)
  invFun k := ⟨spinBiExponent n m k, spinBiExponent_degree n m k⟩
  left_inv d := by
    apply Subtype.ext
    ext ⟨s, i⟩
    have h0 := congrArg Prod.fst d.property
    have h1 := congrArg Prod.snd d.property
    rw [spinBiWeight_degree] at h0 h1
    simp only [Prod.fst, Prod.snd] at h0 h1
    fin_cases s <;> fin_cases i <;> simp [spinBiExponent] <;> omega
  right_inv k := by ext <;> simp

/-- The full ordinary monomial basis of the bidegree submodule. -/
def biPolySpinMonomialBasis (n m : ℕ) :
    Basis (Fin (n + 1) × Fin (m + 1)) ℂ (BiPolySpin n m) :=
  ((MvPolynomial.basisRestrictSupport ℂ
    {d : SpinBiVariable →₀ ℕ | Finsupp.weight spinBiWeight d = (n, m)}).map
      (LinearEquiv.ofEq _ _
        (MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported ℂ spinBiWeight (n, m)).symm)).reindex
          (spinBiExponentEquiv n m)

instance biPolySpinFinite (n m : ℕ) : FiniteDimensional ℂ (BiPolySpin n m) :=
  Module.Finite.of_basis (biPolySpinMonomialBasis n m)

/-- Exact product dimension of the bidegree space. -/
theorem biPolySpin_finrank (n m : ℕ) : Module.finrank ℂ (BiPolySpin n m) = (n + 1) * (m + 1) := by
  simpa using Module.finrank_eq_card_basis (biPolySpinMonomialBasis n m)

/-- The basis vectors are exactly the ordinary product monomials. -/
theorem biPolySpinMonomialBasis_coe (n m : ℕ) (k : Fin (n + 1) × Fin (m + 1)) :
    (biPolySpinMonomialBasis n m k : MvPolynomial SpinBiVariable ℂ) =
      MvPolynomial.monomial (spinBiExponent n m k) 1 := by
  simp only [biPolySpinMonomialBasis, Basis.coe_reindex, Basis.coe_map, Function.comp_apply]
  change ((AddMonoidAlgebra.supportedEquivFinsupp (R := ℂ) (S := ℂ)
    {d : SpinBiVariable →₀ ℕ | Finsupp.weight spinBiWeight d = (n, m)}).symm
      (Finsupp.single ⟨spinBiExponent n m k, spinBiExponent_degree n m k⟩ 1) :
        MvPolynomial SpinBiVariable ℂ) = _
  simp [AddMonoidAlgebra.supportedEquivFinsupp, MvPolynomial.monomial]
  exact congrArg (fun f : (SpinBiVariable →₀ ℕ) →₀ ℂ => AddMonoidAlgebra.ofCoeff f)
    (Finsupp.extendDomain_single
      (⟨spinBiExponent n m k, spinBiExponent_degree n m k⟩ :
        {d : SpinBiVariable →₀ ℕ // Finsupp.weight spinBiWeight d = (n, m)}) (1 : ℂ))

end Foundations.Spin
