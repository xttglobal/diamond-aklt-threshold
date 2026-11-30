/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.Physical
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Many-site polynomial coordinates, with the physical binomial
normalization. -/
noncomputable section
namespace AKLT
open Foundations.Spin Module
variable {V : Type*} [Fintype V]

/-- One independent pair of polynomial variables at each physical site. -/
abbrev ManySpinVariable (V : Type*) := V × Fin 2

/-- Every monomial has the prescribed degree separately at every site. -/
def manySpinDegrees (d : V → ℕ) : Set (ManySpinVariable V →₀ ℕ) :=
  {e | ∀ v, e (v, 0) + e (v, 1) = d v}

/-- The multihomogeneous polynomial space, including zero degrees. -/
abbrev ManySpinPolynomial (d : V → ℕ) :=
  MvPolynomial.restrictSupport ℂ (manySpinDegrees d)

/-- Ordinary product-monomial exponents, without an implicit symmetry sector. -/
def manySpinExponent (d : V → ℕ) (s : SpinConfiguration d) :
    ManySpinVariable V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun x =>
    if x.2 = 0 then d x.1 - (s x.1).val else (s x.1).val

@[simp] theorem manySpinExponent_zero (d : V → ℕ) (s : SpinConfiguration d) (v : V) :
    manySpinExponent d s (v, 0) = d v - (s v).val := by
  simp [manySpinExponent]

@[simp] theorem manySpinExponent_one (d : V → ℕ) (s : SpinConfiguration d) (v : V) :
    manySpinExponent d s (v, 1) = (s v).val := by
  simp [manySpinExponent]

/-- All product indices give admissible full-space monomials. -/
theorem manySpinExponent_degree (d : V → ℕ) (s : SpinConfiguration d) :
    manySpinExponent d s ∈ manySpinDegrees d := by
  intro v
  simp only [manySpinExponent_zero, manySpinExponent_one]
  exact Nat.sub_add_cancel (Nat.le_of_lt_succ (s v).isLt)

/-- Admissible monomials and physical product configurations are in bijection. -/
def manySpinExponentEquiv (d : V → ℕ) :
    (manySpinDegrees d) ≃ SpinConfiguration d where
  toFun e v := ⟨e.val (v, 1), by
    have h := e.property v
    omega⟩
  invFun s := ⟨manySpinExponent d s, manySpinExponent_degree d s⟩
  left_inv e := by
    apply Subtype.ext
    ext ⟨v, a⟩
    have h := e.property v
    fin_cases a
    · change d v - e.val (v, 1) = e.val (v, 0)
      omega
    · simp
  right_inv s := by
    funext v
    apply Fin.ext
    simp

/-- The ordinary product-monomial basis. -/
def manySpinMonomialBasis (d : V → ℕ) :
    Basis (SpinConfiguration d) ℂ (ManySpinPolynomial d) :=
  (MvPolynomial.basisRestrictSupport ℂ (manySpinDegrees d)).reindex (manySpinExponentEquiv d)

instance manySpinPolynomialFinite (d : V → ℕ) : Module.Finite ℂ (ManySpinPolynomial d) :=
  Module.Finite.of_basis (manySpinMonomialBasis d)

/-- Exact full polynomial dimension, with every residual spin coordinate retained. -/
theorem manySpinPolynomial_finrank (d : V → ℕ) :
    Module.finrank ℂ (ManySpinPolynomial d) = ∏ v, (d v + 1) := by
  classical
  simpa [SpinConfiguration, Fintype.card_pi] using
    Module.finrank_eq_card_basis (manySpinMonomialBasis d)

/-- The ordinary basis is the corresponding product monomial. -/
theorem manySpinMonomialBasis_coe (d : V → ℕ) (s : SpinConfiguration d) :
    (manySpinMonomialBasis d s : MvPolynomial (ManySpinVariable V) ℂ) =
      MvPolynomial.monomial (manySpinExponent d s) 1 := by
  simp only [manySpinMonomialBasis, Basis.coe_reindex, Function.comp_apply]
  change ((AddMonoidAlgebra.supportedEquivFinsupp (R := ℂ) (S := ℂ) (manySpinDegrees d)).symm
    (Finsupp.single ⟨manySpinExponent d s, manySpinExponent_degree d s⟩ 1) :
      MvPolynomial (ManySpinVariable V) ℂ) = _
  simp [AddMonoidAlgebra.supportedEquivFinsupp, MvPolynomial.monomial]

variable [DecidableEq V]

/-- The physical basis carries the positive product-binomial scale. -/
def manySpinNormalizedBasis (d : V → ℕ) :
    Basis (SpinConfiguration d) ℂ (ManySpinPolynomial d) :=
  (manySpinMonomialBasis d).unitsSMul fun s =>
    Units.mk0 (spinConfigurationScale d s : ℂ)
      (by exact_mod_cast (spinConfigurationScale_pos d s).ne')

/-- A full-space polynomial realization of the physical Hilbert tensor.
The chosen basis fixes all normalization factors explicitly. -/
def manyPolynomialModel (d : V → ℕ) : SpinMany d ≃ₗ[ℂ] ManySpinPolynomial d :=
  (spinManyBasis d).equiv (manySpinNormalizedBasis d) (Equiv.refl _)

/-- Physical product vectors have the established binomial-normalized image. -/
theorem manyPolynomialModel_basis (d : V → ℕ) (s : SpinConfiguration d) :
    manyPolynomialModel d (spinManyBasis d s) =
      (spinConfigurationScale d s : ℂ) • manySpinMonomialBasis d s := by
  rw [manyPolynomialModel, Basis.equiv_apply]
  simp only [Equiv.refl_apply, manySpinNormalizedBasis, Basis.unitsSMul_apply,
    Units.smul_def, Units.val_mk0]

/-- This realization is onto and injective. -/
theorem manyPolynomialModel_bijective (d : V → ℕ) :
    Function.Bijective (manyPolynomialModel d) := (manyPolynomialModel d).bijective

/-- The binomial-scaled basis represents weighted ordinary monomials. -/
theorem manyPolynomialModel_checker_basis (d : V → ℕ) (s : SpinConfiguration d) :
    manyPolynomialModel d (spinManyCheckerBasis d s) =
      (spinConfigurationWeight d s : ℂ) • manySpinMonomialBasis d s := by
  rw [spinManyCheckerBasis, Basis.unitsSMul_apply]
  simp only [Units.smul_def, Units.val_mk0, map_smul,
    manyPolynomialModel_basis, smul_smul]
  have hscale : (spinConfigurationScale d s : ℂ) * (spinConfigurationScale d s : ℂ) =
      (spinConfigurationWeight d s : ℂ) := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) (spinConfigurationScale_sq d s)
    simpa only [pow_two, Complex.ofReal_mul, Complex.ofReal_natCast] using h
  rw [hscale]

instance manySpinPolynomialNormed (d : V → ℕ) : NormedAddCommGroup (ManySpinPolynomial d) :=
  NormedAddCommGroup.induced _ _ (manyPolynomialModel d).symm (manyPolynomialModel d).symm.injective

instance manySpinPolynomialInner (d : V → ℕ) : InnerProductSpace ℂ (ManySpinPolynomial d) :=
  InnerProductSpace.induced (manyPolynomialModel d).symm

/-- The transported polynomial metric is the physical Hilbert metric. -/
def manyPolynomialIsometry (d : V → ℕ) : SpinMany d ≃ₗᵢ[ℂ] ManySpinPolynomial d :=
  { toLinearEquiv := manyPolynomialModel d
    norm_map' := fun v => by
      change ‖(manyPolynomialModel d).symm (manyPolynomialModel d v)‖ = ‖v‖
      rw [LinearEquiv.symm_apply_apply] }

/-- Ordinary product monomials have inverse binomial Gram weights. Together
with `manyPolynomialModel_checker_basis`, this distinguishes the ordinary
polynomial basis from the binomial-scaled basis. -/
theorem manySpinMonomialBasis_inner (d : V → ℕ) (s t : SpinConfiguration d) :
    inner ℂ (manySpinMonomialBasis d s) (manySpinMonomialBasis d t) =
      if s = t then (spinConfigurationWeight d s : ℂ)⁻¹ else 0 := by
  classical
  have hm := (manyPolynomialIsometry d).inner_map_map (spinManyBasis d s) (spinManyBasis d t)
  change inner ℂ (manyPolynomialModel d (spinManyBasis d s))
    (manyPolynomialModel d (spinManyBasis d t)) = _ at hm
  rw [manyPolynomialModel_basis, manyPolynomialModel_basis,
    inner_smul_left, inner_smul_right] at hm
  simp only [Complex.conj_ofReal] at hm
  rw [(orthonormal_iff_ite.mp (spinManyBasis_orthonormal d)) s t] at hm
  have hs : (spinConfigurationScale d s : ℂ) ≠ 0 := by
    exact_mod_cast (spinConfigurationScale_pos d s).ne'
  have ht : (spinConfigurationScale d t : ℂ) ≠ 0 := by
    exact_mod_cast (spinConfigurationScale_pos d t).ne'
  by_cases h : s = t
  · subst t
    simp only [ite_true] at hm ⊢
    have hsq : (spinConfigurationScale d s : ℂ) * (spinConfigurationScale d s : ℂ) =
        (spinConfigurationWeight d s : ℂ) := by
      have h := congrArg (fun x : ℝ => (x : ℂ)) (spinConfigurationScale_sq d s)
      simpa only [pow_two, Complex.ofReal_mul, Complex.ofReal_natCast] using h
    have hw : (spinConfigurationWeight d s : ℂ) ≠ 0 := hsq ▸ mul_ne_zero hs hs
    apply mul_left_cancel₀ hw
    rw [mul_inv_cancel₀ hw]
    simpa only [← mul_assoc, hsq] using hm
  · simp only [if_neg h] at hm ⊢
    apply mul_left_cancel₀ (mul_ne_zero hs ht)
    simpa only [mul_assoc, mul_zero] using hm

end AKLT
