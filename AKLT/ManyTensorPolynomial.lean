/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.ManyPolynomialAction
import Foundations.Spin.Representation.FiniteTensorAction

/-! Physical many-site polynomial realization as tensor multiplication. -/
noncomputable section
set_option maxRecDepth 4000
namespace AKLT
open MvPolynomial Foundations.Spin
variable {V : Type*} [Fintype V] [DecidableEq V]

def sitePolynomialRealization (d : V → ℕ) (v : V) :
    SpinSpace (d v) →ₗ[ℂ] MvPolynomial (V × Fin 2) ℂ :=
  (rename (fun a : Fin 2 => (v,a))).toLinearMap.comp
    ((PolySpin (d v)).subtype.comp (polynomialModel (d v)).toLinearEquiv.toLinearMap)

def manyTensorPolynomialMap (d : V → ℕ) :
    SpinMany d →ₗ[ℂ] MvPolynomial (V × Fin 2) ℂ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ V (MvPolynomial (V × Fin 2) ℂ)).compLinearMap
    (sitePolynomialRealization d))

theorem manyTensorPolynomialMap_tprod (d : V → ℕ) (v : ∀ i, SpinSpace (d i)) :
    manyTensorPolynomialMap d (PiTensorProduct.tprod ℂ v) =
      ∏ i, rename (fun a : Fin 2 => (i,a)) (polynomialModel (d i) (v i)).val := by
  exact PiTensorProduct.lift.tprod v

theorem manySpinExponent_monomial_product (d : V → ℕ) (s : SpinConfiguration d) :
    (monomial (manySpinExponent d s) 1 : MvPolynomial (V × Fin 2) ℂ) =
      ∏ v, (X (v,0) ^ (d v - (s v).val) * X (v,1) ^ (s v).val) := by
  have exponents : manySpinExponent d s =
      ∑ v, (Finsupp.single (v,(0 : Fin 2)) (d v - (s v).val) +
        Finsupp.single (v,(1 : Fin 2)) (s v).val) := by
    ext ⟨v,a⟩
    fin_cases a <;> simp [manySpinExponent, Finsupp.single_apply, eq_comm]
    have point : ∀ x : V, ((if v = x then d x else 0) -
        (if v = x then (s x).val else 0)) =
        if v = x then d x - (s x).val else 0 := by
      intro x
      split_ifs <;> rfl
    simp_rw [point]
    simp
  rw [exponents, monomial_sum_one]
  apply Finset.prod_congr rfl
  intro v hv
  simp only [monomial_add_single, ← X_pow_eq_monomial]

theorem manyTensorPolynomialMap_basis (d : V → ℕ) (s : SpinConfiguration d) :
    manyTensorPolynomialMap d (spinManyBasis d s) =
      (manyPolynomialModel d (spinManyBasis d s)).val := by
  rw [manyPolynomialModel_basis, Submodule.coe_smul, manySpinMonomialBasis_coe,
    manySpinExponent_monomial_product]
  rw [spinManyBasis_tprod, manyTensorPolynomialMap_tprod]
  simp only [polynomialModel_single_coe, map_smul, map_mul, map_pow, rename_X]
  rw [Finset.prod_smul]
  congr 1
  simp only [spinConfigurationScale, Complex.ofReal_prod]

theorem manyTensorPolynomialMap_eq_model (d : V → ℕ) :
    manyTensorPolynomialMap d = (ManySpinPolynomial d).subtype.comp
      (manyPolynomialModel d).toLinearMap := by
  apply (spinManyBasis d).ext
  intro s
  exact manyTensorPolynomialMap_basis d s

theorem manyPolynomialModel_tprod (d : V → ℕ) (v : ∀ i, SpinSpace (d i)) :
    (manyPolynomialModel d (PiTensorProduct.tprod ℂ v)).val =
      ∏ i, rename (fun a : Fin 2 => (i,a)) (polynomialModel (d i) (v i)).val := by
  rw [← manyTensorPolynomialMap_tprod]
  exact (LinearMap.congr_fun (manyTensorPolynomialMap_eq_model d) _).symm

end AKLT
