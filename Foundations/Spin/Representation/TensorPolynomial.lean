/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.SymmetricSubspace

/-! # Polynomial multiplication from the tensor power

Each elementary tensor word maps to the product
of its coordinate variables. On the symmetric weight vectors this gives
exactly the normalized physical monomials.
-/

noncomputable section
open Module WithLp
open scoped InnerProductSpace
namespace Foundations.Spin

/-- The admissible polynomial basis index associated with a tensor word. -/
def spinWordIndex (n : ℕ) (s : Fin n → Fin 2) : Fin (n + 1) :=
  ⟨spinWordWeight n s, Nat.lt_succ_of_le (spinWordWeight_le n s)⟩

/-- Polynomial multiplication on elementary tensor coordinates. -/
def tensorPolynomialMap (n : ℕ) : SpinTensor n →ₗ[ℂ] PolySpin n :=
  (spinTensorBasis n).constr ℂ fun s => polySpinMonomialBasis n (spinWordIndex n s)

theorem tensorPolynomialMap_basis (n : ℕ) (s : Fin n → Fin 2) :
    tensorPolynomialMap n (spinTensorBasis n s) = polySpinMonomialBasis n (spinWordIndex n s) :=
  Basis.constr_basis _ _ _ _

theorem tensorPolynomialMap_sum (n : ℕ) (v : SpinTensor n) :
    tensorPolynomialMap n v = ∑ s : Fin n → Fin 2,
      spinTensorCoordinates n v s • polySpinMonomialBasis n (spinWordIndex n s) := by
  exact (spinTensorBasis n).constr_apply_fintype ℂ _ v

/-- Every normalized symmetric tensor has the prescribed normalized polynomial image. -/
theorem tensorPolynomialMap_symmetricTensor (n : ℕ) (k : Fin (n + 1)) :
    tensorPolynomialMap n (symmetricTensor n k) = polySpinNormalizedBasis n k := by
  classical
  rw [tensorPolynomialMap_sum]
  simp only [symmetricTensor_coordinates, ite_smul, zero_smul]
  rw [← Finset.sum_filter]
  have hsum : (∑ s ∈ Finset.univ.filter (fun s : Fin n → Fin 2 => spinWordWeight n s = k.val),
      (spinNormalization n k : ℂ)⁻¹ • polySpinMonomialBasis n (spinWordIndex n s)) =
      (n.choose k.val : ℂ) • ((spinNormalization n k : ℂ)⁻¹ • polySpinMonomialBasis n k) := by
    calc
      _ = ∑ _s ∈ Finset.univ.filter (fun s : Fin n → Fin 2 => spinWordWeight n s = k.val),
          (spinNormalization n k : ℂ)⁻¹ • polySpinMonomialBasis n k := by
        apply Finset.sum_congr rfl
        intro s hs
        have he : spinWordIndex n s = k := Fin.ext (Finset.mem_filter.mp hs).2
        rw [he]
      _ = _ := by
        rw [Finset.sum_const, spinWordWeight_card]
        exact (Nat.cast_smul_eq_nsmul ℂ _ _).symm
  rw [hsum]
  simp only [polySpinNormalizedBasis, Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, smul_smul]
  have hn : (spinNormalization n k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (spinNormalization_pos n k).ne'
  have hs : (spinNormalization n k : ℂ)^2 = (n.choose k.val : ℂ) := by
    exact_mod_cast spinNormalization_sq n k
  rw [← hs, pow_two, mul_assoc, mul_inv_cancel₀ hn, mul_one]

theorem spinWord_variable_product (n : ℕ) (s : Fin n → Fin 2) :
    (polySpinMonomialBasis n (spinWordIndex n s) : MvPolynomial (Fin 2) ℂ) =
      ∏ i, MvPolynomial.X (s i) := by
  classical
  rw [polySpinMonomialBasis_coe, spinExponent, MvPolynomial.monomial_add_single,
    ← MvPolynomial.X_pow_eq_monomial]
  have hvar (i : Fin n) : (MvPolynomial.X (s i) : MvPolynomial (Fin 2) ℂ) =
      if s i = 1 then MvPolynomial.X 1 else MvPolynomial.X 0 := by
    by_cases h : s i = 1
    · simp [h]
    · have hz : s i = 0 := by
        apply Fin.ext
        have hl := (s i).isLt
        have hn : (s i).val ≠ 1 := fun hh => h (Fin.ext hh)
        simp only [Fin.val_zero]
        omega
      simp [hz]
  simp_rw [hvar]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hc : (Finset.univ.filter fun i => ¬s i = 1).card = n - spinWordWeight n s := by
    have hh := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => s i = 1)
    change (Finset.univ.filter fun i => s i ≠ 1).card = n -
      (Finset.univ.filter fun i => s i = 1).card
    simp only [Finset.card_univ, Fintype.card_fin] at hh
    change (Finset.univ.filter fun i : Fin n => s i = 1).card +
      (Finset.univ.filter fun i : Fin n => s i ≠ 1).card = n at hh
    omega
  change MvPolynomial.X 0 ^ (n - spinWordWeight n s) * MvPolynomial.X 1 ^ spinWordWeight n s = _
  rw [hc]
  exact mul_comm _ _

/-- A vector in the defining two-space represents its coordinate linear polynomial. -/
def spinLinearPolynomial (v : EuclideanSpace ℂ (Fin 2)) : MvPolynomial (Fin 2) ℂ :=
  ∑ j, v j • MvPolynomial.X j

/-- The tensor map is multiplication of the corresponding linear polynomials. -/
theorem tensorPolynomialMap_tprod (n : ℕ) (v : Fin n → EuclideanSpace ℂ (Fin 2)) :
    (tensorPolynomialMap n (PiTensorProduct.tprod ℂ v) : MvPolynomial (Fin 2) ℂ) =
      ∏ i, spinLinearPolynomial (v i) := by
  rw [tensorPolynomialMap_sum]
  simp only [Submodule.coe_sum, Submodule.coe_smul, spinTensorCoordinates_tprod,
    spinWord_variable_product]
  calc
    _ = ∑ s : Fin n → Fin 2, ∏ i, (v i (s i) • (MvPolynomial.X (s i) : MvPolynomial (Fin 2) ℂ)) := by
      apply Finset.sum_congr rfl
      intro s _
      exact (Finset.prod_smul _ _ _).symm
    _ = _ := (Fintype.prod_sum (fun i j => v i j • (MvPolynomial.X j : MvPolynomial (Fin 2) ℂ))).symm

theorem spinLinearPolynomial_action (g : Matrix (Fin 2) (Fin 2) ℂ)
    (v : EuclideanSpace ℂ (Fin 2)) :
    spinLinearPolynomial (Matrix.toEuclideanLin g v) = spinPolynomialAction g (spinLinearPolynomial v) := by
  simp only [spinLinearPolynomial, Fin.sum_univ_two, map_add, map_smul,
    spinPolynomialAction_X, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.toLp_apply]
  module

/-- Polynomial multiplication intertwines the tensor and homogeneous actions. -/
theorem tensorPolynomialMap_intertwines (n : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ)
    (v : SpinTensor n) :
    tensorPolynomialMap n (spinTensorAction n g v) = polySpinAction n g (tensorPolynomialMap n v) := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [map_smul]
    congr 1
    apply Subtype.ext
    rw [spinTensorAction_tprod, tensorPolynomialMap_tprod, polySpinAction_coe,
      tensorPolynomialMap_tprod, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    exact spinLinearPolynomial_action g (v i)
  | add x y hx hy => simp only [map_add, hx, hy]

end Foundations.Spin
