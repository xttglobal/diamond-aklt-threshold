/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.NormalizedLadders

/-! # Physical spin operators in normalized Hilbert coordinates

All operators below transport homogeneous
polynomial differential operators through the constructed polynomial
isometry. Basis actions use admissible indices and explicit endpoint cases.
-/

noncomputable section
open Module
namespace Foundations.Spin

/-- Transport a polynomial operator into physical Hilbert coordinates. -/
def physicalOperator (n : ℕ) (A : PolySpin n →ₗ[ℂ] PolySpin n) :
    SpinSpace n →L[ℂ] SpinSpace n :=
  ((polySpinCoordinates n).toLinearMap ∘ₗ A ∘ₗ
    (polynomialModel n).toLinearMap).toContinuousLinearMap

/-- Physical raising operator, obtained from x∂y. -/
def Jplus (n : ℕ) := physicalOperator n (polyJplus n)
/-- Physical lowering operator, obtained from y∂x. -/
def Jminus (n : ℕ) := physicalOperator n (polyJminus n)
/-- Physical magnetic operator, obtained from (x∂x−y∂y)/2. -/
def Jz (n : ℕ) := physicalOperator n (polyJz n)

theorem physicalOperator_model (n : ℕ) (A : PolySpin n →ₗ[ℂ] PolySpin n) (v : SpinSpace n) :
    polynomialModel n (physicalOperator n A v) = A (polynomialModel n v) := by
  exact (polySpinCoordinates n).symm_apply_apply _

/-- Adjacent physical raising coefficient with positive normalization. -/
theorem Jplus_single {n : ℕ} (k l : Fin (n + 1)) (h : k.val + 1 = l.val) :
    Jplus n (EuclideanSpace.single l 1) =
      (spinLadderCoefficient n k : ℂ) • EuclideanSpace.single k 1 := by
  apply (polynomialModel n).injective
  rw [Jplus, physicalOperator_model, map_smul, polynomialModel_single,
    polynomialModel_single, polyJplus_normalized k l h]

/-- Adjacent physical lowering coefficient with positive normalization. -/
theorem Jminus_single {n : ℕ} (k l : Fin (n + 1)) (h : k.val + 1 = l.val) :
    Jminus n (EuclideanSpace.single k 1) =
      (spinLadderCoefficient n k : ℂ) • EuclideanSpace.single l 1 := by
  apply (polynomialModel n).injective
  rw [Jminus, physicalOperator_model, map_smul, polynomialModel_single,
    polynomialModel_single, polyJminus_normalized k l h]

/-- Magnetic weights in physical coordinates. -/
theorem Jz_single (n : ℕ) (k : Fin (n + 1)) :
    Jz n (EuclideanSpace.single k 1) =
      ((n : ℂ) / 2 - k.val) • EuclideanSpace.single k 1 := by
  apply (polynomialModel n).injective
  rw [Jz, physicalOperator_model, map_smul, polynomialModel_single, polyJz_normalized]

/-- Raising annihilates the highest-weight vector, including degree zero. -/
theorem Jplus_single_zero (n : ℕ) (k : Fin (n + 1)) (h : k.val = 0) :
    Jplus n (EuclideanSpace.single k 1) = 0 := by
  apply (polynomialModel n).injective
  rw [Jplus, physicalOperator_model, polynomialModel_single, map_zero]
  simp only [polySpinNormalizedBasis, Basis.unitsSMul_apply, Units.smul_def,
    Units.val_mk0, map_smul, polyJplus_monomial_zero n k h, smul_zero]

/-- Lowering annihilates the lowest-weight vector, including degree zero. -/
theorem Jminus_single_last (n : ℕ) (k : Fin (n + 1)) (h : k.val = n) :
    Jminus n (EuclideanSpace.single k 1) = 0 := by
  apply (polynomialModel n).injective
  rw [Jminus, physicalOperator_model, polynomialModel_single, map_zero]
  simp only [polySpinNormalizedBasis, Basis.unitsSMul_apply, Units.smul_def,
    Units.val_mk0, map_smul, polyJminus_monomial_last n k h, smul_zero]

/-- The raising action on a basis vector as a guarded finite sum. -/
theorem Jplus_single_sum (n : ℕ) (k : Fin (n + 1)) :
    Jplus n (EuclideanSpace.single k 1) =
      ∑ l : Fin (n + 1), if l.val + 1 = k.val then
        (spinLadderCoefficient n l : ℂ) • EuclideanSpace.single l 1 else 0 := by
  by_cases hk : k.val = 0
  · rw [Jplus_single_zero n k hk]
    symm
    apply Finset.sum_eq_zero
    intro l _
    rw [if_neg (by omega)]
  · let l : Fin (n + 1) := ⟨k.val - 1, by omega⟩
    have hl : l.val + 1 = k.val := by dsimp [l]; omega
    rw [Jplus_single l k hl]
    symm
    rw [Finset.sum_eq_single l]
    · rw [if_pos hl]
    · intro b _ hb
      rw [if_neg (by intro hh; apply hb; apply Fin.ext; omega)]
    · simp

/-- The lowering action on a basis vector as a guarded finite sum. -/
theorem Jminus_single_sum (n : ℕ) (k : Fin (n + 1)) :
    Jminus n (EuclideanSpace.single k 1) =
      ∑ l : Fin (n + 1), if k.val + 1 = l.val then
        (spinLadderCoefficient n k : ℂ) • EuclideanSpace.single l 1 else 0 := by
  by_cases hk : k.val = n
  · rw [Jminus_single_last n k hk]
    symm
    apply Finset.sum_eq_zero
    intro l _
    rw [if_neg (by have hh := l.isLt; omega)]
  · let l : Fin (n + 1) := ⟨k.val + 1, by have hh := k.isLt; omega⟩
    have hl : k.val + 1 = l.val := rfl
    rw [Jminus_single k l hl]
    symm
    rw [Finset.sum_eq_single l]
    · rw [if_pos hl]
    · intro b _ hb
      rw [if_neg (by intro hh; apply hb; apply Fin.ext; omega)]
    · simp

end Foundations.Spin
