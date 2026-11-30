/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.PolynomialLadders

/-! # Positive normalized ladder coefficients

With normalized monomials and the positive square-root ladder
convention, binomial normalization converts the polynomial
derivatives into the physical adjacent-weight coefficients.
-/

noncomputable section
open Module
namespace Foundations.Spin

/-- The positive coefficient on an admissible adjacent pair of weights. -/
def spinLadderCoefficient (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  Real.sqrt (((k.val + 1 : ℕ) : ℝ) * ((n - k.val : ℕ) : ℝ))

theorem spinNormalization_adjacent {n : ℕ} (k l : Fin (n + 1))
    (h : k.val + 1 = l.val) :
    spinNormalization n l ^ 2 * (l.val : ℝ) =
      spinNormalization n k ^ 2 * ((n - k.val : ℕ) : ℝ) := by
  rw [spinNormalization_sq, spinNormalization_sq]
  have hh := Nat.choose_succ_right_eq n k.val
  rw [h] at hh
  exact_mod_cast hh

theorem spinLadderCoefficient_sq (n : ℕ) (k : Fin (n + 1)) :
    spinLadderCoefficient n k ^ 2 = ((k.val + 1 : ℕ) : ℝ) * ((n - k.val : ℕ) : ℝ) :=
  Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem spinNormalization_raise {n : ℕ} (k l : Fin (n + 1))
    (h : k.val + 1 = l.val) :
    spinNormalization n l * (l.val : ℝ) =
      spinLadderCoefficient n k * spinNormalization n k := by
  have ha := spinNormalization_adjacent k l h
  have hb := spinLadderCoefficient_sq n k
  rw [h] at hb
  have hp := spinNormalization_pos n k
  have hq := spinNormalization_pos n l
  have hc : 0 ≤ spinLadderCoefficient n k := Real.sqrt_nonneg _
  have hl : 0 ≤ (l.val : ℝ) := Nat.cast_nonneg _
  have he := congrArg (fun x : ℝ => x * l.val) ha
  nlinarith [mul_nonneg hc hp.le, mul_nonneg hq.le hl]

theorem spinNormalization_lower {n : ℕ} (k l : Fin (n + 1))
    (h : k.val + 1 = l.val) :
    spinNormalization n k * ((n - k.val : ℕ) : ℝ) =
      spinLadderCoefficient n k * spinNormalization n l := by
  have ha := spinNormalization_adjacent k l h
  have hb := spinLadderCoefficient_sq n k
  rw [h] at hb
  have hp := spinNormalization_pos n k
  have hq := spinNormalization_pos n l
  have hc : 0 ≤ spinLadderCoefficient n k := Real.sqrt_nonneg _
  have hl : 0 ≤ ((n - k.val : ℕ) : ℝ) := Nat.cast_nonneg _
  have he := congrArg (fun x : ℝ => x * ((n - k.val : ℕ) : ℝ)) ha
  nlinarith [mul_nonneg hc hq.le, mul_nonneg hp.le hl]

/-- Raising in the positive normalized polynomial basis. -/
theorem polyJplus_normalized {n : ℕ} (k l : Fin (n + 1)) (h : k.val + 1 = l.val) :
    polyJplus n (polySpinNormalizedBasis n l) =
      (spinLadderCoefficient n k : ℂ) • polySpinNormalizedBasis n k := by
  simp only [polySpinNormalizedBasis, Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, map_smul,
    polyJplus_monomial l k h, smul_smul]
  congr 1
  exact_mod_cast spinNormalization_raise k l h

/-- Lowering in the positive normalized polynomial basis. -/
theorem polyJminus_normalized {n : ℕ} (k l : Fin (n + 1)) (h : k.val + 1 = l.val) :
    polyJminus n (polySpinNormalizedBasis n k) =
      (spinLadderCoefficient n k : ℂ) • polySpinNormalizedBasis n l := by
  simp only [polySpinNormalizedBasis, Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, map_smul,
    polyJminus_monomial k l h, smul_smul]
  congr 1
  exact_mod_cast spinNormalization_lower k l h

/-- Exact magnetic weights in the normalized polynomial basis. -/
theorem polyJz_normalized (n : ℕ) (k : Fin (n + 1)) :
    polyJz n (polySpinNormalizedBasis n k) =
      ((n : ℂ) / 2 - k.val) • polySpinNormalizedBasis n k := by
  simp only [polySpinNormalizedBasis, Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, map_smul,
    polyJz_monomial, smul_smul]
  rw [mul_comm]

end Foundations.Spin
