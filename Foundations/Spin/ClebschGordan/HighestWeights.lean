/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.PolynomialCoefficients

/-! # Exact highest-vector squared weights and normalization

The squared
binomial weights and their normalizing sum are derived from the
unit highest vector, including its alternating magnetic phase.
-/

noncomputable section
namespace Foundations.Spin

/-- Unnormalized squared weight of the bracket highest vector. -/
def cgHighestWeight (a b r : ℕ) (t : Fin (r + 1)) : ℝ :=
  (r.choose t.val : ℝ) ^ 2 /
    spinPairWeight (a + r) (b + r) (cgHighestIndex a b r t)

/-- Every admissible bracket highest weight is strictly positive. -/
theorem cgHighestWeight_pos (a b r : ℕ) (t : Fin (r + 1)) :
    0 < cgHighestWeight a b r t := by
  apply div_pos
  · exact sq_pos_of_pos (by exact_mod_cast Nat.choose_pos (by omega : t.val ≤ r))
  · exact_mod_cast spinPairWeight_pos (a + r) (b + r) (cgHighestIndex a b r t)

/-- The squared coefficient equals its exact binomial weight divided by the norm squared. -/
theorem cgHighestCoefficient_sq_norm (a b r : ℕ) (t : Fin (r + 1)) :
    ‖cgHighestCoefficient a b r t‖ ^ 2 = cgHighestWeight a b r t / cgHighestNorm a b r ^ 2 := by
  simp only [cgHighestCoefficient, norm_div, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, Complex.norm_natCast,
    Complex.norm_of_nonneg (cgHighestNorm_pos a b r).le,
    Complex.norm_of_nonneg (spinBiNormalization_pos (a + r) (b + r) (cgHighestIndex a b r t)).le]
  rw [div_pow, mul_pow, spinBiNormalization_sq]
  simp only [cgHighestWeight, div_div, mul_comm]

/-- The highest-vector norm squared is exactly the finite binomial weight sum. -/
theorem cgHighestNorm_sq_sum (a b r : ℕ) :
    cgHighestNorm a b r ^ 2 = ∑ t : Fin (r + 1), cgHighestWeight a b r t := by
  have h := cgHighestCoefficient_normalized a b r
  simp only [cgHighestCoefficient_sq_norm, ← Finset.sum_div] at h
  exact (div_eq_one_iff_eq (pow_ne_zero 2 (cgHighestNorm_pos a b r).ne')).mp h |>.symm

/-- The physical squared coefficient is the normalized binomial weight. -/
theorem cgHighestCoefficient_sq_norm_normalized (a b r : ℕ) (t : Fin (r + 1)) :
    ‖cgHighestCoefficient a b r t‖ ^ 2 =
      cgHighestWeight a b r t / ∑ u : Fin (r + 1), cgHighestWeight a b r u := by
  rw [cgHighestCoefficient_sq_norm, cgHighestNorm_sq_sum]

/-- Exact signed square-root convention for the normalized highest coefficient. -/
theorem cgHighestCoefficient_signed_sqrt (a b r : ℕ) (t : Fin (r + 1)) :
    cgHighestCoefficient a b r t = (-1 : ℂ) ^ t.val *
      (Real.sqrt (cgHighestWeight a b r t / ∑ u : Fin (r + 1), cgHighestWeight a b r u) : ℂ) := by
  rw [← cgHighestCoefficient_sq_norm_normalized, Real.sqrt_sq (norm_nonneg _)]
  simp only [cgHighestCoefficient, norm_div, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, Complex.norm_natCast,
    Complex.norm_of_nonneg (cgHighestNorm_pos a b r).le,
    Complex.norm_of_nonneg (spinBiNormalization_pos (a + r) (b + r) (cgHighestIndex a b r t)).le,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

/-- Largest first magnetic weight is j₁, and its difference from j₁−t is exactly t. -/
theorem cgHighest_source_phase_index (a b r : ℕ) (t : Fin (r + 1)) :
    min (((a + r : ℕ) : ℝ) / 2)
      (((a + b : ℕ) : ℝ) / 2 + ((b + r : ℕ) : ℝ) / 2) -
        (((a + r : ℕ) : ℝ) / 2 - t.val) = t.val := by
  rw [min_eq_left (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) b])]
  ring

end Foundations.Spin
