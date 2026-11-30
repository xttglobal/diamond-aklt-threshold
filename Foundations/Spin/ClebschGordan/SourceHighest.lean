/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.GeneralCoefficients

/-! # Identification with the recursive highest-vector convention

The initial weight, upward magnetic recurrence, normalization and alternating
phase of the recursive description of the highest vector are all identified
with the constructed physical bracket highest vector.
-/

noncomputable section
namespace Foundations.Spin

/-- The recursive weights: the highest squared weights rescaled to initial value one at lo. -/
def cgSourceHighestWeight (a b r : ℕ) (t : Fin (r + 1)) : ℝ :=
  cgHighestWeight a b r t / cgHighestWeight a b r (Fin.last r)

/-- The initial recursive weight is one. -/
theorem cgSourceHighestWeight_initial (a b r : ℕ) :
    cgSourceHighestWeight a b r (Fin.last r) = 1 := by
  exact div_self (cgHighestWeight_pos a b r (Fin.last r)).ne'

/-- The normalized recursive weights are the physical squared weights. -/
theorem cgSourceHighestWeight_normalized (a b r : ℕ) (t : Fin (r + 1)) :
    cgSourceHighestWeight a b r t / ∑ u : Fin (r + 1), cgSourceHighestWeight a b r u =
      cgHighestWeight a b r t / ∑ u : Fin (r + 1), cgHighestWeight a b r u := by
  simp only [cgSourceHighestWeight, ← Finset.sum_div]
  exact div_div_div_cancel_right₀ (cgHighestWeight_pos a b r (Fin.last r)).ne' _ _

/-- The signed square roots of the normalized recursive weights are the highest coefficients. -/
theorem cgSourceHighest_coefficient (a b r : ℕ) (t : Fin (r + 1)) :
    inner ℂ (spinPairBasis (a + r) (b + r) (cgHighestIndex a b r t))
      (cgTensorIsometry a b r (EuclideanSpace.single (0 : Fin (a + b + 1)) 1)) =
      (-1 : ℂ) ^ t.val * (Real.sqrt
        (cgSourceHighestWeight a b r t / ∑ u : Fin (r + 1), cgSourceHighestWeight a b r u) : ℂ) := by
  rw [cgTensorIsometry_highest_coefficient, cgHighestCoefficient_signed_sqrt,
    cgSourceHighestWeight_normalized]

/-- The lower magnetic endpoint of the recursion is attained by the last bracket term. -/
theorem cgSourceHighest_lo (a b r : ℕ) :
    max (-(((a + r : ℕ) : ℝ) / 2))
      (((a + b : ℕ) : ℝ) / 2 - ((b + r : ℕ) : ℝ) / 2) =
        ((a + r : ℕ) : ℝ) / 2 - r := by
  rw [max_eq_right (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) a])]
  push_cast
  ring

/-- The recursive weights follow the guarded adjacent binomial recurrence. -/
theorem cgSourceHighestWeight_step (a b r : ℕ) (t l : Fin (r + 1)) (hl : t.val + 1 = l.val) :
    cgSourceHighestWeight a b r t = cgSourceHighestWeight a b r l *
      (((a + r : ℕ) : ℝ) - t.val) * (t.val + 1) /
        (((b : ℝ) + t.val + 1) * ((r : ℝ) - t.val)) := by
  unfold cgSourceHighestWeight
  rw [cgHighestWeight_step a b r t l hl]
  ring

/-- The same ratio in terms of the spins j₁, j₂, J and the magnetic number μ. -/
theorem cgSourceHighestWeight_magnetic_step (a b r : ℕ) (t l : Fin (r + 1))
    (hl : t.val + 1 = l.val) :
    let j₁ := ((a + r : ℕ) : ℝ) / 2
    let j₂ := ((b + r : ℕ) : ℝ) / 2
    let J := ((a + b : ℕ) : ℝ) / 2
    let μ := j₁ - l.val
    cgSourceHighestWeight a b r t = cgSourceHighestWeight a b r l *
      ((j₁ - μ) * (j₁ + μ + 1) / ((j₂ - J + μ + 1) * (j₂ + J - μ))) := by
  dsimp only
  rw [cgSourceHighestWeight_step a b r t l hl]
  have h : (l.val : ℝ) = t.val + 1 := by exact_mod_cast hl.symm
  rw [h]
  push_cast
  ring

end Foundations.Spin
