/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.CheckerBasis

/-! # Exact rational-coordinate diagonal similarity

The rational matrix has the column binomial weight,
while the physical matrix has square-root row and column weights. Their
positive diagonal similarity is an identity for the projection.
-/

noncomputable section
namespace Foundations.Spin

/-- The exact rational matrix of the highest-spin projection in binomial-scaled coordinates. -/
def highestSpinRationalMatrix (n m : ℕ) :
    Matrix (Fin (n + 1) × Fin (m + 1)) (Fin (n + 1) × Fin (m + 1)) ℚ := fun a b =>
  if a.1.val + a.2.val = b.1.val + b.2.val then
    (spinPairWeight n m b : ℚ) / (n + m).choose (b.1.val + b.2.val) else 0

/-- The exact rational matrix viewed in the physical coefficient field. -/
def highestSpinRationalCoordinates (n m : ℕ) :
    Matrix (Fin (n + 1) × Fin (m + 1)) (Fin (n + 1) × Fin (m + 1)) ℂ := fun a b =>
  if a.1.val + a.2.val = b.1.val + b.2.val then
    (spinPairWeight n m b : ℂ) / (n + m).choose (b.1.val + b.2.val) else 0

/-- The complex coordinate matrix is exactly the scalar extension of the rational matrix. -/
theorem highestSpinRationalMatrix_cast (n m : ℕ) :
    (highestSpinRationalMatrix n m).map (algebraMap ℚ ℂ) = highestSpinRationalCoordinates n m := by
  ext a b
  by_cases h : a.1.val + a.2.val = b.1.val + b.2.val
  · simp [highestSpinRationalMatrix, highestSpinRationalCoordinates, Matrix.map_apply, h]
  · simp [highestSpinRationalMatrix, highestSpinRationalCoordinates, Matrix.map_apply, h]

/-- The positive diagonal change from binomial-scaled coordinates to physical orthonormal coordinates. -/
def highestSpinDiagonal (n m : ℕ) :
    Matrix (Fin (n + 1) × Fin (m + 1)) (Fin (n + 1) × Fin (m + 1)) ℂ :=
  Matrix.diagonal fun a => (spinBiNormalization n m a : ℂ)

/-- The exact inverse diagonal coordinate change. -/
def highestSpinDiagonalInverse (n m : ℕ) :
    Matrix (Fin (n + 1) × Fin (m + 1)) (Fin (n + 1) × Fin (m + 1)) ℂ :=
  Matrix.diagonal fun a => (spinBiNormalization n m a : ℂ)⁻¹

/-- The Gram metric in binomial-scaled coordinates. -/
def highestSpinMetric (n m : ℕ) :
    Matrix (Fin (n + 1) × Fin (m + 1)) (Fin (n + 1) × Fin (m + 1)) ℂ :=
  Matrix.diagonal fun a => (spinPairWeight n m a : ℂ)

/-- Every diagonal coordinate scale is strictly positive. -/
theorem highestSpinDiagonal_pos (n m : ℕ) (a : Fin (n + 1) × Fin (m + 1)) :
    0 < (highestSpinDiagonal n m a a).re := by
  simpa [highestSpinDiagonal] using spinBiNormalization_pos n m a

/-- Physical matrix entries in the positive binomial scaling factors. -/
theorem highestSpinProjection_matrix_scale (n m : ℕ) (a b : Fin (n + 1) × Fin (m + 1)) :
    highestSpinProjectionMatrix n m a b =
      if a.1.val + a.2.val = b.1.val + b.2.val then
        (spinBiNormalization n m a : ℂ) * (spinBiNormalization n m b : ℂ) /
          ((n + m).choose (b.1.val + b.2.val) : ℂ) else 0 := by
  rw [highestSpinProjection_matrix, Real.sqrt_mul (Nat.cast_nonneg _),
    ← spinBiNormalization_sqrt, ← spinBiNormalization_sqrt, Complex.ofReal_mul]

/-- Exact positive diagonal similarity between the physical projection and the rational matrix. -/
theorem highestSpinProjection_diagonalSimilarity (n m : ℕ) :
    highestSpinProjectionMatrix n m =
      highestSpinDiagonal n m * highestSpinRationalCoordinates n m * highestSpinDiagonalInverse n m := by
  ext a b
  rw [highestSpinProjection_matrix_scale]
  simp only [highestSpinDiagonal, highestSpinDiagonalInverse, Matrix.diagonal_mul,
    Matrix.mul_diagonal, highestSpinRationalCoordinates]
  by_cases h : a.1.val + a.2.val = b.1.val + b.2.val
  · simp only [if_pos h]
    have hs : (spinBiNormalization n m b : ℂ) ^ 2 = (spinPairWeight n m b : ℂ) := by
      exact_mod_cast spinBiNormalization_sq n m b
    rw [← hs]
    field_simp [spinBiNormalization_complex_ne_zero n m b]
  · simp only [if_neg h, mul_zero, zero_mul]

/-- The displayed inverse diagonal is a right inverse. -/
theorem highestSpinDiagonal_mul_inverse (n m : ℕ) :
    highestSpinDiagonal n m * highestSpinDiagonalInverse n m = 1 := by
  simp only [highestSpinDiagonal, highestSpinDiagonalInverse, Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases h : a = b
  · subst b
    simp [Matrix.one_apply, spinBiNormalization_complex_ne_zero n m a]
  · simp [Matrix.one_apply, h]

/-- The displayed inverse diagonal is a left inverse. -/
theorem highestSpinDiagonal_inverse_mul (n m : ℕ) :
    highestSpinDiagonalInverse n m * highestSpinDiagonal n m = 1 := by
  simp only [highestSpinDiagonal, highestSpinDiagonalInverse, Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases h : a = b
  · subst b
    simp [Matrix.one_apply, spinBiNormalization_complex_ne_zero n m a]
  · simp [Matrix.one_apply, h]

/-- The Gram metric in binomial-scaled coordinates is exactly D†D. -/
theorem highestSpinMetric_eq_diagonal (n m : ℕ) :
    highestSpinMetric n m = (highestSpinDiagonal n m).conjTranspose * highestSpinDiagonal n m := by
  simp only [highestSpinMetric, highestSpinDiagonal, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  simp [← pow_two, spinBiNormalization_complex_sq]

end Foundations.Spin
