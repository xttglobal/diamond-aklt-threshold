/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.TensorWeights

/-! # Tensor-local compatibility of the exact diagonal similarity

The interacting pair is embedded with identity
on every spectator coordinate. The product-binomial diagonal change
reduces exactly to the pair diagonal change on that local block.
-/

noncomputable section
namespace Foundations.Spin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact local matrix embedding with all spectator coordinates fixed. -/
def spinPairLocalMatrix (n : ι → ℕ) (i j : ι)
    (A : Matrix (Fin (n i + 1) × Fin (n j + 1)) (Fin (n i + 1) × Fin (n j + 1)) ℂ) :
    Matrix (SpinConfiguration n) (SpinConfiguration n) ℂ := fun s t =>
  if ∀ k, k ≠ i → k ≠ j → s k = t k then A (s i, s j) (t i, t j) else 0

/-- Product-binomial diagonal change on the physical tensor basis. -/
def spinManyDiagonal (n : ι → ℕ) : Matrix (SpinConfiguration n) (SpinConfiguration n) ℂ :=
  Matrix.diagonal fun s => (spinConfigurationScale n s : ℂ)

/-- Exact inverse product-binomial diagonal change. -/
def spinManyDiagonalInverse (n : ι → ℕ) : Matrix (SpinConfiguration n) (SpinConfiguration n) ℂ :=
  Matrix.diagonal fun s => (spinConfigurationScale n s : ℂ)⁻¹

/-- The many-site binomial-scaled metric has the exact product-binomial diagonal. -/
def spinManyMetric (n : ι → ℕ) : Matrix (SpinConfiguration n) (SpinConfiguration n) ℂ :=
  Matrix.diagonal fun s => (spinConfigurationWeight n s : ℂ)

/-- The tensor diagonal is everywhere strictly positive. -/
theorem spinManyDiagonal_pos (n : ι → ℕ) (s : SpinConfiguration n) : 0 < (spinManyDiagonal n s s).re := by
  simpa [spinManyDiagonal] using spinConfigurationScale_pos n s

/-- The tensor metric is exactly D†D. -/
theorem spinManyMetric_eq_diagonal (n : ι → ℕ) :
    spinManyMetric n = (spinManyDiagonal n).conjTranspose * spinManyDiagonal n := by
  simp only [spinManyMetric, spinManyDiagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  have hs : (spinConfigurationScale n s : ℂ) ^ 2 = (spinConfigurationWeight n s : ℂ) := by
    exact_mod_cast spinConfigurationScale_sq n s
  simp [← pow_two, hs]

/-- The physical many-site diagonal has the displayed exact right inverse. -/
theorem spinManyDiagonal_mul_inverse (n : ι → ℕ) : spinManyDiagonal n * spinManyDiagonalInverse n = 1 := by
  simp only [spinManyDiagonal, spinManyDiagonalInverse, Matrix.diagonal_mul_diagonal]
  ext s t
  by_cases h : s = t
  · subst t
    have hs : (spinConfigurationScale n s : ℂ) ≠ 0 := by exact_mod_cast (spinConfigurationScale_pos n s).ne'
    simp [Matrix.one_apply, hs]
  · simp [Matrix.one_apply, h]

/-- The physical many-site diagonal has the displayed exact left inverse. -/
theorem spinManyDiagonal_inverse_mul (n : ι → ℕ) : spinManyDiagonalInverse n * spinManyDiagonal n = 1 := by
  simp only [spinManyDiagonal, spinManyDiagonalInverse, Matrix.diagonal_mul_diagonal]
  ext s t
  by_cases h : s = t
  · subst t
    have hs : (spinConfigurationScale n s : ℂ) ≠ 0 := by exact_mod_cast (spinConfigurationScale_pos n s).ne'
    simp [Matrix.one_apply, hs]
  · simp [Matrix.one_apply, h]

/-- Diagonal similarity commutes with the exact tensor-local embedding of every pair matrix. -/
theorem spinPairLocalMatrix_diagonalSimilarity (n : ι → ℕ) (i j : ι) (hij : i ≠ j)
    (A : Matrix (Fin (n i + 1) × Fin (n j + 1)) (Fin (n i + 1) × Fin (n j + 1)) ℂ) :
    spinManyDiagonal n * spinPairLocalMatrix n i j A * spinManyDiagonalInverse n =
      spinPairLocalMatrix n i j (highestSpinDiagonal (n i) (n j) * A * highestSpinDiagonalInverse (n i) (n j)) := by
  ext s t
  simp only [spinManyDiagonal, spinManyDiagonalInverse, Matrix.diagonal_mul, Matrix.mul_diagonal,
    spinPairLocalMatrix, highestSpinDiagonal, highestSpinDiagonalInverse]
  by_cases h : ∀ k, k ≠ i → k ≠ j → s k = t k
  · simp only [if_pos h, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [spinConfigurationScale_pair n i j hij s, spinConfigurationScale_pair n i j hij t,
      spinSpectatorScale_eq n i j s t h]
    have hr : (spinSpectatorScale n i j t : ℂ) ≠ 0 := by exact_mod_cast (spinSpectatorScale_pos n i j t).ne'
    simp only [Complex.ofReal_mul]
    field_simp [hr, spinBiNormalization_complex_ne_zero (n i) (n j) (t i, t j)]
  · simp only [if_neg h, mul_zero, zero_mul]

/-- Every embedded physical highest-spin interaction has the exact product-weight diagonal similarity. -/
theorem highestSpinProjection_tensorLocal_diagonalSimilarity (n : ι → ℕ) (i j : ι) (hij : i ≠ j) :
    spinPairLocalMatrix n i j (highestSpinProjectionMatrix (n i) (n j)) =
      spinManyDiagonal n * spinPairLocalMatrix n i j (highestSpinRationalCoordinates (n i) (n j)) *
        spinManyDiagonalInverse n := by
  rw [spinPairLocalMatrix_diagonalSimilarity n i j hij, ← highestSpinProjection_diagonalSimilarity]

end Foundations.Spin
