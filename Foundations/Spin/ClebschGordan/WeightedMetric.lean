/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.CheckerMatrix
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Weighted Hermitian positivity of the rational matrix

The matrix WR is Hermitian positive semidefinite,
and R is self-adjoint for W. The positive invertible diagonal gives
exact equality of physical and weighted coordinate quadratic forms.
-/

noncomputable section
open scoped Matrix ComplexOrder
namespace Foundations.Spin

/-- Exact invertible positive diagonal coordinate change. -/
def highestSpinDiagonalUnit (n m : ℕ) :
    (Matrix (Fin (n + 1) × Fin (m + 1)) (Fin (n + 1) × Fin (m + 1)) ℂ)ˣ where
  val := highestSpinDiagonal n m
  inv := highestSpinDiagonalInverse n m
  val_inv := highestSpinDiagonal_mul_inverse n m
  inv_val := highestSpinDiagonal_inverse_mul n m

/-- The physical coordinate change is a matrix unit. -/
theorem highestSpinDiagonal_isUnit (n m : ℕ) : IsUnit (highestSpinDiagonal n m) :=
  ⟨highestSpinDiagonalUnit n m, rfl⟩

/-- The homogeneous multiplication matrix in physical orthonormal coordinates. -/
def spinPairMultiplyMatrix (n m : ℕ) :
    Matrix (Fin (n + m + 1)) (Fin (n + 1) × Fin (m + 1)) ℂ :=
  LinearMap.toMatrix (spinPairBasis n m).toBasis
    (EuclideanSpace.basisFun (Fin (n + m + 1)) ℂ).toBasis (spinPairMultiply n m)

/-- The physical highest-spin matrix is the Gram matrix of homogeneous multiplication. -/
theorem highestSpinProjectionMatrix_gram (n m : ℕ) :
    highestSpinProjectionMatrix n m = (spinPairMultiplyMatrix n m).conjTranspose * spinPairMultiplyMatrix n m := by
  have hm : (highestSpinProjection n m).toLinearMap =
      (spinPairMultiply n m).adjoint.comp (spinPairMultiply n m) := by
    apply LinearMap.ext
    intro v
    exact highestSpinProjection_multiply_adjoint n m v
  rw [highestSpinProjectionMatrix, hm,
    LinearMap.toMatrix_comp (spinPairBasis n m).toBasis
      (EuclideanSpace.basisFun (Fin (n + m + 1)) ℂ).toBasis (spinPairBasis n m).toBasis,
    LinearMap.toMatrix_adjoint (spinPairBasis n m) (EuclideanSpace.basisFun (Fin (n + m + 1)) ℂ)]
  rfl

/-- The physical matrix is positive semidefinite, as the matrix of an orthogonal projection. -/
theorem highestSpinProjectionMatrix_posSemidef (n m : ℕ) : (highestSpinProjectionMatrix n m).PosSemidef := by
  rw [highestSpinProjectionMatrix_gram]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Exact weighted congruence between the rational and physical projection matrices. -/
theorem highestSpinMetric_mul_rational (n m : ℕ) :
    highestSpinMetric n m * highestSpinRationalCoordinates n m =
      (highestSpinDiagonal n m).conjTranspose * highestSpinProjectionMatrix n m * highestSpinDiagonal n m := by
  rw [highestSpinMetric_eq_diagonal, highestSpinProjection_diagonalSimilarity]
  simp only [mul_assoc, highestSpinDiagonal_inverse_mul, mul_one]

/-- Positivity is equivalent under the invertible physical coordinate change. -/
theorem highestSpinDiagonal_posSemidef_iff (n m : ℕ)
    (A : Matrix (Fin (n + 1) × Fin (m + 1)) (Fin (n + 1) × Fin (m + 1)) ℂ) :
    ((highestSpinDiagonal n m).conjTranspose * A * highestSpinDiagonal n m).PosSemidef ↔ A.PosSemidef :=
  Matrix.IsUnit.posSemidef_star_left_conjugate_iff (highestSpinDiagonal_isUnit n m)

/-- Physical positivity is exactly weighted positivity in binomial-scaled coordinates. -/
theorem highestSpinProjection_weightedPositivity_iff (n m : ℕ) :
    (highestSpinMetric n m * highestSpinRationalCoordinates n m).PosSemidef ↔
      (highestSpinProjectionMatrix n m).PosSemidef := by
  rw [highestSpinMetric_mul_rational]
  exact highestSpinDiagonal_posSemidef_iff n m _

/-- The rational operator is positive for the weighted metric. -/
theorem highestSpinRationalCoordinates_weighted_posSemidef (n m : ℕ) :
    (highestSpinMetric n m * highestSpinRationalCoordinates n m).PosSemidef :=
  (highestSpinProjection_weightedPositivity_iff n m).mpr (highestSpinProjectionMatrix_posSemidef n m)

/-- The metric matrix is Hermitian in physical complex coordinates. -/
theorem highestSpinMetric_isHermitian (n m : ℕ) : (highestSpinMetric n m).IsHermitian := by
  rw [highestSpinMetric_eq_diagonal]
  exact Matrix.isHermitian_conjTranspose_mul_self _

/-- WR is Hermitian, with the exact binomial weighting. -/
theorem highestSpinRationalCoordinates_weighted_isHermitian (n m : ℕ) :
    (highestSpinMetric n m * highestSpinRationalCoordinates n m).IsHermitian :=
  (highestSpinRationalCoordinates_weighted_posSemidef n m).isHermitian

/-- The rational operator is self-adjoint for W: R†W=WR. -/
theorem highestSpinRationalCoordinates_weighted_adjoint (n m : ℕ) :
    (highestSpinRationalCoordinates n m).conjTranspose * highestSpinMetric n m =
      highestSpinMetric n m * highestSpinRationalCoordinates n m := by
  have hh := (highestSpinRationalCoordinates_weighted_isHermitian n m).eq
  rw [Matrix.conjTranspose_mul, (highestSpinMetric_isHermitian n m).eq] at hh
  exact hh

/-- Exact equality of physical and weighted quadratic forms on every coordinate vector. -/
theorem highestSpinProjection_weighted_quadratic (n m : ℕ)
    (v : (Fin (n + 1) × Fin (m + 1)) → ℂ) :
    star (highestSpinDiagonal n m *ᵥ v) ⬝ᵥ
      (highestSpinProjectionMatrix n m *ᵥ (highestSpinDiagonal n m *ᵥ v)) =
    star v ⬝ᵥ ((highestSpinMetric n m * highestSpinRationalCoordinates n m) *ᵥ v) := by
  rw [highestSpinMetric_mul_rational]
  simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]

end Foundations.Spin
