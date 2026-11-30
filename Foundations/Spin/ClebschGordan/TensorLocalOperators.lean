/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.TensorLocalSimilarity

/-! # Tensor-local operators and binomial-scaled coordinates

Local pair matrices act on the finite
Hilbert tensor product, fixing each spectator basis coordinate. The
binomial-scaled many-site basis is the tensor product of the site bases.
-/

noncomputable section
open Module
open scoped TensorProduct
namespace Foundations.Spin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The physical many-site basis consists of the elementary tensors. -/
theorem spinManyBasis_tprod (n : ι → ℕ) (s : SpinConfiguration n) :
    spinManyBasis n s = PiTensorProduct.tprod ℂ (fun i => EuclideanSpace.single (s i) 1) := by
  change (Basis.piTensorProduct (fun i => (EuclideanSpace.basisFun (Fin (n i + 1)) ℂ).toBasis)) s = _
  simpa only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using
    Basis.piTensorProduct_apply (fun i => (EuclideanSpace.basisFun (Fin (n i + 1)) ℂ).toBasis) s

/-- Exact orthonormal coordinates of every elementary physical tensor. -/
theorem spinManyCoordinates_basis (n : ι → ℕ) (s : SpinConfiguration n) :
    spinManyCoordinates n (spinManyBasis n s) = EuclideanSpace.single s 1 := by
  ext t
  change (spinManyBasis n).repr (spinManyBasis n s) t = _
  simp [PiLp.single_apply, Finsupp.single_apply, eq_comm]

/-- The elementary physical tensor basis is orthonormal. -/
theorem spinManyBasis_orthonormal (n : ι → ℕ) : Orthonormal ℂ (spinManyBasis n) := by
  rw [orthonormal_iff_ite]
  intro s t
  change inner ℂ (spinManyCoordinates n (spinManyBasis n s))
    (spinManyCoordinates n (spinManyBasis n t)) = _
  rw [spinManyCoordinates_basis, spinManyCoordinates_basis]
  simp [EuclideanSpace.inner_single_left, PiLp.single_apply]

/-- The linear operator on the finite Hilbert tensor product with the given physical matrix. -/
def spinManyMatrixOperator (n : ι → ℕ) (A : Matrix (SpinConfiguration n) (SpinConfiguration n) ℂ) :
    SpinMany n →ₗ[ℂ] SpinMany n := Matrix.toLin (spinManyBasis n) (spinManyBasis n) A

/-- Exact physical matrix identification for the finite tensor operator. -/
theorem spinManyMatrixOperator_toMatrix (n : ι → ℕ)
    (A : Matrix (SpinConfiguration n) (SpinConfiguration n) ℂ) :
    LinearMap.toMatrix (spinManyBasis n) (spinManyBasis n) (spinManyMatrixOperator n A) = A :=
  LinearMap.toMatrix_toLin _ _ _

/-- The tensor-local extension of a physical two-spin operator. -/
def spinManyLocalOperator (n : ι → ℕ) (i j : ι)
    (A : SpinPair (n i) (n j) →ₗ[ℂ] SpinPair (n i) (n j)) : SpinMany n →ₗ[ℂ] SpinMany n :=
  spinManyMatrixOperator n (spinPairLocalMatrix n i j
    (LinearMap.toMatrix (spinPairBasis (n i) (n j)).toBasis (spinPairBasis (n i) (n j)).toBasis A))

/-- The local operator fixes all spectator coordinates in every elementary physical tensor. -/
theorem spinManyLocalOperator_basis (n : ι → ℕ) (i j : ι)
    (A : SpinPair (n i) (n j) →ₗ[ℂ] SpinPair (n i) (n j)) (s : SpinConfiguration n) :
    spinManyLocalOperator n i j A (spinManyBasis n s) =
      ∑ t : SpinConfiguration n, (if ∀ k, k ≠ i → k ≠ j → t k = s k then
        inner ℂ (spinPairBasis (n i) (n j) (t i, t j)) (A (spinPairBasis (n i) (n j) (s i, s j))) else 0) •
          spinManyBasis n t := by
  rw [spinManyLocalOperator, spinManyMatrixOperator, Matrix.toLin_self]
  apply Finset.sum_congr rfl
  intro t _
  simp only [spinPairLocalMatrix, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.repr_apply_apply]

/-- The binomial-scaled many-site basis is the positive product-weight scaling of physical tensors. -/
def spinManyCheckerBasis (n : ι → ℕ) : Basis (SpinConfiguration n) ℂ (SpinMany n) :=
  (spinManyBasis n).unitsSMul fun s => Units.mk0 (spinConfigurationScale n s : ℂ)
    (by exact_mod_cast (spinConfigurationScale_pos n s).ne')

/-- Exact tensor-product realization of the binomial-scaled basis. -/
theorem spinManyCheckerBasis_tprod (n : ι → ℕ) (s : SpinConfiguration n) :
    spinManyCheckerBasis n s = PiTensorProduct.tprod ℂ
      (fun i => (spinNormalization (n i) (s i) : ℂ) • EuclideanSpace.single (s i) 1) := by
  rw [spinManyCheckerBasis, Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0,
    spinManyBasis_tprod, MultilinearMap.map_smul_univ]
  congr 1
  exact Complex.ofReal_prod _ _

/-- The binomial-scaled basis has exactly the product-binomial physical Gram metric. -/
theorem spinManyCheckerBasis_inner (n : ι → ℕ) (s t : SpinConfiguration n) :
    inner ℂ (spinManyCheckerBasis n s) (spinManyCheckerBasis n t) =
      if s = t then (spinConfigurationWeight n s : ℂ) else 0 := by
  simp only [spinManyCheckerBasis, Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0,
    inner_smul_left, inner_smul_right]
  rw [orthonormal_iff_ite.mp (spinManyBasis_orthonormal n) s t]
  by_cases h : s = t
  · subst t
    have hs : (spinConfigurationScale n s : ℂ) ^ 2 = (spinConfigurationWeight n s : ℂ) := by
      exact_mod_cast spinConfigurationScale_sq n s
    simp [← pow_two, hs]
  · simp [h]

/-- The physical local highest-spin interaction has the product-weight diagonal similarity. -/
theorem spinManyLocalHighest_toMatrix (n : ι → ℕ) (i j : ι) (hij : i ≠ j) :
    LinearMap.toMatrix (spinManyBasis n) (spinManyBasis n)
      (spinManyLocalOperator n i j (highestSpinProjection (n i) (n j)).toLinearMap) =
      spinManyDiagonal n * spinPairLocalMatrix n i j (highestSpinRationalCoordinates (n i) (n j)) *
        spinManyDiagonalInverse n := by
  rw [spinManyLocalOperator, spinManyMatrixOperator_toMatrix]
  exact highestSpinProjection_tensorLocal_diagonalSimilarity n i j hij

end Foundations.Spin
