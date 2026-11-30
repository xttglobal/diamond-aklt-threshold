/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.PolynomialBasis
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Normalized Hilbert coordinates on homogeneous polynomials

The physical basis vector e_k represents
√(n choose k) x^(n−k)y^k. The transported Hilbert metric therefore gives
ordinary monomials squared norm 1/(n choose k). This fixes the metric;
its invariance under the SU(2) action is proved separately.
-/

noncomputable section
open Module WithLp
namespace Foundations.Spin

/-- Positive binomial normalization on every admissible index. -/
def spinNormalization (n : ℕ) (k : Fin (n + 1)) : ℝ := Real.sqrt (n.choose k.val)

theorem spinNormalization_pos (n : ℕ) (k : Fin (n + 1)) : 0 < spinNormalization n k := by
  apply Real.sqrt_pos.2
  exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.isLt)

theorem spinNormalization_sq (n : ℕ) (k : Fin (n + 1)) :
    spinNormalization n k ^ 2 = n.choose k.val := Real.sq_sqrt (Nat.cast_nonneg _)

/-- The polynomial basis with the physical positive square-root normalization. -/
def polySpinNormalizedBasis (n : ℕ) : Basis (Fin (n + 1)) ℂ (PolySpin n) :=
  (polySpinMonomialBasis n).unitsSMul fun k =>
    Units.mk0 (spinNormalization n k : ℂ) (Complex.ofReal_ne_zero.mpr (spinNormalization_pos n k).ne')

/-- Explicit normalized coefficient coordinates on the full homogeneous submodule. -/
def polySpinCoordinates (n : ℕ) : PolySpin n ≃ₗ[ℂ] SpinSpace n :=
  (polySpinNormalizedBasis n).equivFun.trans (WithLp.linearEquiv 2 ℂ (Fin (n + 1) → ℂ)).symm

instance polySpinNormed (n : ℕ) : NormedAddCommGroup (PolySpin n) :=
  NormedAddCommGroup.induced _ _ (polySpinCoordinates n) (polySpinCoordinates n).injective

instance polySpinInner (n : ℕ) : InnerProductSpace ℂ (PolySpin n) :=
  InnerProductSpace.induced (polySpinCoordinates n)

/-- The normalized polynomial realization is a linear isometry equivalence. -/
def polynomialModel (n : ℕ) : SpinSpace n ≃ₗᵢ[ℂ] PolySpin n :=
  ({ toLinearEquiv := polySpinCoordinates n, norm_map' := fun _ => rfl } :
    PolySpin n ≃ₗᵢ[ℂ] SpinSpace n).symm

/-- Transport of the constructed polynomial group action to physical coordinates. -/
def spinRep (n : ℕ) : Representation ℂ SU2 (SpinSpace n) where
  toFun g := (polySpinCoordinates n).toLinearMap ∘ₗ polySpinRep n g ∘ₗ
    (polySpinCoordinates n).symm.toLinearMap
  map_one' := by ext v i; simp
  map_mul' g h := by ext v i; simp

/-- The polynomial model intertwines the covariant SU(2) action. -/
theorem polynomialModel_intertwines (n : ℕ) (g : SU2) (v : SpinSpace n) :
    polynomialModel n (spinRep n g v) = polySpinRep n g (polynomialModel n v) := by
  change (polySpinCoordinates n).symm ((polySpinCoordinates n)
    (polySpinRep n g ((polySpinCoordinates n).symm v))) = _
  exact (polySpinCoordinates n).symm_apply_apply _

/-- The physical coordinate basis maps to the normalized monomial basis. -/
theorem polynomialModel_single (n : ℕ) (k : Fin (n + 1)) :
    polynomialModel n (EuclideanSpace.single k 1) = polySpinNormalizedBasis n k := by
  apply (polySpinCoordinates n).injective
  change (polySpinCoordinates n) ((polySpinCoordinates n).symm (EuclideanSpace.single k 1)) = _
  rw [LinearEquiv.apply_symm_apply]
  ext i
  simp [polySpinCoordinates, Finsupp.single_apply, eq_comm]

/-- The explicit polynomial formula fixing the physical basis and its phase. -/
theorem polynomialModel_single_coe (n : ℕ) (k : Fin (n + 1)) :
    (polynomialModel n (EuclideanSpace.single k 1) : MvPolynomial (Fin 2) ℂ) =
      (spinNormalization n k : ℂ) •
        (MvPolynomial.X 0 ^ (n - k.val) * MvPolynomial.X 1 ^ k.val) := by
  rw [polynomialModel_single]
  simp only [polySpinNormalizedBasis, Basis.unitsSMul_apply, Units.smul_def,
    Units.val_mk0, Submodule.coe_smul, polySpinMonomialBasis_coe]
  rw [spinExponent, MvPolynomial.monomial_add_single, ← MvPolynomial.X_pow_eq_monomial]

/-- The normalized polynomial basis is orthonormal for the constructed Hilbert metric. -/
theorem polySpinNormalizedBasis_orthonormal (n : ℕ) : Orthonormal ℂ (polySpinNormalizedBasis n) := by
  have hh := (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).orthonormal
  have hm := hh.comp_linearIsometry (polynomialModel n).toLinearIsometry
  change Orthonormal ℂ (fun k => polynomialModel n ((EuclideanSpace.basisFun (Fin (n + 1)) ℂ) k)) at hm
  simpa only [EuclideanSpace.basisFun_apply, polynomialModel_single] using hm

/-- Ordinary monomials have squared norm exactly the reciprocal binomial weight. -/
theorem polySpinMonomial_norm_sq (n : ℕ) (k : Fin (n + 1)) :
    ‖polySpinMonomialBasis n k‖ ^ 2 = (n.choose k.val : ℝ)⁻¹ := by
  have hh := (polySpinNormalizedBasis_orthonormal n).norm_eq_one k
  have hn := spinNormalization_pos n k
  have hc : (n.choose k.val : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ k.isLt)).ne'
  have hs : spinNormalization n k * ‖polySpinMonomialBasis n k‖ = 1 := by
    simpa [polySpinNormalizedBasis, Basis.unitsSMul_apply, Units.smul_def, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn] using hh
  apply mul_left_cancel₀ hc
  rw [mul_inv_cancel₀ hc, ← spinNormalization_sq n k, ← mul_pow, hs, one_pow]

/-- Normalized coordinate completeness gives completeness of the polynomial Hilbert space. -/
instance polySpinComplete (n : ℕ) : CompleteSpace (PolySpin n) := FiniteDimensional.complete ℂ _

end Foundations.Spin
