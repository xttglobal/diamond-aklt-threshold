/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.HighestPhysicalCoefficients

/-! # Physical coefficients from polynomial coefficients

Coefficient extraction in the ordinary
monomial basis and its positive Hilbert normalization identifies every
physical coefficient.
-/

noncomputable section
namespace Foundations.Spin

/-- Product exponents distinguish every admissible monomial index. -/
theorem spinBiExponent_injective (n m : ℕ) : Function.Injective (spinBiExponent n m) := by
  intro a b h
  apply Prod.ext <;> apply Fin.ext
  · simpa using congrArg (fun d => d (0, 1)) h
  · simpa using congrArg (fun d => d (1, 1)) h

/-- The ordinary basis coordinates equal polynomial coefficient extraction. -/
theorem biPolySpinMonomialBasis_repr (n m : ℕ) (p : BiPolySpin n m)
    (k : Fin (n + 1) × Fin (m + 1)) :
    (biPolySpinMonomialBasis n m).repr p k =
      MvPolynomial.coeff (spinBiExponent n m k) p.val := by
  have h : (Finsupp.lapply k).comp (biPolySpinMonomialBasis n m).repr.toLinearMap =
      (MvPolynomial.lcoeff ℂ (spinBiExponent n m k)).comp (BiPolySpin n m).subtype := by
    apply (biPolySpinMonomialBasis n m).ext
    intro j
    simp [biPolySpinMonomialBasis_coe, MvPolynomial.coeff_monomial,
      (spinBiExponent_injective n m).eq_iff, Finsupp.single_apply, eq_comm]
  exact congrArg (fun f : BiPolySpin n m →ₗ[ℂ] ℂ => f p) h

/-- The normalized coordinates divide the ordinary coefficient by its positive scale. -/
theorem biPolySpinCoordinates_coefficient (n m : ℕ) (p : BiPolySpin n m)
    (k : Fin (n + 1) × Fin (m + 1)) :
    biPolySpinCoordinates n m p k =
      (spinBiNormalization n m k : ℂ)⁻¹ * MvPolynomial.coeff (spinBiExponent n m k) p.val := by
  change (biPolySpinNormalizedBasis n m).repr p k = _
  rw [biPolySpinNormalizedBasis, Module.Basis.repr_unitsSMul]
  simp only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul,
    biPolySpinMonomialBasis_repr]

/-- Physical inner products equal normalized polynomial coefficient extraction. -/
theorem spinPair_coefficient_polynomial (n m : ℕ) (v : SpinPair n m)
    (k : Fin (n + 1) × Fin (m + 1)) :
    inner ℂ (spinPairBasis n m k) v =
      (spinBiNormalization n m k : ℂ)⁻¹ *
        MvPolynomial.coeff (spinBiExponent n m k) (biPolyTensorModel n m v).val := by
  rw [← biPolySpinCoordinates_coefficient, ← OrthonormalBasis.repr_apply_apply]
  change (spinPairBasis n m).repr v k =
    biPolySpinCoordinates n m ((biPolySpinCoordinates n m).symm ((spinPairBasis n m).repr v)) k
  rw [LinearEquiv.apply_symm_apply]

end Foundations.Spin
