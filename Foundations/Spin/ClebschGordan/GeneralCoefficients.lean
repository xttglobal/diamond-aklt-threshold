/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.HighestRecurrence

/-! # Exact finite formula for the CG coordinates of all summands

Equality transport changes only degree proofs.
The finite binomial formula therefore applies to the coefficients
of every admissible summand of the constructed unitary CG equivalence.
-/

noncomputable section
namespace Foundations.Spin

/-- Degree equality transport leaves the polynomial unchanged. -/
theorem biPolyDegreeCast_coe {n m n' m' : ℕ} (hn : n = n') (hm : m = m')
    (p : BiPolySpin n m) :
    (biPolyDegreeCast hn hm p : MvPolynomial SpinBiVariable ℂ) = p.val := by
  subst n'
  subst m'
  rfl

/-- Product coordinates in the constructive bracket parametrization of a general admissible summand. -/
def cgCoefficientIndex (n m : ℕ) (r : CGIndex n m)
    (i : Fin (n + 1) × Fin (m + 1)) :
    Fin (n - r.val + r.val + 1) × Fin (m - r.val + r.val + 1) :=
  (⟨i.1.val, by have hr := cgIndex_le_left n m r; have hi := i.1.isLt; omega⟩,
   ⟨i.2.val, by have hr := cgIndex_le_right n m r; have hi := i.2.isLt; omega⟩)

/-- Exact finite binomial formula for every coefficient of the unitary CG map. -/
theorem cgCoefficient_finite (n m : ℕ) (r : CGIndex n m)
    (k : Fin (cgDegree n m r + 1)) (i : Fin (n + 1) × Fin (m + 1)) :
    cgCoefficient n m r k i =
      (spinBiNormalization n m i : ℂ)⁻¹ *
        (((cgHighestNorm (n - r.val) (m - r.val) r.val : ℂ)⁻¹ *
          ((cgDegree n m r).choose (n - r.val) : ℂ)⁻¹ *
          (spinNormalization (cgDegree n m r) k : ℂ)) *
          cgFiniteNumerator (n - r.val) (m - r.val) r.val k (cgCoefficientIndex n m r i)) := by
  have h := cgTensorIsometry_coefficient_finite (n - r.val) (m - r.val) r.val k
    (cgCoefficientIndex n m r i)
  rw [spinPair_coefficient_polynomial] at h
  change (_ : ℂ) * MvPolynomial.coeff _
    (biPolyTensorModel _ _ ((biPolyTensorModel _ _).symm
      (cgPolynomialIsometry (n - r.val) (m - r.val) r.val (EuclideanSpace.single k 1)))).val = _ at h
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  rw [cgCoefficient, spinPair_coefficient_polynomial]
  change (_ : ℂ) * MvPolynomial.coeff _
    (biPolyTensorModel n m ((biPolyTensorModel n m).symm (cgSummand n m r (EuclideanSpace.single k 1)))).val = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  change (_ : ℂ) * MvPolynomial.coeff _
    (biPolyDegreeCast (Nat.sub_add_cancel (cgIndex_le_left n m r))
      (Nat.sub_add_cancel (cgIndex_le_right n m r))
      (cgPolynomialIsometry (n - r.val) (m - r.val) r.val (EuclideanSpace.single k 1))).val = _
  rw [biPolyDegreeCast_coe]
  have hn := Nat.sub_add_cancel (cgIndex_le_left n m r)
  have hm := Nat.sub_add_cancel (cgIndex_le_right n m r)
  simpa only [spinBiNormalization, spinNormalization, spinBiExponent, cgCoefficientIndex,
    hn, hm, cgDegree] using h

/-- Every CG coefficient is real in the specified phase convention. -/
theorem cgCoefficient_conj (n m : ℕ) (r : CGIndex n m)
    (k : Fin (cgDegree n m r + 1)) (i : Fin (n + 1) × Fin (m + 1)) :
    starRingEnd ℂ (cgCoefficient n m r k i) = cgCoefficient n m r k i := by
  rw [cgCoefficient_finite]
  simp only [cgFiniteNumerator, map_sum, apply_ite, map_mul, map_inv₀, map_natCast,
    map_pow, map_neg, map_one, map_zero, Complex.conj_ofReal]

end Foundations.Spin
