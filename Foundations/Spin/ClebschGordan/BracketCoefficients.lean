/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.PolarizationCoefficients

/-! # Finite expansion of bracket multiplication on every monomial

Multiplication by the invariant bracket shifts
the four natural exponents explicitly, with the prescribed binomial sign.
-/

noncomputable section
namespace Foundations.Spin

/-- Exact bracket multiplication on an arbitrary ordinary product monomial. -/
theorem spinBracket_mul_raw_expansion (r u v w z : ℕ) :
    spinBracket ^ r * spinBiRawMonomial u v w z =
      ∑ t : Fin (r + 1), ((-1 : ℂ) ^ t.val * (r.choose t.val : ℂ)) •
        spinBiRawMonomial (u + (r - t.val)) (v + t.val) (w + t.val) (z + (r - t.val)) := by
  have hb := spinBracket_highest_expansion 0 0 r
  simp only [pow_zero, mul_one, zero_add] at hb
  rw [hb, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [smul_mul_assoc, biPolySpinMonomialBasis_powers]
  apply congrArg (fun p : MvPolynomial SpinBiVariable ℂ =>
    ((-1 : ℂ) ^ t.val * (r.choose t.val : ℂ)) • p)
  have hr : r - (r - t.val) = t.val := by omega
  simp only [cgHighestIndex, zero_add, hr, spinBiRawMonomial, pow_add]
  ring

/-- Polynomial equality identifying the normalized embedding before finite expansion. -/
theorem cgPolynomialIsometry_single_raw (a b r : ℕ) (k : Fin (a + b + 1)) :
    (cgPolynomialIsometry a b r (EuclideanSpace.single k 1) : MvPolynomial SpinBiVariable ℂ) =
      ((cgHighestNorm a b r : ℂ)⁻¹ * ((a + b).choose a : ℂ)⁻¹) •
        (spinBracket ^ r * (polySpinPolarization a b
          (polynomialModel (a + b) (EuclideanSpace.single k 1)) : MvPolynomial SpinBiVariable ℂ)) := by
  change (cgHighestNorm a b r : ℂ)⁻¹ •
    (spinBracket ^ r * (((a + b).choose a : ℂ)⁻¹ •
      (polySpinPolarization a b (polynomialModel (a + b) (EuclideanSpace.single k 1)) :
        MvPolynomial SpinBiVariable ℂ))) = _
  rw [mul_smul_comm, smul_smul]

/-- Finite binomial expansion of every polynomial CG basis vector. -/
theorem cgPolynomialIsometry_single_expansion (a b r : ℕ) (k : Fin (a + b + 1)) :
    (cgPolynomialIsometry a b r (EuclideanSpace.single k 1) : MvPolynomial SpinBiVariable ℂ) =
      ((cgHighestNorm a b r : ℂ)⁻¹ * ((a + b).choose a : ℂ)⁻¹ *
        (spinNormalization (a + b) k : ℂ)) •
        ∑ p : Fin (a + b - k.val + 1), ∑ q : Fin (k.val + 1), ∑ t : Fin (r + 1),
          if p.val + q.val = a then
            ((((a + b - k.val).choose p.val : ℂ) * (k.val.choose q.val : ℂ)) *
              ((-1 : ℂ) ^ t.val * (r.choose t.val : ℂ))) •
              spinBiRawMonomial (p.val + (r - t.val)) (q.val + t.val)
                (a + b - k.val - p.val + t.val) (k.val - q.val + (r - t.val))
          else 0 := by
  rw [cgPolynomialIsometry_single_raw, polySpinPolarization_single_expansion,
    mul_smul_comm, smul_smul]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : p.val + q.val = a
  · simp only [if_pos h, mul_smul_comm, spinBracket_mul_raw_expansion, Finset.smul_sum, smul_smul]
  · simp only [if_neg h, mul_zero, Finset.sum_const_zero]

end Foundations.Spin
