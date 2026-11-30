/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.BracketCoefficients

/-! # Exact finite binomial formula for all physical CG coefficients

Every coefficient is extracted from the
polarization and bracket expansion. All summation ranges are finite
natural ranges and every degree and magnetic support guard is explicit.
-/

noncomputable section
namespace Foundations.Spin

/-- Exponent of an arbitrary four-variable monomial. -/
def spinBiRawExponent (u v w z : ℕ) : SpinBiVariable →₀ ℕ :=
  Finsupp.single (0, 0) u + Finsupp.single (0, 1) v +
    Finsupp.single (1, 0) w + Finsupp.single (1, 1) z

/-- The variable product equals its ordinary monomial. -/
theorem spinBiRawMonomial_eq (u v w z : ℕ) :
    spinBiRawMonomial u v w z = MvPolynomial.monomial (spinBiRawExponent u v w z) 1 := by
  simp only [spinBiRawMonomial, spinBiRawExponent, MvPolynomial.monomial_add_single,
    ← MvPolynomial.X_pow_eq_monomial]

/-- In a fixed bidegree, the two lowering indices identify the exact monomial coefficient. -/
theorem spinBiRawMonomial_coefficient (n m u v w z : ℕ) (hn : u + v = n) (hm : w + z = m)
    (i : Fin (n + 1) × Fin (m + 1)) :
    MvPolynomial.coeff (spinBiExponent n m i) (spinBiRawMonomial u v w z) =
      if v = i.1.val ∧ z = i.2.val then 1 else 0 := by
  have he : spinBiRawExponent u v w z = spinBiExponent n m i ↔ v = i.1.val ∧ z = i.2.val := by
    constructor
    · intro h
      constructor
      · simpa [spinBiRawExponent] using congrArg (fun d => d (0, 1)) h
      · simpa [spinBiRawExponent] using congrArg (fun d => d (1, 1)) h
    · rintro ⟨hv, hz⟩
      have hu : u = n - i.1.val := by omega
      have hw : w = m - i.2.val := by omega
      simp only [spinBiRawExponent, spinBiExponent, hu, hw, hv, hz]
  rw [spinBiRawMonomial_eq, MvPolynomial.coeff_monomial]
  simp only [he]

/-- The guarded finite binomial numerator for every physical CG coefficient. -/
def cgFiniteNumerator (a b r : ℕ) (k : Fin (a + b + 1))
    (i : Fin (a + r + 1) × Fin (b + r + 1)) : ℂ :=
  ∑ p : Fin (a + b - k.val + 1), ∑ q : Fin (k.val + 1), ∑ t : Fin (r + 1),
    if p.val + q.val = a ∧ q.val + t.val = i.1.val ∧
        k.val - q.val + (r - t.val) = i.2.val then
      (((a + b - k.val).choose p.val : ℂ) * (k.val.choose q.val : ℂ)) *
        ((-1 : ℂ) ^ t.val * (r.choose t.val : ℂ))
    else 0

/-- Exact finite formula for the coefficients of every constructed physical CG vector. -/
theorem cgTensorIsometry_coefficient_finite (a b r : ℕ) (k : Fin (a + b + 1))
    (i : Fin (a + r + 1) × Fin (b + r + 1)) :
    inner ℂ (spinPairBasis (a + r) (b + r) i)
      (cgTensorIsometry a b r (EuclideanSpace.single k 1)) =
      (spinBiNormalization (a + r) (b + r) i : ℂ)⁻¹ *
        (((cgHighestNorm a b r : ℂ)⁻¹ * ((a + b).choose a : ℂ)⁻¹ *
          (spinNormalization (a + b) k : ℂ)) * cgFiniteNumerator a b r k i) := by
  rw [spinPair_coefficient_polynomial]
  change (spinBiNormalization (a + r) (b + r) i : ℂ)⁻¹ *
    MvPolynomial.coeff (spinBiExponent (a + r) (b + r) i)
      (biPolyTensorModel (a + r) (b + r)
        ((biPolyTensorModel (a + r) (b + r)).symm
          (cgPolynomialIsometry a b r (EuclideanSpace.single k 1)))).val = _
  rw [LinearIsometryEquiv.apply_symm_apply, cgPolynomialIsometry_single_expansion,
    MvPolynomial.coeff_smul]
  congr 1
  change (_ : ℂ) * _ = _ * _
  congr 1
  simp only [cgFiniteNumerator, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : p.val + q.val = a
  · simp only [h, if_true, true_and, MvPolynomial.coeff_smul]
    have hn : p.val + (r - t.val) + (q.val + t.val) = a + r := by have ht := t.isLt; omega
    have hm : a + b - k.val - p.val + t.val + (k.val - q.val + (r - t.val)) = b + r := by
      have ht := t.isLt
      have hk := k.isLt
      have hp := p.isLt
      have hq := q.isLt
      omega
    rw [spinBiRawMonomial_coefficient _ _ _ _ _ _ hn hm]
    split_ifs <;> simp
  · simp [h]

end Foundations.Spin
