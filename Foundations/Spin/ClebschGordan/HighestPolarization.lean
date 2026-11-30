/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.Polarization

/-! # Exact highest coefficient of bidegree polarization

Polarizing x^(n+m) gives the positive coefficient
binomial(n+m,n) on x₁^n x₂^m. Its reciprocal fixes the required highest
vector before multiplication by an invariant bracket power.
-/

noncomputable section
namespace Foundations.Spin

/-- The highest ordinary monomial is the pure x power. -/
theorem polySpinMonomialBasis_highest_coe (n : ℕ) :
    (polySpinMonomialBasis n (0 : Fin (n + 1)) : MvPolynomial (Fin 2) ℂ) = MvPolynomial.X 0 ^ n := by
  rw [polySpinMonomialBasis_coe]
  simp [spinExponent, MvPolynomial.X_pow_eq_monomial]

/-- Highest product monomials have the indicated separate degrees. -/
theorem spinBiHighest_bidegree (n m : ℕ) :
    (MvPolynomial.X (0, 0) ^ n * MvPolynomial.X (1, 0) ^ m : MvPolynomial SpinBiVariable ℂ).IsWeightedHomogeneous spinBiWeight (n, m) := by
  simpa [spinBiWeight] using
    ((MvPolynomial.isWeightedHomogeneous_X ℂ spinBiWeight (0, 0)).pow n).mul
      ((MvPolynomial.isWeightedHomogeneous_X ℂ spinBiWeight (1, 0)).pow m)

/-- Exact extraction of the highest term in the binomial expansion. -/
theorem spinBiHighest_component (n m : ℕ) :
    MvPolynomial.weightedHomogeneousComponent spinBiWeight (n, m)
      ((MvPolynomial.X (0, 0) + MvPolynomial.X (1, 0)) ^ (n + m) : MvPolynomial SpinBiVariable ℂ) =
    ((n + m).choose n : ℂ) • (MvPolynomial.X (0, 0) ^ n * MvPolynomial.X (1, 0) ^ m) := by
  rw [add_pow, map_sum]
  have ht (k : ℕ) :
      MvPolynomial.X (0, 0) ^ k * MvPolynomial.X (1, 0) ^ (n + m - k) *
        ((n + m).choose k : MvPolynomial SpinBiVariable ℂ) =
      ((n + m).choose k : ℂ) •
        (MvPolynomial.X (0, 0) ^ k * MvPolynomial.X (1, 0) ^ (n + m - k)) := by
    simp [Algebra.smul_def, mul_comm]
  simp_rw [ht, map_smul, MvPolynomial.weightedHomogeneousComponent_of_mem (spinBiHighest_bidegree _ _)]
  rw [Finset.sum_eq_single n]
  · simp
  · intro k hk hkn
    rw [if_neg (by intro hh; exact hkn (congrArg Prod.fst hh).symm)]
    simp
  · intro hn
    exact (hn (Finset.mem_range.mpr (by omega))).elim

/-- Exact highest-vector image of bidegree polarization. -/
theorem polySpinPolarization_highest_coe (n m : ℕ) :
    (polySpinPolarization n m (polySpinMonomialBasis (n + m) 0) : MvPolynomial SpinBiVariable ℂ) =
      ((n + m).choose n : ℂ) • (MvPolynomial.X (0, 0) ^ n * MvPolynomial.X (1, 0) ^ m) := by
  change MvPolynomial.weightedHomogeneousComponent spinBiWeight (n, m)
    (spinPolarization (polySpinMonomialBasis (n + m) 0 : MvPolynomial (Fin 2) ℂ)) = _
  rw [polySpinMonomialBasis_highest_coe, map_pow, spinPolarization_X, spinBiHighest_component]

/-- Positive normalization denominator for every pair of nonnegative degrees. -/
theorem spinPolarization_denominator_pos (n m : ℕ) : 0 < ((n + m).choose n : ℝ) := by
  exact_mod_cast Nat.choose_pos (Nat.le_add_right n m)

/-- Normalize polarization to send the highest monomial to x₁^n x₂^m. -/
def normalizedSpinPolarization (n m : ℕ) : PolySpin (n + m) →ₗ[ℂ] BiPolySpin n m :=
  (((n + m).choose n : ℂ)⁻¹) • polySpinPolarization n m

theorem normalizedSpinPolarization_highest_coe (n m : ℕ) :
    (normalizedSpinPolarization n m (polySpinMonomialBasis (n + m) 0) : MvPolynomial SpinBiVariable ℂ) =
      MvPolynomial.X (0, 0) ^ n * MvPolynomial.X (1, 0) ^ m := by
  change ((n + m).choose n : ℂ)⁻¹ •
    (polySpinPolarization n m (polySpinMonomialBasis (n + m) 0) : MvPolynomial SpinBiVariable ℂ) = _
  rw [polySpinPolarization_highest_coe, smul_smul, inv_mul_cancel₀, one_smul]
  exact_mod_cast (spinPolarization_denominator_pos n m).ne'

/-- The positive highest normalization preserves SU(2) equivariance. -/
theorem normalizedSpinPolarization_intertwines (n m : ℕ) (g : SU2) (p : PolySpin (n + m)) :
    normalizedSpinPolarization n m (polySpinRep (n + m) g p) =
      biPolySpinRep n m g (normalizedSpinPolarization n m p) := by
  simp only [normalizedSpinPolarization, LinearMap.smul_apply,
    polySpinPolarization_intertwines, map_smul]

end Foundations.Spin
