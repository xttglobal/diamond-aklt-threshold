/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.MultiplicationProjection

/-! # Exact physical binomial matrix of the highest-spin projection

The entries are derived from homogeneous
multiplication and its Hilbert adjoint, whose normalization is proved by
Vandermonde. All denominators are positive on the physical indices.
-/

noncomputable section
namespace Foundations.Spin

/-- The positive natural product-binomial weight of a physical product index. -/
def spinPairWeight (n m : ℕ) (a : Fin (n + 1) × Fin (m + 1)) : ℕ :=
  n.choose a.1.val * m.choose a.2.val

/-- Strict positivity of every physical product-binomial weight. -/
theorem spinPairWeight_pos (n m : ℕ) (a : Fin (n + 1) × Fin (m + 1)) : 0 < spinPairWeight n m a :=
  Nat.mul_pos (Nat.choose_pos (Nat.le_of_lt_succ a.1.isLt)) (Nat.choose_pos (Nat.le_of_lt_succ a.2.isLt))

/-- Strict positivity of the denominator for every physical product index. -/
theorem highestSpinDenominator_pos (n m : ℕ) (a : Fin (n + 1) × Fin (m + 1)) :
    0 < (n + m).choose (a.1.val + a.2.val) :=
  Nat.choose_pos (Nat.le_of_lt_succ (spinPairTotalIndex n m a).isLt)

/-- Exact product of normalized coefficients at the same physical magnetic weight. -/
theorem highestSpinWeight_mul (n m : ℕ) (a b : Fin (n + 1) × Fin (m + 1))
    (h : a.1.val + a.2.val = b.1.val + b.2.val) :
    highestSpinWeight n m a * highestSpinWeight n m b =
      Real.sqrt ((spinPairWeight n m a : ℝ) * (spinPairWeight n m b : ℝ)) /
        (n + m).choose (b.1.val + b.2.val) := by
  rw [highestSpinWeight_sqrt, highestSpinWeight_sqrt, h, div_mul_div_comm]
  rw [← pow_two, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [spinPairWeight, Nat.cast_mul]
  congr 1
  exact (Real.sqrt_mul (by positivity) _).symm

/-- The matrix of the physical highest-spin orthogonal projection. -/
def highestSpinProjectionMatrix (n m : ℕ) :
    Matrix (Fin (n + 1) × Fin (m + 1)) (Fin (n + 1) × Fin (m + 1)) ℂ :=
  LinearMap.toMatrix (spinPairBasis n m).toBasis (spinPairBasis n m).toBasis
    (highestSpinProjection n m).toLinearMap

/-- Exact physical projection matrix, with all weight and denominator conditions explicit. -/
theorem highestSpinProjection_matrix (n m : ℕ) (a b : Fin (n + 1) × Fin (m + 1)) :
    highestSpinProjectionMatrix n m a b =
      if a.1.val + a.2.val = b.1.val + b.2.val then
        (Real.sqrt ((spinPairWeight n m a : ℝ) * (spinPairWeight n m b : ℝ)) : ℂ) /
          ((n + m).choose (b.1.val + b.2.val) : ℂ) else 0 := by
  rw [highestSpinProjectionMatrix, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  change (spinPairBasis n m).repr (highestSpinProjection n m (spinPairBasis n m b)) a = _
  rw [OrthonormalBasis.repr_apply_apply, highestSpinProjection_inner_weight]
  by_cases h : a.1.val + a.2.val = b.1.val + b.2.val
  · have he : spinPairTotalIndex n m a = spinPairTotalIndex n m b := Fin.ext h
    rw [if_pos he, if_pos h, ← Complex.ofReal_mul, highestSpinWeight_mul n m a b h,
      Complex.ofReal_div, Complex.ofReal_natCast]
  · have he : spinPairTotalIndex n m a ≠ spinPairTotalIndex n m b := by
      intro he
      exact h (congrArg Fin.val he)
    rw [if_neg he, if_neg h]

/-- The required spin-2 interaction is the n=m=4 physical projector. -/
def spinTwoInteractionMatrix := highestSpinProjectionMatrix 4 4

/-- The required spin-1 interaction is the n=m=2 physical projector. -/
def spinOneInteractionMatrix := highestSpinProjectionMatrix 2 2

end Foundations.Spin
