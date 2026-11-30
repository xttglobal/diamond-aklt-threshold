/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.Coefficients

/-! # Support, normalization and recurrence of CG coefficients

These identities concern the coefficients of the
constructed physical unitary map, including the guarded endpoints.
-/

noncomputable section
namespace Foundations.Spin

/-- Conjugate linearity in the physical tensor Hilbert space. -/
theorem spinPair_inner_smul_left (n m : ℕ) (x y : SpinPair n m) (c : ℂ) :
    inner ℂ (c • x) y = (starRingEnd ℂ) c * inner ℂ x y := inner_smul_left x y c

/-- Linearity in the physical tensor Hilbert space. -/
theorem spinPair_inner_smul_right (n m : ℕ) (x y : SpinPair n m) (c : ℂ) :
    inner ℂ x (c • y) = c * inner ℂ x y := inner_smul_right x y c

/-- The coefficient vanishes unless the two magnetic weights add correctly. -/
theorem cgCoefficient_support (n m : ℕ) (r : CGIndex n m)
    (k : Fin (cgDegree n m r + 1)) (a : Fin (n + 1) × Fin (m + 1))
    (h : a.1.val + a.2.val ≠ k.val + r.val) : cgCoefficient n m r k a = 0 := by
  have hh := (pairJz n m).adjoint_inner_left
    (cgPhysicalSummand n m r (EuclideanSpace.single k 1)) (spinPairBasis n m a)
  rw [pairJz_adjoint, pairJz_basis, cgPhysicalSummand_weight,
    spinPair_inner_smul_left n m, spinPair_inner_smul_right n m] at hh
  simp only [map_add, map_sub, map_div₀, map_natCast, map_ofNat] at hh
  have hd : (cgDegree n m r : ℂ) = n + m - 2 * r.val := by
    rw [cgDegree, Nat.cast_add, Nat.cast_sub (cgIndex_le_left n m r),
      Nat.cast_sub (cgIndex_le_right n m r)]
    ring
  have hne : ((n : ℂ) / 2 - a.1.val) + ((m : ℂ) / 2 - a.2.val) ≠
      (cgDegree n m r : ℂ) / 2 - k.val := by
    intro he
    rw [hd] at he
    have he' : ((a.1.val + a.2.val : ℕ) : ℂ) = ((k.val + r.val : ℕ) : ℂ) := by
      push_cast
      linear_combination -he
    exact h (by exact_mod_cast he')
  by_contra hc
  exact hne (mul_right_cancel₀ hc hh)

/-- Squared weights of every normalized CG column sum to one. -/
theorem cgCoefficient_normalized (n m : ℕ) (r : CGIndex n m)
    (k : Fin (cgDegree n m r + 1)) :
    (∑ a : Fin (n + 1) × Fin (m + 1), ‖cgCoefficient n m r k a‖ ^ 2) = 1 := by
  simp only [cgCoefficient]
  rw [(spinPairBasis n m).sum_sq_norm_inner_right,
    (cgPhysicalSummand n m r).norm_map]
  simp

/-- Lowering recurrence for the constructed coefficients, with both product-basis boundaries guarded. -/
theorem cgCoefficient_lowering (n m : ℕ) (r : CGIndex n m)
    (k l : Fin (cgDegree n m r + 1)) (h : k.val + 1 = l.val)
    (a : Fin (n + 1) × Fin (m + 1)) :
    (spinLadderCoefficient (cgDegree n m r) k : ℂ) * cgCoefficient n m r l a =
      (∑ i : Fin (n + 1), if i.val + 1 = a.1.val then
        (spinLadderCoefficient n i : ℂ) * cgCoefficient n m r k (i, a.2) else 0) +
      (∑ j : Fin (m + 1), if j.val + 1 = a.2.val then
        (spinLadderCoefficient m j : ℂ) * cgCoefficient n m r k (a.1, j) else 0) := by
  have ha : (pairJminus n m).adjoint = pairJplus n m := by
    rw [← pairJplus_adjoint, ContinuousLinearMap.adjoint_adjoint]
  have hh := (pairJminus n m).adjoint_inner_left
    (cgPhysicalSummand n m r (EuclideanSpace.single k 1)) (spinPairBasis n m a)
  rw [ha, pairJplus_basis, cgPhysicalSummand_lowering n m r k l h,
    spinPair_inner_smul_right n m, inner_add_left, sum_inner, sum_inner] at hh
  have hi (i : Fin (n + 1)) :
      inner ℂ (if i.val + 1 = a.1.val then
        (spinLadderCoefficient n i : ℂ) • spinPairBasis n m (i, a.2) else 0)
        (cgPhysicalSummand n m r (EuclideanSpace.single k 1)) =
      if i.val + 1 = a.1.val then (spinLadderCoefficient n i : ℂ) * cgCoefficient n m r k (i, a.2) else 0 := by
    split_ifs <;> simp only [spinPair_inner_smul_left n m, Complex.conj_ofReal, inner_zero_left, cgCoefficient]
  have hj (j : Fin (m + 1)) :
      inner ℂ (if j.val + 1 = a.2.val then
        (spinLadderCoefficient m j : ℂ) • spinPairBasis n m (a.1, j) else 0)
        (cgPhysicalSummand n m r (EuclideanSpace.single k 1)) =
      if j.val + 1 = a.2.val then (spinLadderCoefficient m j : ℂ) * cgCoefficient n m r k (a.1, j) else 0 := by
    split_ifs <;> simp only [spinPair_inner_smul_left n m, Complex.conj_ofReal, inner_zero_left, cgCoefficient]
  simp only [hi, hj] at hh
  exact hh.symm

end Foundations.Spin
