/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.SymmetricWords

/-! # Normalized symmetric tensor weight vectors

The weight-k vector is the sum of all elementary
tensors with k second-coordinate factors, divided by √(n choose k).
The binomial multiplicity proves its normalization and orthogonality.
-/

noncomputable section
open Module WithLp
open scoped InnerProductSpace
namespace Foundations.Spin

/-- The normalized symmetric weight vector in the tensor power. -/
def symmetricTensor (n : ℕ) (k : Fin (n + 1)) : SpinTensor n :=
  (spinTensorCoordinates n).symm (toLp 2 fun s =>
    if spinWordWeight n s = k.val then (spinNormalization n k : ℂ)⁻¹ else 0)

@[simp] theorem symmetricTensor_coordinates (n : ℕ) (k : Fin (n + 1)) (s : Fin n → Fin 2) :
    spinTensorCoordinates n (symmetricTensor n k) s =
      if spinWordWeight n s = k.val then (spinNormalization n k : ℂ)⁻¹ else 0 := by
  simp [symmetricTensor]

theorem symmetricTensor_inner (n : ℕ) (k l : Fin (n + 1)) :
    inner ℂ (symmetricTensor n k) (symmetricTensor n l) = if k = l then 1 else 0 := by
  classical
  change inner ℂ (spinTensorCoordinates n (symmetricTensor n k))
    (spinTensorCoordinates n (symmetricTensor n l)) = _
  simp only [PiLp.inner_apply, symmetricTensor_coordinates, RCLike.inner_apply]
  by_cases h : k = l
  · subst l
    rw [if_pos rfl]
    have hn : (spinNormalization n k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (spinNormalization_pos n k).ne'
    have hs : (spinNormalization n k : ℂ) ^ 2 = (n.choose k.val : ℂ) := by
      exact_mod_cast spinNormalization_sq n k
    have hsummand (s : Fin n → Fin 2) :
        (if spinWordWeight n s = k.val then (spinNormalization n k : ℂ)⁻¹ else 0) *
          star (if spinWordWeight n s = k.val then (spinNormalization n k : ℂ)⁻¹ else 0) =
        if spinWordWeight n s = k.val then ((spinNormalization n k : ℂ)⁻¹)^2 else 0 := by
      split_ifs <;> simp [pow_two]
    change (∑ s : Fin n → Fin 2,
      (if spinWordWeight n s = k.val then (spinNormalization n k : ℂ)⁻¹ else 0) *
        star (if spinWordWeight n s = k.val then (spinNormalization n k : ℂ)⁻¹ else 0)) = 1
    simp_rw [hsummand]
    rw [← Finset.sum_filter, Finset.sum_const, spinWordWeight_card]
    rw [nsmul_eq_mul]
    change (n.choose k.val : ℂ) * ((spinNormalization n k : ℂ)⁻¹)^2 = 1
    rw [inv_pow, hs]
    exact mul_inv_cancel₀ (hs ▸ pow_ne_zero 2 hn)
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro s _
    by_cases hk : spinWordWeight n s = k.val
    · have hl : spinWordWeight n s ≠ l.val := by
        intro hh
        exact h (Fin.ext (hk.symm.trans hh))
      simp only [if_pos hk, if_neg hl, zero_mul]
    · simp only [if_neg hk, map_zero, mul_zero]

/-- All symmetric weight vectors are orthonormal, including the single empty tensor. -/
theorem symmetricTensor_orthonormal (n : ℕ) : Orthonormal ℂ (symmetricTensor n) :=
  orthonormal_iff_ite.mpr (symmetricTensor_inner n)

end Foundations.Spin
