/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.ManyPolynomial
import Mathlib.Tactic

/-! Exact full-space cancellation of the two ordinary-monomial columns
of a bracket. Degrees may vary by site, so the lemma can be reused after
removing graph bracket factors. The physical projector is unchanged. -/
noncomputable section
namespace AKLT
open Matrix Foundations.Spin
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Highest-spin columns divided by the full physical monomial scale agree
when their pair charges and every spectator coordinate agree. -/
theorem highestSpinLocal_inverse_scale_columns (d : V → ℕ) (i j : V) (distinct : i ≠ j)
    (t₁ t₂ : SpinConfiguration d)
    (spectators : ∀ k, k ≠ i → k ≠ j → t₁ k = t₂ k)
    (charge : (t₁ i).val + (t₁ j).val = (t₂ i).val + (t₂ j).val)
    (s : SpinConfiguration d) :
    spinPairLocalMatrix d i j (highestSpinProjectionMatrix (d i) (d j)) s t₁ /
        (spinConfigurationScale d t₁ : ℂ) =
      spinPairLocalMatrix d i j (highestSpinProjectionMatrix (d i) (d j)) s t₂ /
        (spinConfigurationScale d t₂ : ℂ) := by
  classical
  have support : (∀ k, k ≠ i → k ≠ j → s k = t₁ k) ↔
      (∀ k, k ≠ i → k ≠ j → s k = t₂ k) := by
    constructor
    · intro h k hi hj
      rw [← spectators k hi hj]
      exact h k hi hj
    · intro h k hi hj
      rw [spectators k hi hj]
      exact h k hi hj
  have cancel (a b c q : ℂ) (hb : b ≠ 0) : (a * b / q) / (b * c) = a / q / c := by
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    calc
      a * b * q⁻¹ * (c⁻¹ * b⁻¹) = a * (b * b⁻¹) * q⁻¹ * c⁻¹ := by ring
      _ = a * q⁻¹ * c⁻¹ := by rw [mul_inv_cancel₀ hb]; ring
  unfold spinPairLocalMatrix
  by_cases outside : ∀ k, k ≠ i → k ≠ j → s k = t₁ k
  · simp only [if_pos outside, if_pos (support.mp outside), highestSpinProjection_matrix_scale]
    by_cases pairCharge : (s i).val + (s j).val = (t₁ i).val + (t₁ j).val
    · have pairCharge₂ : (s i).val + (s j).val = (t₂ i).val + (t₂ j).val :=
        pairCharge.trans charge
      simp only [if_pos pairCharge, if_pos pairCharge₂]
      rw [spinConfigurationScale_pair d i j distinct t₁,
        spinConfigurationScale_pair d i j distinct t₂]
      simp only [Complex.ofReal_mul]
      rw [cancel _ _ _ _ (by exact_mod_cast (spinBiNormalization_pos (d i) (d j) (t₁ i, t₁ j)).ne'),
        cancel _ _ _ _ (by exact_mod_cast (spinBiNormalization_pos (d i) (d j) (t₂ i, t₂ j)).ne'),
        charge, spinSpectatorScale_eq d i j t₁ t₂ spectators]
    · have pairCharge₂ : (s i).val + (s j).val ≠ (t₂ i).val + (t₂ j).val := by
        intro h
        exact pairCharge (h.trans charge.symm)
      simp only [if_neg pairCharge, if_neg pairCharge₂, zero_div]
  · simp only [if_neg outside, if_neg (mt support.mpr outside), zero_div]

/-- The physical vector corresponding to a difference of two ordinary
monomials with a common highest-spin image lies in the local kernel. -/
theorem highestSpinLocal_monomial_difference_kernel (d : V → ℕ) (i j : V)
    (distinct : i ≠ j) (t₁ t₂ : SpinConfiguration d)
    (spectators : ∀ k, k ≠ i → k ≠ j → t₁ k = t₂ k)
    (charge : (t₁ i).val + (t₁ j).val = (t₂ i).val + (t₂ j).val) :
    spinPairLocalMatrix d i j (highestSpinProjectionMatrix (d i) (d j)) *ᵥ
      ((spinConfigurationScale d t₁ : ℂ)⁻¹ • Pi.single t₁ (1 : ℂ) -
       (spinConfigurationScale d t₂ : ℂ)⁻¹ • Pi.single t₂ (1 : ℂ)) = 0 := by
  classical
  ext s
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_single_one,
    Matrix.col_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have h := highestSpinLocal_inverse_scale_columns d i j distinct t₁ t₂ spectators charge s
  simpa only [div_eq_mul_inv, mul_comm, sub_eq_zero] using h

end AKLT
