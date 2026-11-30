/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.FiniteTensorProduct
import Foundations.Spin.ClebschGordan.WeightedMetric

/-! # Product binomial weights for finite physical spin tensors

The many-site binomial weight is exactly the
product of the site binomial weights. Its positive coordinate scale
factors into any two chosen sites and the remaining spectator sites.
-/

noncomputable section
namespace Foundations.Spin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact many-site binomial weight. -/
def spinConfigurationWeight (n : ι → ℕ) (s : SpinConfiguration n) : ℕ :=
  ∏ i, (n i).choose (s i).val

/-- Positive physical coordinate scale for the binomial-scaled many-site basis. -/
def spinConfigurationScale (n : ι → ℕ) (s : SpinConfiguration n) : ℝ :=
  ∏ i, spinNormalization (n i) (s i)

/-- Every many-site coordinate scale is positive, including the empty product. -/
theorem spinConfigurationScale_pos (n : ι → ℕ) (s : SpinConfiguration n) :
    0 < spinConfigurationScale n s :=
  Finset.prod_pos fun i _ => spinNormalization_pos (n i) (s i)

/-- The physical many-site scale squares to the exact product binomial weight. -/
theorem spinConfigurationScale_sq (n : ι → ℕ) (s : SpinConfiguration n) :
    spinConfigurationScale n s ^ 2 = (spinConfigurationWeight n s : ℝ) := by
  simp only [spinConfigurationScale, ← Finset.prod_pow, spinNormalization_sq,
    spinConfigurationWeight, Nat.cast_prod]

/-- The many-site scale is the positive square root of the product binomial weight. -/
theorem spinConfigurationScale_sqrt (n : ι → ℕ) (s : SpinConfiguration n) :
    spinConfigurationScale n s = Real.sqrt (spinConfigurationWeight n s : ℝ) := by
  rw [← spinConfigurationScale_sq, Real.sqrt_sq (spinConfigurationScale_pos n s).le]

/-- The scale contributed by spectator sites outside a chosen pair. -/
def spinSpectatorScale (n : ι → ℕ) (i j : ι) (s : SpinConfiguration n) : ℝ :=
  ∏ k ∈ (Finset.univ.erase i).erase j, spinNormalization (n k) (s k)

/-- Every spectator scale is positive. -/
theorem spinSpectatorScale_pos (n : ι → ℕ) (i j : ι) (s : SpinConfiguration n) :
    0 < spinSpectatorScale n i j s :=
  Finset.prod_pos fun k _ => spinNormalization_pos (n k) (s k)

/-- The exact physical scale factors into the interacting pair and the spectators. -/
theorem spinConfigurationScale_pair (n : ι → ℕ) (i j : ι) (hij : i ≠ j) (s : SpinConfiguration n) :
    spinConfigurationScale n s =
      spinBiNormalization (n i) (n j) (s i, s j) * spinSpectatorScale n i j s := by
  have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
  have hj : j ∈ (Finset.univ : Finset ι).erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [spinConfigurationScale, ← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hj]
  simp only [spinBiNormalization, spinSpectatorScale]
  ring

/-- Identical spectator coordinates have identical spectator scales. -/
theorem spinSpectatorScale_eq (n : ι → ℕ) (i j : ι) (s t : SpinConfiguration n)
    (h : ∀ k, k ≠ i → k ≠ j → s k = t k) : spinSpectatorScale n i j s = spinSpectatorScale n i j t := by
  apply Finset.prod_congr rfl
  intro k hk
  have hk' := Finset.mem_erase.mp hk
  have hk'' := Finset.mem_erase.mp hk'.2
  rw [h k hk''.1 hk'.1]

end Foundations.Spin
