/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondSphereMoments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Exact moments of each Cartesian height under the normalized spherical
area. These identify the polar variable used in the spin coherent integral. -/
namespace AKLT.DiamondHeight
open MeasureTheory DiamondStars DiamondSphereMoments
noncomputable section

theorem even_moment (j : Fin 3) (r : ℕ) :
    (∫ s : Spin, (s.val j)^(2*r) ∂area) = 1 / (2*(r:ℝ)+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := sphere_moment_erase_pair (n := 2*r) (fun _ => j)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, if_pos rfl, one_mul,
      Finset.sum_const, nsmul_eq_mul, ih] at h
    push_cast at h ⊢
    have hden : (2*(r:ℝ)+1) ≠ 0 := by positivity
    rw [show 2*(r+1) = 2*r+2 by omega]
    field_simp [hden] at h ⊢
    nlinarith

theorem odd_moment (j : Fin 3) (r : ℕ) : (∫ s : Spin, (s.val j)^(2*r+1) ∂area) = 0 := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    sphere_moment_odd (fun _ : Fin (2*r+1) => j) (⟨r,rfl⟩ : Odd (2*r+1))

theorem height_moments (j : Fin 3) (n : ℕ) :
    (∫ s : Spin, (s.val j)^n ∂area) = (1/2:ℝ) * ∫ t : ℝ in -1..1, t^n := by
  rw [integral_pow]
  rcases Nat.even_or_odd n with ⟨r,hr⟩ | ⟨r,hr⟩
  · rw [show n=2*r by omega, even_moment]
    rw [Odd.neg_one_pow (⟨r,rfl⟩ : Odd (2*r+1))]
    push_cast
    ring_nf
  · rw [show n=2*r+1 by omega, odd_moment]
    rw [Even.neg_one_pow (show Even (2*r+1+1) from ⟨r+1,by omega⟩)]
    simp

private theorem coordinate_range (j : Fin 3) (s : Spin) : s.val j ∈ Set.Icc (-1:ℝ) 1 := by
  have h := PiLp.norm_apply_le s.val j
  rwa [mem_sphere_zero_iff_norm.mp s.property,Real.norm_eq_abs,abs_le] at h

private theorem integrable_height (j : Fin 3) (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun s : Spin => f (s.val j)) area :=
  (hf.comp (by fun_prop : Continuous (fun s : Spin => s.val j))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem height_polynomials (j : Fin 3) (p : Polynomial ℝ) :
    (∫ s : Spin, p.eval (s.val j) ∂area) = (1/2:ℝ) * ∫ x : ℝ in -1..1, p.eval x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    rw [integral_add (integrable_height j _ p.continuous) (integrable_height j _ q.continuous),
        intervalIntegral.integral_add (p.continuous.intervalIntegrable ..) (q.continuous.intervalIntegrable ..),
        hp,hq,mul_add]
  | monomial n a =>
    simp only [Polynomial.eval_monomial, integral_const_mul, intervalIntegral.integral_const_mul,
      height_moments]
    ring

/-- The radial surface measure integrates every continuous axial
observable as half of Lebesgue measure on [-1,1]. -/
theorem uniform_height (j : Fin 3) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ s : Spin, f (s.val j) ∂area) = (1/2:ℝ) * ∫ x : ℝ in -1..1, f x := by
  let A := ∫ s : Spin, f (s.val j) ∂area
  let B := (1/2:ℝ) * ∫ x : ℝ in -1..1, f x
  change A=B
  by_contra! h
  let ε := |A-B|/3
  have hε : ε > 0 := div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn ε hε
  let P := ∫ s : Spin, p.eval (s.val j) ∂area
  have h1 : |P-A| ≤ ε := by
    have hbound := norm_integral_le_of_norm_le_const (μ := area)
      (f := fun s : Spin => p.eval (s.val j) - f (s.val j)) (C := ε) (Filter.Eventually.of_forall
      fun s : Spin => (hp (s.val j) (coordinate_range j s)).le)
    rw [integral_sub (integrable_height j _ p.continuous) (integrable_height j _ hf)] at hbound
    simpa [P,A] using hbound
  have h2 : |P-B| ≤ ε := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1:ℝ)) (b := 1)
      (f := fun x => p.eval x-f x) (C := ε) (fun x hx => (hp x (by
        have h' := Set.uIoc_subset_uIcc hx
        simpa using h')).le)
    rw [intervalIntegral.integral_sub (p.continuous.intervalIntegrable ..) (hf.intervalIntegrable ..)] at hbound
    change |(∫ s : Spin, p.eval (s.val j) ∂area) - (1/2:ℝ) * _| ≤ ε
    rw [height_polynomials, ← mul_sub, abs_mul]
    norm_num [Real.norm_eq_abs] at hbound ⊢
    linarith
  have htri := abs_sub_le A P B
  rw [abs_sub_comm A P] at htri
  dsimp [ε] at h1 h2 hε
  linarith

end
end AKLT.DiamondHeight
