/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondStars
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Finite conditional Gibbs integrals, with a common homogeneous bias,
consist of all internal edge factors and factors from fixed exterior spins.
The integrals depend continuously on the bias and on all exterior spins. -/
namespace AKLT.DiamondGibbs
open MeasureTheory DiamondStars
open scoped InnerProductSpace
noncomputable section

def denominator (δ : ℝ) (s : Spin) : ℝ :=
  ((1 + s.val 2)*Real.exp (-δ) + (1 - s.val 2)*Real.exp δ)/2

theorem denominator_pos (δ : ℝ) (s : Spin) : 0 < denominator δ s := by
  have h := PiLp.norm_apply_le s.val (2 : Fin 3)
  have hn := mem_sphere_zero_iff_norm.mp s.property
  rw [hn, Real.norm_eq_abs, abs_le] at h
  unfold denominator
  by_cases e : s.val 2 = -1
  · simp [e, Real.exp_pos]
  · have hp := mul_pos (show 0 < 1+s.val 2 by rcases h with ⟨h,_⟩; grind) (Real.exp_pos (-δ))
    have hq := mul_nonneg (sub_nonneg.mpr h.2) (Real.exp_pos δ).le
    linarith

def bias (M : ℕ) (δ : ℝ) (s : Spin) := (denominator δ s ^ (4*M+2))⁻¹

theorem bias_pos (M : ℕ) (δ : ℝ) (s : Spin) : 0 < bias M δ s :=
  inv_pos.mpr (pow_pos (denominator_pos ..) _)

theorem bias_continuous (M : ℕ) : Continuous (fun q : ℝ × Spin => bias M q.1 q.2) := by
  unfold bias
  have hc : Continuous (fun q : ℝ × Spin => denominator q.1 q.2) := by
    unfold denominator
    fun_prop
  exact (hc.pow (4*M+2)).inv₀ (fun q => (pow_pos (denominator_pos q.1 q.2) _).ne')

@[simp] theorem bias_zero (M : ℕ) (s : Spin) : bias M 0 s = 1 := by
  simp [bias, denominator]

variable {V : Type*} [Fintype V] {d : ℕ}

def weight (E : Finset (V × V)) (F : Finset (V × Fin d)) (M : ℕ) (δ : ℝ)
    (pins : Fin d → Spin) (s : V → Spin) : ℝ :=
  (∏ e ∈ E, kernel (s e.1) (s e.2)^M) * (∏ e ∈ F, kernel (pins e.2) (s e.1)^M) *
    ∏ x, bias M δ (s x)

def integral (E : Finset (V × V)) (F : Finset (V × Fin d)) (M : ℕ)
    (f : C((Fin d → Spin) × (V → Spin), ℝ)) (δ : ℝ) (pins : Fin d → Spin) : ℝ :=
  ∫ s, f (pins,s) * weight E F M δ pins s ∂Measure.pi (fun _ : V => area)

private theorem weight_continuous (E : Finset (V × V)) (F : Finset (V × Fin d)) (M : ℕ) :
    Continuous fun q : (ℝ × (Fin d → Spin)) × (V → Spin) =>
      weight E F M q.1.1 q.1.2 q.2 := by
  have hb (x : V) : Continuous (fun q : (ℝ × (Fin d → Spin)) × (V → Spin) =>
      bias M q.1.1 (q.2 x)) := (bias_continuous M).comp
        (continuous_fst.fst.prodMk ((continuous_apply x).comp continuous_snd))
  unfold weight kernel
  fun_prop

theorem integral_continuous (E : Finset (V × V)) (F : Finset (V × Fin d)) (M : ℕ)
    (f : C((Fin d → Spin) × (V → Spin), ℝ)) :
    Continuous fun p : ℝ × (Fin d → Spin) => integral E F M f p.1 p.2 := by
  have h := (f.continuous.comp (show Continuous (fun q : (ℝ × (Fin d → Spin)) × (V → Spin) =>
    (q.1.2,q.2)) by fun_prop)).mul (weight_continuous E F M)
  simpa only [integral, Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := Measure.pi (fun _ : V => area)) h isCompact_univ

private theorem aligned (pins : Fin d → Spin) : ∃ t : Spin, ∀ i, 0 < kernel (pins i) t := by
  by_contra! h
  have he (s : Spin) : ∏ i, kernel (pins i) s = 0 := by
    obtain ⟨i,hi⟩ := h s
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hi.antisymm (kernel_nonneg ..))
  have hp := star_pos d 1 pins
  simp [DiamondStars.star, he] at hp

theorem normalizer_pos (E : Finset (V × V)) (F : Finset (V × Fin d))
    (M : ℕ) (δ : ℝ) (pins : Fin d → Spin) : 0 < integral E F M 1 δ pins := by
  obtain ⟨t,ht⟩ := aligned pins
  have hn := mem_sphere_zero_iff_norm.mp t.property
  have hk : kernel t t = 1 := by simp [kernel, real_inner_self_eq_norm_sq, hn]
  have hc := (weight_continuous E F M).comp (continuous_const.prodMk continuous_id :
    Continuous (fun s : V → Spin => ((δ,pins),s)))
  letI : (Measure.pi (fun _ : V => area)).IsOpenPosMeasure :=
    Measure.pi.isOpenPosMeasure (fun _ : V => area)
  simp only [integral, ContinuousMap.one_apply, one_mul]
  refine integral_pos_of_integrable_nonneg_nonzero hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_ (x := fun _ => t) ?_
  · intro s
    exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => pow_nonneg (kernel_nonneg ..) _)
      (Finset.prod_nonneg fun _ _ => pow_nonneg (kernel_nonneg ..) _))
      (Finset.prod_nonneg fun _ _ => (bias_pos ..).le)
  · exact (mul_pos (mul_pos (Finset.prod_pos fun _ _ => pow_pos (by rw [hk]; norm_num) _)
      (Finset.prod_pos fun e _ => pow_pos (ht e.2) _)) (Finset.prod_pos fun _ _ => bias_pos ..)).ne'

def conditional (E : Finset (V × V)) (F : Finset (V × Fin d)) (M : ℕ)
    (f : C((Fin d → Spin) × (V → Spin), ℝ)) (δ : ℝ) (pins : Fin d → Spin) :=
  integral E F M f δ pins / integral E F M 1 δ pins

theorem conditional_continuous (E : Finset (V × V)) (F : Finset (V × Fin d)) (M : ℕ)
    (f : C((Fin d → Spin) × (V → Spin), ℝ)) :
    Continuous fun p : ℝ × (Fin d → Spin) => conditional E F M f p.1 p.2 :=
  (integral_continuous E F M f).div (integral_continuous E F M 1)
    (fun p => (normalizer_pos E F M p.1 p.2).ne')

end
end AKLT.DiamondGibbs
