/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondLogDisk

/-! The surface error is sent to zero at a fixed real source before
taking the source to zero. Cauchy's coefficient bounds control the
remainder uniformly over the torus sizes. -/
namespace AKLT.DiamondPressureCurvature
open Complex Metric Filter
open scoped Topology
noncomputable section

private theorem tail_norm (v : ℕ → ℂ) (B q : ℝ) (hB : 0≤B) (hq : 0≤q) (half : q≤1/2)
    (bound : ∀ n, ‖v n‖≤B*q^n) : ‖∑' n, v (n+3)‖≤2*B*q^3 := by
  have hq' : q<1 := by linarith
  have maj := (summable_geometric_of_lt_one hq hq').mul_left (B*q^3)
  have h (n : ℕ) : ‖v (n+3)‖≤(B*q^3)*q^n := (bound _).trans_eq (by rw [pow_add]; ring)
  have sm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h maj
  refine (norm_tsum_le_tsum_norm sm).trans ((Summable.tsum_le_tsum h sm maj).trans ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one hq hq']
  have hinv : (1-q)⁻¹≤2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  nlinarith only [mul_le_mul_of_nonneg_left hinv (mul_nonneg hB (pow_nonneg hq 3))]

theorem second_bound {R B t : ℝ} (hR : 0<R) (hB : 0≤B) (ht : 0<t) (small : t≤R/2)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 R)) (zero : f 0=0)
    (first : deriv f 0=0) (coeff : ∀ n : ℕ, ‖iteratedDeriv n f 0‖≤n.factorial*B/R^n) :
    (iteratedDeriv 2 f 0).re*t^2/2 ≤ (f (t:ℂ)).re + 2*B*(t/R)^3 := by
  let v (n : ℕ) := ((n.factorial:ℂ)⁻¹*(t:ℂ)^n)*iteratedDeriv n f 0
  have htr : (t:ℂ)∈ball (0:ℂ) R := mem_ball_zero_iff.mpr (by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]; linarith)
  have sum : HasSum v (f (t:ℂ)) := by
    simpa only [sub_zero,smul_eq_mul,v,mul_assoc] using Complex.hasSum_taylorSeries_on_ball hf htr
  have bn (n : ℕ) : ‖v n‖≤B*(t/R)^n := by
    simp only [v,norm_mul,norm_inv,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ht]
    refine (mul_le_mul_of_nonneg_left (coeff n) (by positivity)).trans_eq ?_
    have hn : (n.factorial:ℝ)≠0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [div_pow]
    field_simp [hR.ne',hn] <;> ring
  have tail := tail_norm v B (t/R) hB (div_nonneg ht.le hR.le)
    ((div_le_iff₀ hR).mpr (by linarith)) bn
  have eq := (sum.summable.sum_add_tsum_nat_add 3).trans sum.tsum_eq
  have id : v 0+v 1+v 2=(t:ℂ)^2/2*(iteratedDeriv 2 f 0) := by
    norm_num [v,zero,first,Nat.factorial_succ,div_eq_mul_inv] <;> ring <;> simp
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one,id] at eq
  have re := congrArg Complex.re eq
  have neg := (abs_le.mp ((Complex.abs_re_le_norm _).trans tail)).1
  simp only [Complex.add_re,Complex.mul_re,Complex.div_ofNat_re,Complex.div_ofNat_im,
    ←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,zero_div,zero_mul,sub_zero] at re
  linarith only [re,neg]


end
end AKLT.DiamondPressureCurvature
