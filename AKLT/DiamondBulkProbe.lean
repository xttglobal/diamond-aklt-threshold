/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondTorusNetwork
import AKLT.DiamondLogDisk
import AKLT.DiamondFiniteExpectation
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Moments.Variance

/-! Uniform second cumulant of a bounded site source at strictly positive
bias. The zero-free disk is common to every site array on every torus. -/
namespace AKLT.DiamondBulkProbe
open MeasureTheory ProbabilityTheory DiamondStars DiamondTorusLaw DiamondTorusNetwork Complex Metric Filter
open scoped Topology
noncomputable section

abbrev Coeff := Set.Icc (-1:ℝ) 1
def observable (L : ℕ) (a : Site L → Coeff) (U : C(Spin,ℝ)) (s : Site L → Spin) :=
  ∑ x, (a x).val * U (s x)

def probe (M : ℕ) (δ : ℝ) (U : C(Spin,ℝ)) : C(ℂ × (Coeff × Spin),ℂ) :=
  ⟨fun q => biased M δ q.2.2 * Complex.exp (q.1*((q.2.1.val*U q.2.2:ℝ):ℂ)),by fun_prop⟩

theorem finite_complex (L M : ℕ) (δ : ℝ) (f : (Site L → Spin) → ℂ) :
    (∫ s, f s ∂finiteLaw L M δ) =
      (∫ s, (energy L M δ s:ℂ)*f s ∂DiamondTorusLaw.base L)/(DiamondTorusLaw.Z L M δ:ℂ) := by
  exact DiamondFiniteExpectation.finite_complex L M δ f

theorem mgf_partition (L M : ℕ) (δ : ℝ) (U : C(Spin,ℝ)) (a : Site L → Coeff) (z : ℂ) :
    complexMGF (observable L a U) (finiteLaw L M δ) z =
      integral L M (fun v => ⟨fun s => probe M δ U (z,a v,s),
        (probe M δ U).continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩) /
        (DiamondTorusLaw.Z L M δ:ℂ) := by
  rw [complexMGF,finite_complex]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro s
  simp only [observable,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum,energy,Complex.ofReal_mul,
    Complex.ofReal_prod,Complex.ofReal_pow,ContinuousMap.coe_mk,probe,biased,Finset.prod_mul_distrib]
  ring

theorem disk (M : ℕ) {δ : ℝ} (hδ : 0<δ) (U : C(Spin,ℝ)) :
    ∃ r : ℝ, 0<r ∧ ∀ L (a : Site L → Coeff) z, z∈ball 0 r →
      complexMGF (observable L a U) (finiteLaw L M δ) z ≠ 0 := by
  obtain ⟨η,hη,h⟩ := uniform M hδ
  obtain ⟨r,hr,hw⟩ := Metric.continuousAt_iff.mp (probe M δ U).curry.continuous.continuousAt η hη
  refine ⟨r,hr,?_⟩
  intro L a z hz
  rw [mgf_partition]
  apply div_ne_zero _ (Complex.ofReal_ne_zero.mpr (Z_pos ..).ne')
  apply h
  intro v
  apply (ContinuousMap.dist_lt_iff hη).mpr
  intro s
  have he := (ContinuousMap.dist_lt_iff hη).mp (hw hz) (a v,s)
  simpa [probe,biased] using he

theorem cumulant {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (Y : C(X,ℝ)) {r : ℝ} (hr : 0<r)
    (hn : ∀ z∈ball 0 r, complexMGF Y μ z≠0) {A : ℝ} (hA : 0<A)
    (hu : ∀ z∈ball 0 r, ‖complexMGF Y μ z‖≤Real.exp A) :
    (∫ x, (Y x)^2 ∂μ)-(∫ x, Y x ∂μ)^2 ≤ 4*A/(r/2)^2 := by
  let f := complexMGF Y μ
  have all : integrableExpSet Y μ=Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    exact (Real.continuous_exp.comp (continuous_const.mul Y.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have region (z : ℂ) : z.re∈interior (integrableExpSet Y μ) := by simp [all]
  have d (z : ℂ) := (hasDerivAt_complexMGF (region z)).differentiableAt
  have f0 : f 0=1 := by simp [f,complexMGF]
  obtain ⟨g,h0,hg,_,bound⟩ := DiamondLogDisk.controlled_log hr hA (fun z _ => (d z).differentiableWithinAt) hn f0 hu
  have eq : deriv g =ᶠ[𝓝 0] (fun z => deriv f z/f z) :=
    Filter.mem_of_superset (ball_mem_nhds (0:ℂ) hr) (fun z hz => (hg z hz).deriv)
  have dg : iteratedDeriv 2 g 0=iteratedDeriv 2 f 0-(deriv f 0)^2 := by
    rw [iteratedDeriv_succ,iteratedDeriv_one,eq.deriv_eq,deriv_fun_div,←iteratedDeriv_one,
      ←iteratedDeriv_succ',f0]
    · simp [sq]
    · exact (differentiableOn_complexMGF.deriv (isOpen_interior.preimage Complex.continuous_re)).differentiableAt
        ((isOpen_interior.preimage Complex.continuous_re).mem_nhds (region 0))
    · exact d 0
    · exact f0 ▸ one_ne_zero
  have raw := bound 2
  rw [dg,←iteratedDeriv_one,iteratedDeriv_complexMGF (region 0),iteratedDeriv_complexMGF (region 0)] at raw
  simp only [zero_mul,Complex.exp_zero,mul_one,pow_one,←Complex.ofReal_pow,integral_complex_ofReal,
    ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at raw
  refine (le_abs_self _).trans (raw.trans_eq ?_)
  norm_num [Nat.factorial_succ] <;> ring

theorem volume_variance (M : ℕ) {δ : ℝ} (hδ : 0<δ) (U : C(Spin,ℝ)) :
    ∃ C : ℝ, 0≤C ∧ ∀ L : ℕ, ∀ a : Site L → Coeff,
      let μ := finiteLaw L M δ
      let Y := observable L a U
      (∫ s, Y s^2 ∂μ)-(∫ s, Y s ∂μ)^2 ≤ C*Fintype.card (Site L) := by
  obtain ⟨r,hr,hn⟩ := disk M hδ U
  let B := 1+r*‖U‖
  have hB : 0<B := by dsimp [B]; positivity
  refine ⟨4*B/(r/2)^2,by positivity,?_⟩
  intro L a
  let N : ℝ := Fintype.card (Site L)
  have hN : 0<N := Nat.cast_pos.mpr Fintype.card_pos
  let μ := finiteLaw L M δ
  let Y : C((Site L → Spin),ℝ) := ⟨observable L a U,by unfold observable; fun_prop⟩
  have size (s : Site L → Spin) : |Y s|≤N*‖U‖ := by
    have h (x : Site L) : |(a x).val*U (s x)|≤‖U‖ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr (a x).property)).trans ((U.norm_coe_le_norm (s x)))
    exact (Finset.abs_sum_le_sum_abs _ _).trans (by simpa [N] using Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x))
  have upper (z : ℂ) (hz : z∈ball 0 r) : ‖complexMGF Y μ z‖≤Real.exp (B*N) := by
    apply norm_complexMGF_le_mgf.trans
    have hz' := (Complex.abs_re_le_norm z).trans (mem_ball_zero_iff.mp hz).le
    have bound (s) : z.re*Y s≤B*N := by
      have le := (le_abs_self (z.re*Y s)).trans_eq (abs_mul ..)
      refine le.trans ((mul_le_mul hz' (size s) (abs_nonneg _) hr.le).trans ?_)
      dsimp only [B]
      linarith only [hN]
    have est := integral_mono (μ := (μ : Measure _))
      ((Real.continuous_exp.comp (continuous_const.mul Y.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (integrable_const (Real.exp (B*N))) (fun s => Real.exp_le_exp.mpr (bound s))
    simpa only [mgf,Function.comp_apply,Pi.mul_apply,integral_const,probReal_univ,one_smul] using est
  refine (cumulant (μ : Measure _) Y hr (hn L a) (mul_pos hB hN) upper).trans_eq ?_
  dsimp only [N]
  ring

end
end AKLT.DiamondBulkProbe
