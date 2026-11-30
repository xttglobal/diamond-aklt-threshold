/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondFiniteBulk
import AKLT.DiamondPeriodizedTest

/-! Fixed-field thermodynamic limits of the two quadratic estimates.
The gradient constant is explicit. The bulk constant is uniform in the
finite support and can depend on the field. -/
namespace AKLT.DiamondWeakTestBounds
open MeasureTheory Filter DiamondStars DiamondGibbsLimit DiamondTorusLaw
open scoped Topology
noncomputable section

theorem periodic_integral (L M : ℕ) (δ : ℝ) (F : C(Config,ℝ)) :
    (∫ s, F s ∂law L M δ)=∫ s, F (periodic L s) ∂finiteLaw L M δ := by
  rw [law,ProbabilityMeasure.toMeasure_map,integral_map
    (periodic_continuous L).aemeasurable F.continuous.aestronglyMeasurable]

theorem periodic_square (L M : ℕ) (δ : ℝ) (F : C(Config,ℝ)) :
    (∫ s, (F s)^2 ∂law L M δ)=∫ s, (F (periodic L s))^2 ∂finiteLaw L M δ := by
  have hc : Continuous (fun s => (F s)^2) := F.continuous.pow 2
  exact integral_map (periodic_continuous L).aemeasurable hc.aestronglyMeasurable

theorem weak {μ : ℕ → Law} {ν : Law} (h : Tendsto μ atTop (𝓝 ν)) (F : C(Config,ℝ)) :
    Tendsto (fun n => ∫ s, F s ∂μ n) atTop (𝓝 (∫ s, F s ∂ν)) :=
  (ProbabilityMeasure.continuous_integral_continuousMap F).continuousAt.tendsto.comp h

theorem gradient {M : ℕ} {δ : ℝ} (hd : 0<δ) {vol : ℕ → ℕ} (hv : StrictMono vol)
    {μ : Law} (hm : Tendsto (fun n => law (vol n) M δ) atTop (𝓝 μ))
    {S : Finset DiamondWalk.Cell} (f : S → Fin 4 → ℝ) :
    ((4*M+2:ℝ)/4)^2*(∑ i : Fin 3, ∫ s, DiamondPeriodizedTest.gradient f δ i s^2 ∂μ)≤
      ((4*M+2:ℝ)/(1-Real.tanh δ))*(∑ x, ∑ j, (f x j)^2) := by
  let F (i : Fin 3) := DiamondPeriodizedTest.gradient f δ i
  let K := (1+∑ x, ∑ j, |f x j|)^2
  let B := ((4*M+2:ℝ)/(1-Real.tanh δ))*(∑ x, ∑ j, (f x j)^2)
  let A := ((4*M+2:ℝ)/4)^2
  have bound (η : ℝ) (he : 0<η) : A*(∑ i, ∫ s, (F i s)^2 ∂μ)≤B+3*η*K := by
    have lim := (tendsto_finsetSum Finset.univ fun i _ => weak hm ((F i)^2)).const_mul A
    simp only [ContinuousMap.pow_apply] at lim
    apply le_of_tendsto lim
    filter_upwards [hv.tendsto_atTop.eventually (DiamondFiniteGradient.estimate M hd η he),
      hv.tendsto_atTop.eventually (DiamondPeriodizedTest.cell_injective S)] with n hn hi
    have z := hn (DiamondPeriodizedTest.array (vol n) f)
    obtain ⟨m,e⟩ := DiamondPeriodizedTest.array_moments f hi
    rw [m,e] at z
    simp only [periodic_square,F,←DiamondPeriodizedTest.finite_gradient]
    exact z
  have seq := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  apply ge_of_tendsto
    (show Tendsto (fun n : ℕ => B+3*(1/((n:ℝ)+1))*K) atTop (𝓝 B) from
      by simpa using tendsto_const_nhds.add ((seq.const_mul 3).mul_const K))
  exact Eventually.of_forall fun n => bound _ (by positivity)

def var (μ : Law) (F : C(Config,ℝ)) := (∫ s, (F s)^2 ∂μ)-(∫ s, F s ∂μ)^2

theorem bulk {M : ℕ} {δ : ℝ} (hd : 0<δ) {vol : ℕ → ℕ} (hv : StrictMono vol)
    {μ : Law} (hm : Tendsto (fun n => law (vol n) M δ) atTop (𝓝 μ)) (U : C(Spin,ℝ)) :
    ∃ C : ℝ, 0≤C ∧ ∀ (S : Finset DiamondWalk.Site) (f : S → ℝ),
      var μ (DiamondPeriodizedTest.bulk f U)≤C*∑ x, (f x)^2 := by
  obtain ⟨C,hC,bound⟩ := DiamondFiniteBulk.estimate M hd U
  refine ⟨C,hC,?_⟩
  intro S f
  let F := DiamondPeriodizedTest.bulk f U
  have lim := (weak hm (F^2)).sub ((weak hm F).pow 2)
  simp only [ContinuousMap.pow_apply] at lim
  change (∫ s, (F s)^2 ∂μ)-(∫ s, F s ∂μ)^2≤_
  apply le_of_tendsto lim
  filter_upwards [hv.tendsto_atTop.eventually (DiamondFiniteExpectation.eventually_injective S)] with n hi
  let L := vol n
  let a := DiamondPeriodizedTest.push (fun x : S => quotient L x.val) f
  let T : C((Site L → Spin),ℝ) := ⟨fun s => ∑ p, a p*U (s p),by fun_prop⟩
  have test (s) : T s=F (periodic L s) := DiamondPeriodizedTest.finite_bulk L f U s
  have av : (∫ s, T s ∂finiteLaw L M δ)=∑ p, a p*DiamondFiniteBulk.mean L M δ U := by
    change (∫ s : Site L → Spin, ∑ p, a p*U (s p) ∂finiteLaw L M δ)=_
    have ct (p : Site L) : Continuous (fun s : Site L → Spin => a p*U (s p)) := continuous_const.mul (U.continuous.comp (continuous_apply p))
    rw [integral_finsetSum _ fun p _ => (ct p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    simp only [integral_const_mul,DiamondTorusMeans.finite L M δ U,DiamondFiniteBulk.mean]
  have ctr (s) : (∑ p, a p*DiamondFiniteBulk.centered L M δ U p s)=T s-(∫ r, T r ∂finiteLaw L M δ) := by
    rw [av]
    simp [DiamondFiniteBulk.centered,T,mul_sub,Finset.sum_sub_distrib]
  have e := bound L a
  simp_rw [ctr,DiamondFiniteBulk.integrate_center] at e
  have sq := DiamondPeriodizedTest.mapped (fun x : S => quotient L x.val) hi f (fun r => r^2) (by norm_num)
  rw [show (∑ p,(a p)^2)=∑ x,(f x)^2 from sq] at e
  change (∫ s, (F s)^2 ∂law L M δ)-(∫ s, F s ∂law L M δ)^2≤_
  simpa only [periodic_square,periodic_integral,←test] using e

end
end AKLT.DiamondWeakTestBounds
