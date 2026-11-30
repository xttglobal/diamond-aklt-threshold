/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondSource
import AKLT.DiamondTorusLaw
import AKLT.DiamondAzimuth
import AKLT.DiamondVariance

/-! Vanishing-bias limits of the physical corrected heights. The sum
rule uses the unit norm of the spherical random spin. -/
namespace AKLT.DiamondMagnetizationLimit
open MeasureTheory DiamondStars DiamondGibbsLimit DiamondWalk Filter
open scoped Topology InnerProductSpace
noncomputable section
abbrev Config := Site → Spin

theorem tanh_cont : Continuous Real.tanh := by
  simp_rw [show Real.tanh=(fun t : ℝ => Real.sinh t/Real.cosh t) from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh (fun t => (Real.cosh_pos t).ne')

def Y (x : Site) (i : Fin 3) : C(ℝ × Config,ℝ) where
  toFun p := DiamondSource.Y (Real.tanh p.1) i (p.2 x)
  continuous_toFun := by
    have hn (q : ℝ × Config) : DiamondSource.base (Real.tanh q.1) (q.2 x)≠0 := by
      have h := (DiamondSource.normalized_denominator q.1 (q.2 x)) ▸ DiamondGibbs.denominator_pos q.1 (q.2 x)
      exact (pos_of_mul_pos_right h (Real.cosh_pos _).le).ne'
    have ct : Continuous (fun q : ℝ × Config => Real.tanh q.1) := tanh_cont.comp continuous_fst
    unfold DiamondSource.Y
    apply Continuous.div₀ _ _ hn
    · unfold DiamondSource.slope; fun_prop
    · unfold DiamondSource.base; fun_prop

theorem variance_limit (x : Site) (i : Fin 3) {μ : ℕ → Law} {ν : Law} {δ : ℕ → ℝ}
    (hμ : Tendsto μ atTop (𝓝 ν)) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => (∫ s, (Y x i (δ n,s))^2 ∂μ n) - (∫ s, Y x i (δ n,s) ∂μ n)^2) atTop
      (𝓝 ((∫ s : Config, ((s x).val i)^2 ∂ν)-(∫ s : Config, (s x).val i ∂ν)^2)) := by
  let F := Y x i
  let G : C(ℝ × Config,ℝ) := F^2
  have h₁ := varying_test μ ν hμ _ _ (F.curry.continuous.continuousAt.tendsto.comp hδ)
  have h₂ := varying_test μ ν hμ _ _ (G.curry.continuous.continuousAt.tendsto.comp hδ)
  simpa [F,G,Y,DiamondSource.Y,DiamondSource.slope,DiamondSource.base] using h₂.sub (h₁.pow 2)

theorem moment_floor (M : ℕ) (x : Site) {μ : ℕ → Law} {ν : Law} {δ : ℕ → ℝ}
    (hμ : Tendsto μ atTop (𝓝 ν)) (hδ : Tendsto δ atTop (𝓝 0))
    (bound : ∀ n, (∑ i : Fin 3, ((∫ s, (Y x i (δ n,s))^2 ∂μ n)-(∫ s, Y x i (δ n,s) ∂μ n)^2)) ≤
      4*green/((4*M+2)*(1-Real.tanh (δ n)))) :
    1-4*green/(4*M+2)≤∑ i : Fin 3, (∫ s : Config, (s x).val i ∂ν)^2 := by
  have hr : Tendsto (fun n => 4*green/((4*M+2)*(1-Real.tanh (δ n)))) atTop (𝓝 (4*green/(4*M+2))) := by
    have hc : ContinuousAt (fun t : ℝ => 4*green/((4*M+2)*(1-Real.tanh t))) 0 := by
      apply ContinuousAt.div continuousAt_const (continuousAt_const.mul (continuousAt_const.sub tanh_cont.continuousAt))
      simp; positivity
    simpa [Function.comp_def] using hc.tendsto.comp hδ
  have low := le_of_tendsto_of_tendsto' (tendsto_finsetSum Finset.univ (fun i _ => variance_limit x i hμ hδ)) hr bound
  have sqsum (s : Config) : (∑ i : Fin 3, ((s x).val i)^2)=1 := by
    rw [←EuclideanSpace.real_norm_sq_eq,mem_sphere_zero_iff_norm.mp (s x).property]; norm_num
  have eq : (∑ i : Fin 3, ∫ s : Config, ((s x).val i)^2 ∂ν)=1 := by
    rw [←integral_finsetSum]
    · simp [sqsum]
    · intro i _
      have hc : Continuous (fun s : Config => ((s x).val i)^2) := by fun_prop
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [Finset.sum_sub_distrib,eq] at low
  linarith

def halfTurn : Space ≃ₗᵢ[ℝ] Space := DiamondAzimuth.rotate (-1) (by simp)
private def flipSpin := DiamondRotation.act halfTurn
private theorem flip_apply (s : Spin) : (flipSpin s).val 0 = -s.val 0 ∧
    (flipSpin s).val 1 = -s.val 1 ∧ (flipSpin s).val 2=s.val 2 := by
  simp [flipSpin,halfTurn,DiamondRotation.act,DiamondAzimuth.rotate]
private theorem kernel_eq (s t : Spin) : kernel (flipSpin s) (flipSpin t)=kernel s t := by
  unfold kernel; rw [show inner ℝ (flipSpin s).val (flipSpin t).val=inner ℝ s.val t.val from halfTurn.inner_map_map ..]

private theorem finite_horizontal (L M : ℕ) (δ : ℝ) (x : DiamondTorusLaw.Site L) (i : Fin 3) (hi : i≠2) :
    (∫ s : DiamondTorusLaw.Site L → Spin, (s x).val i ∂DiamondTorusLaw.finiteLaw L M δ)=0 := by
  let rot (s : DiamondTorusLaw.Site L → Spin) := flipSpin ∘ s
  have mp : MeasurePreserving rot (DiamondTorusLaw.base L) (DiamondTorusLaw.base L) :=
    measurePreserving_pi _ _ (fun _ => DiamondRotation.preserving halfTurn)
  let F (s : DiamondTorusLaw.Site L → Spin) := DiamondTorusLaw.energy L M δ s*(s x).val i
  have c : Continuous F := (DiamondTorusLaw.energy_continuous ..).mul (by fun_prop)
  have e := integral_map mp.aemeasurable c.aestronglyMeasurable
  rw [mp.map_eq] at e
  have even (s : DiamondTorusLaw.Site L → Spin) : DiamondTorusLaw.energy L M δ (rot s)=DiamondTorusLaw.energy L M δ s := by
    simp only [DiamondTorusLaw.energy,rot,Function.comp_apply,kernel_eq,DiamondGibbs.bias,
      DiamondGibbs.denominator,(flip_apply _).2.2]
  have odd (s : DiamondTorusLaw.Site L → Spin) : (rot s x).val i= -(s x).val i := by
    fin_cases i
    · exact (flip_apply _).1
    · exact (flip_apply _).2.1
    · contradiction
  have e' (s : DiamondTorusLaw.Site L → Spin) : F (rot s)= -F s := by simp only [F,even,odd,mul_neg]
  simp only [e',integral_neg] at e
  rw [DiamondTorusLaw.finite_expect]
  change (∫ s, F s ∂DiamondTorusLaw.base L)/_=0
  rw [show (∫ s, F s ∂DiamondTorusLaw.base L)=0 by linarith,zero_div]

theorem horizontal (L M : ℕ) (δ : ℝ) (x : Site) (i : Fin 3) (hi : i≠2) :
    (∫ s : Config, (s x).val i ∂DiamondTorusLaw.law L M δ)=0 := by
  have hc : Continuous (fun s : Config => (s x).val i) := by fun_prop
  rw [DiamondTorusLaw.law,ProbabilityMeasure.toMeasure_map,integral_map (DiamondTorusLaw.periodic_continuous L).aemeasurable hc.aestronglyMeasurable]
  exact finite_horizontal L M δ _ i hi

theorem horizontal_limit {μ : ℕ → Law} {ν : Law} (hμ : Tendsto μ atTop (𝓝 ν)) (x : Site) (i : Fin 3)
    (h : ∀ n, (∫ s : Config, (s x).val i ∂μ n)=0) : (∫ s : Config, (s x).val i ∂ν)=0 := by
  let f : C(Config,ℝ) := ⟨fun s => (s x).val i,by fun_prop⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    ((ProbabilityMeasure.continuous_integral_continuousMap f).continuousAt.tendsto.comp hμ)
    tendsto_const_nhds (Eventually.of_forall h)

end
end AKLT.DiamondMagnetizationLimit
