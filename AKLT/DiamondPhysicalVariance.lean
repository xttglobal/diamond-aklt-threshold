/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondWeakTestBounds
import AKLT.DiamondOrientedTests
import AKLT.DiamondMagnetizationLimit
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! The electrical current tested against the three centered corrected
spin coordinates. The bulk term tends to zero at each fixed positive
bias before the bias is removed. -/
namespace AKLT.DiamondPhysicalVariance
open Filter MeasureTheory DiamondWalk DiamondCurrent DiamondVariance DiamondGibbsLimit DiamondStars
open scoped Topology InnerProductSpace
noncomputable section
abbrev Config := Site → Spin
abbrev Tests := Fin 3 → C(Config,ℝ)
abbrev H (μ : Law) := PiLp 2 (fun _ : Fin 3 => Lp ℝ 2 (μ : Measure Config))

def lift (μ : Law) : Tests →ₗ[ℝ] H μ where
  toFun F := WithLp.toLp 2 (fun i => ContinuousMap.toLp 2 (μ : Measure Config) ℝ (F i))
  map_add' f g := by ext1 i; exact map_add _ _ _
  map_smul' r f := by
    ext1 i
    exact (ContinuousMap.toLp 2 (μ : Measure Config) ℝ).map_smul r (f i)

theorem norm_lift (μ : Law) (F : Tests) : ‖lift μ F‖^2=∑ i, ∫ s, (F i s)^2 ∂μ := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  change ‖ContinuousMap.toLp 2 (μ : Measure Config) ℝ (F i)‖^2=_
  rw [←real_inner_self_eq_norm_sq,ContinuousMap.inner_toLp]
  simp [sq]

def mean (μ : Law) (δ : ℝ) (i : Fin 3) := ∫ s : Config, DiamondFiniteGradient.height δ i (s origin) ∂μ
def centered (μ : Law) (δ : ℝ) (x : Site) (i : Fin 3) : C(Config,ℝ) :=
  ⟨fun s => DiamondFiniteGradient.height δ i (s x)-mean μ δ i,
   ((DiamondFiniteGradient.height δ i).continuous.comp (continuous_apply x)).sub continuous_const⟩

private theorem lift_sample (μ : Law) (u : Site → Tests) (f : Mass) :
    sample (fun x => lift μ (u x)) f=lift μ (sample u f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf,hg]
  | single x a => simp [sample]

private theorem bulk {M : ℕ} {δ : ℝ} (hd : 0<δ) {vol : ℕ → ℕ} (hv : StrictMono vol)
    {μ : Law} (hm : Tendsto (fun n => DiamondTorusLaw.law (vol n) M δ) atTop (𝓝 μ)) :
    ∃ C : ℝ, ∀ f : Mass, ‖sample (fun x => lift μ (centered μ δ x)) f‖^2 ≤ C*dot f f := by
  let U := DiamondFiniteGradient.height δ
  choose C hC bound using fun i => DiamondWeakTestBounds.bulk hd hv hm (U i)
  have means (x : Site) (i : Fin 3) : (∫ s : Config, U i (s x) ∂μ)=mean μ δ i :=
    DiamondTorusMeans.infinite (fun t => DiamondTorusLaw.invariant_limit _ hm
      (fun n => DiamondTorusLaw.translation _ _ _ t)) (DiamondTorusLaw.invariant_limit _ hm
      (fun n => DiamondTorusLaw.inversion _ _ _)) (U i) x
  refine ⟨∑ i, C i,?_⟩
  intro f
  let a (x : f.support) := f x.val
  let F (i : Fin 3) := DiamondPeriodizedTest.bulk a (U i)
  have raw (i : Fin 3) (s : Config) : F i s=∑ x ∈ f.support, f x * U i (s x) := by
    exact Finset.sum_coe_sort (s := f.support) (f := fun x => f x*U i (s x))
  have av (i : Fin 3) : (∫ s, F i s ∂μ)=∑ x ∈ f.support, f x*mean μ δ i := by
    simp_rw [raw]
    have ct (x : Site) : Continuous (fun s : Config => f x*U i (s x)) := continuous_const.mul ((U i).continuous.comp (continuous_apply x))
    rw [integral_finsetSum _ fun x _ => (ct x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    simp only [integral_const_mul,means]
  have obs (i : Fin 3) (s : Config) :
      (sample (centered μ δ) f i) s=F i s-(∫ r, F i r ∂μ) := by
    rw [av]
    simp only [sample,Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,
      ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,centered,ContinuousMap.coe_mk,
      raw,mul_sub,Finset.sum_sub_distrib,U]
  have energy : (∑ x : f.support, (a x)^2)=dot f f := by
    rw [dot_value]
    simpa only [a,Finsupp.sum,sq] using (Finset.sum_coe_sort (s := f.support) (f := fun x => f x*f x))
  rw [lift_sample,norm_lift,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  simp_rw [obs,DiamondFiniteBulk.integrate_center]
  simpa only [←energy,DiamondWeakTestBounds.var,F] using bound i f.support a

private theorem gradient {M : ℕ} {δ : ℝ} (hd : 0<δ) {vol : ℕ → ℕ} (hv : StrictMono vol)
    {μ : Law} (hm : Tendsto (fun n => DiamondTorusLaw.law (vol n) M δ) atTop (𝓝 μ))
    (g : Label → Mass) (ha : ∀ i x, g i (next x i)= -g i x) :
    ‖gradientTest (fun x => lift μ (centered μ δ x)) g‖^2 ≤
      (16/((4*M+2:ℝ)*(1-Real.tanh δ)))*((∑ j, dot (g j) (g j))/2) := by
  let f := DiamondOrientedTests.coeff g
  let F (i : Fin 3) := DiamondPeriodizedTest.gradient f δ i
  let c := centered μ δ
  have hit : gradientTest (fun x => lift μ (c x)) g=lift μ F := by
    rw [DiamondOrientedTests.gradient _ g ha]
    calc
      _ = lift μ (∑ x : DiamondOrientedTests.cells g, ∑ j,
          f x j • (c (x.val,false)-c (next (x.val,false) j))) := by
        simp only [map_sum,map_smul,map_sub,f]
      _ = _ := by
        apply congrArg (lift μ)
        funext i
        ext s
        simp only [F,DiamondPeriodizedTest.gradient,ContinuousMap.coe_mk,Finset.sum_apply,Pi.smul_apply,
          Pi.sub_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,ContinuousMap.sub_apply,smul_eq_mul,
          c,centered,sub_sub_sub_cancel_right]
  have hz := DiamondWeakTestBounds.gradient hd hv hm f
  rw [show gradientTest (fun x => lift μ (centered μ δ x)) g=lift μ F from hit,norm_lift,
    DiamondOrientedTests.energy g ha]
  let a := (4*M+2:ℝ)
  have hn : 0<a := by dsimp [a]; positivity
  have hk := sub_pos.mpr (Real.tanh_lt_one δ)
  have fac : (a/4)^2*(16/(a*(1-Real.tanh δ)))=a/(1-Real.tanh δ) := by field_simp [hn.ne',hk.ne']; ring
  apply le_of_mul_le_mul_left (a := (a/4)^2) _ (by positivity)
  rw [←mul_assoc,fac]
  exact hz

theorem root {M : ℕ} {δ : ℝ} (hd : 0<δ) {vol : ℕ → ℕ} (hv : StrictMono vol)
    {μ : Law} (hm : Tendsto (fun n => DiamondTorusLaw.law (vol n) M δ) atTop (𝓝 μ)) :
    (∑ i : Fin 3, ((∫ s, (DiamondMagnetizationLimit.Y origin i (δ,s))^2 ∂μ)-
      (∫ s, DiamondMagnetizationLimit.Y origin i (δ,s) ∂μ)^2))≤4*green/((4*M+2)*(1-Real.tanh δ)) := by
  obtain ⟨C,hC⟩ := bulk hd hv hm
  have hk := sub_pos.mpr (Real.tanh_lt_one δ)
  have h := root_variance (fun x => lift μ (centered μ δ x)) _ C
    (by positivity : 0≤16/((4*M+2:ℝ)*(1-Real.tanh δ))) hC (gradient hd hv hm)
  rw [norm_lift] at h
  have one (i : Fin 3) : (∫ s, (centered μ δ origin i s)^2 ∂μ)=
      (∫ s, (DiamondMagnetizationLimit.Y origin i (δ,s))^2 ∂μ)-
      (∫ s, DiamondMagnetizationLimit.Y origin i (δ,s) ∂μ)^2 :=
    DiamondFiniteBulk.integrate_center (μ : Measure Config)
      ⟨fun s => DiamondFiniteGradient.height δ i (s origin),
        (DiamondFiniteGradient.height δ i).continuous.comp (continuous_apply origin)⟩
  simp_rw [one] at h
  exact h.trans_eq (by ring)

end
end AKLT.DiamondPhysicalVariance
