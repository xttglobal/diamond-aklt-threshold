/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondGibbsLimit
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Data.ZMod.Basic

/-! Biased ordinary periodic diamond tori with all four bonds issued from
each A site, lifted to probability laws on the full infinite lattice. -/
namespace AKLT.DiamondTorusLaw
open MeasureTheory DiamondStars DiamondGibbs DiamondGibbsLimit Filter
open scoped Topology
noncomputable section

abbrev Cell (L : ℕ) := ZMod (L+1) × ZMod (L+1) × ZMod (L+1)
abbrev Site (L : ℕ) := Cell L × Bool
def modCell (L : ℕ) (p : DiamondWalk.Cell) : Cell L := (p.1,p.2.1,p.2.2)
def quotient (L : ℕ) (x : DiamondWalk.Site) : Site L := (modCell L x.1,x.2)
def base (L : ℕ) := Measure.pi (fun _ : Site L => area)
def energy (L M : ℕ) (δ : ℝ) (s : Site L → Spin) :=
  (∏ p : Cell L, ∏ i : Fin 4, kernel (s (p,false))
    (s (p+modCell L (DiamondWalk.offset i),true))^M) * ∏ x, bias M δ (s x)

theorem energy_continuous (L M : ℕ) (δ : ℝ) : Continuous (energy L M δ) := by
  have h (x : Site L) : Continuous (fun s : Site L → Spin => bias M δ (s x)) :=
    (bias_continuous M).comp (continuous_const.prodMk (continuous_apply x))
  unfold energy kernel
  fun_prop

theorem energy_nonneg (L M : ℕ) (δ : ℝ) (s : Site L → Spin) : 0 ≤ energy L M δ s :=
  mul_nonneg (Finset.prod_nonneg fun p _ => Finset.prod_nonneg fun i _ => pow_nonneg (kernel_nonneg ..) _)
    (Finset.prod_nonneg fun x _ => (bias_pos ..).le)

def Z (L M : ℕ) (δ : ℝ) := ∫ s, energy L M δ s ∂base L

theorem Z_pos (L M : ℕ) (δ : ℝ) : 0 < Z L M δ := by
  let t : Spin := Classical.choice (NormedSpace.sphere_nonempty_rclike
    (𝕜 := ℝ) (E := Space) (by norm_num : (0:ℝ) ≤ 1))
  have hk : kernel t t=1 := by
    simp [kernel,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp t.property]
  letI : (base L).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : Site L => area)
  letI : IsProbabilityMeasure (base L) := by unfold base; infer_instance
  have hc := energy_continuous L M δ
  apply integral_pos_of_integrable_nonneg_nonzero hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (energy_nonneg L M δ)
    (x := fun _ => t)
  exact (mul_pos (Finset.prod_pos fun _ _ => Finset.prod_pos fun i _ => pow_pos (by rw [hk]; norm_num) _)
    (Finset.prod_pos fun _ _ => bias_pos ..)).ne'

def finiteLaw (L M : ℕ) (δ : ℝ) : ProbabilityMeasure (Site L → Spin) := by
  let μ := base L
  letI : IsProbabilityMeasure μ := by dsimp [μ,base]; infer_instance
  let w := energy L M δ
  let Z0 := Z L M δ
  let W := μ.withDensity (fun s => ENNReal.ofReal (w s))
  refine ⟨ENNReal.ofReal Z0⁻¹ • W, ⟨?_⟩⟩
  rw [Measure.smul_apply, smul_eq_mul, show W Set.univ = ENNReal.ofReal Z0 by
    dsimp only [W]
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((energy_continuous ..).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (ae_of_all _ (energy_nonneg L M δ))]
    rfl]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Z_pos L M δ).le), inv_mul_cancel₀ (Z_pos L M δ).ne']
  simp

theorem finite_expect (L M : ℕ) (δ : ℝ) (f : (Site L → Spin) → ℝ) :
    (∫ s, f s ∂(finiteLaw L M δ)) =
      (∫ s, energy L M δ s * f s ∂base L) / Z L M δ := by
  change ∫ s, f s ∂(ENNReal.ofReal (Z L M δ)⁻¹ •
    (base L).withDensity (fun s => ENNReal.ofReal (energy L M δ s))) = _
  rw [integral_smul_measure,integral_withDensity_eq_integral_toReal_smul
    ((energy_continuous L M δ).measurable.ennreal_ofReal) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp [ENNReal.toReal_ofReal,energy_nonneg,(Z_pos L M δ).le,smul_eq_mul,div_eq_inv_mul]

def periodic (L : ℕ) (s : Site L → Spin) := s ∘ quotient L
theorem periodic_continuous (L : ℕ) : Continuous (periodic L) :=
  continuous_pi fun x => continuous_apply (quotient L x)
def law (L M : ℕ) (δ : ℝ) : Law :=
  (finiteLaw L M δ).map (periodic_continuous L).aemeasurable

def shift {L : ℕ} (t : Cell L) : Site L ≃ Site L :=
  (Equiv.addRight t).prodCongr (Equiv.refl Bool)
def flip {L : ℕ} : Site L ≃ Site L where
  toFun p := (-p.1,!p.2)
  invFun p := (-p.1,!p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem energy_shift (L M : ℕ) (δ : ℝ) (t : Cell L) (s : Site L → Spin) :
    energy L M δ (s ∘ shift t) = energy L M δ s := by
  unfold energy
  congr 1
  · have h := Equiv.prod_comp (Equiv.addRight t) (fun p : Cell L => ∏ i : Fin 4,
      kernel (s (p,false)) (s (p+modCell L (DiamondWalk.offset i),true))^M)
    simpa [shift,Function.comp_def,add_assoc,add_comm,add_left_comm] using h
  · exact (shift t).prod_comp (fun x => bias M δ (s x))

theorem energy_flip (L M : ℕ) (δ : ℝ) (s : Site L → Spin) :
    energy L M δ (s ∘ flip) = energy L M δ s := by
  unfold energy
  congr 1
  · rw [Finset.prod_comm]
    conv_rhs => rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i _
    let d := modCell L (DiamondWalk.offset i)
    let e : Cell L ≃ Cell L := (Equiv.neg _).trans (Equiv.addRight (-d))
    have h := e.prod_comp (fun p : Cell L => kernel (s (p,false)) (s (p+d,true))^M)
    simp only [Function.comp_apply,flip,Bool.not_false,Bool.not_true]
    simpa [e,d,Equiv.neg_apply, kernel, real_inner_comm,add_comm,add_left_comm,add_assoc]
      using h
  · exact flip.prod_comp (fun x => bias M δ (s x))

private theorem permute (L M : ℕ) (δ : ℝ) (e : Site L ≃ Site L)
    (energy_eq : ∀ s, energy L M δ (s ∘ e)=energy L M δ s) (F : (Site L → Spin) → ℝ) :
    (∫ s, F (s ∘ e) ∂(finiteLaw L M δ)) = ∫ s, F s ∂(finiteLaw L M δ) := by
  rw [finite_expect,finite_expect]
  congr 1
  let T := MeasurableEquiv.piCongrLeft (fun _ : Site L => Spin) e
  have hT := (measurePreserving_piCongrLeft (fun _ : Site L => area) e).symm
  have he := hT.integral_comp T.symm.measurableEmbedding (fun s => energy L M δ s * F s)
  change (∫ s, energy L M δ (s ∘ e) * F (s ∘ e) ∂base L) = _ at he
  simpa only [energy_eq,base] using he

theorem finite_shift_invariant (L M : ℕ) (δ : ℝ) (t : Cell L) (F : (Site L → Spin) → ℝ) :
    (∫ s, F (s ∘ shift t) ∂(finiteLaw L M δ)) = ∫ s, F s ∂(finiteLaw L M δ) :=
  permute _ _ _ _ (energy_shift L M δ t) F

theorem finite_inversion (L M : ℕ) (δ : ℝ) (F : (Site L → Spin) → ℝ) :
    (∫ s, F (s ∘ flip) ∂(finiteLaw L M δ)) = ∫ s, F s ∂(finiteLaw L M δ) :=
  permute _ _ _ _ (energy_flip L M δ) F

abbrev Config := DiamondWalk.Site → Spin
def translate (t : DiamondWalk.Cell) (x : DiamondWalk.Site) : DiamondWalk.Site := (x.1+t,x.2)
def invert (x : DiamondWalk.Site) : DiamondWalk.Site := (-x.1,!x.2)
def observe (e : DiamondWalk.Site → DiamondWalk.Site) (F : C(Config,ℝ)) : C(Config,ℝ) :=
  ⟨fun s => F (s ∘ e), F.continuous.comp (continuous_pi fun x => continuous_apply (e x))⟩
def invariant (ν : Law) (e : DiamondWalk.Site → DiamondWalk.Site) : Prop :=
  ∀ F : C(Config,ℝ), (∫ s, observe e F s ∂ν) = ∫ s, F s ∂ν

private theorem lift_integral (L M : ℕ) (δ : ℝ) (F : C(Config,ℝ)) :
    (∫ s, F s ∂(law L M δ)) = ∫ s, F (periodic L s) ∂(finiteLaw L M δ) := by
  rw [law,ProbabilityMeasure.toMeasure_map,integral_map
    (periodic_continuous L).aemeasurable F.continuous.aestronglyMeasurable]

theorem translation (L M : ℕ) (δ : ℝ) (t : DiamondWalk.Cell) : invariant (law L M δ) (translate t) := by
  intro F
  rw [lift_integral,lift_integral]
  have he (s : Site L → Spin) : periodic L s ∘ translate t = periodic L (s ∘ shift (modCell L t)) := by
    funext x
    rcases x with ⟨⟨a,b,c⟩,q⟩
    rcases t with ⟨u,v,w⟩
    simp [periodic,translate,quotient,modCell,shift,Function.comp_def]
  simpa only [observe,ContinuousMap.coe_mk,he] using
    finite_shift_invariant L M δ (modCell L t) (fun s => F (periodic L s))

theorem inversion (L M : ℕ) (δ : ℝ) : invariant (law L M δ) invert := by
  intro F
  rw [lift_integral,lift_integral]
  have he (s : Site L → Spin) : periodic L s ∘ invert = periodic L (s ∘ flip) := by
    funext x
    rcases x with ⟨⟨a,b,c⟩,q⟩
    simp [periodic,invert,quotient,modCell,flip,Function.comp_def]
  simpa only [observe,ContinuousMap.coe_mk,he] using
    finite_inversion L M δ (fun s => F (periodic L s))

theorem invariant_limit {μ : ℕ → Law} {ν : Law} (e : DiamondWalk.Site → DiamondWalk.Site)
    (hm : Tendsto μ atTop (𝓝 ν)) (hi : ∀ n, invariant (μ n) e) : invariant ν e := by
  intro F
  exact tendsto_nhds_unique_of_eventuallyEq
    ((ProbabilityMeasure.continuous_integral_continuousMap (observe e F)).continuousAt.tendsto.comp hm)
    ((ProbabilityMeasure.continuous_integral_continuousMap F).continuousAt.tendsto.comp hm)
    (Filter.Eventually.of_forall fun n => hi n F)

/-- A local weak limit exists along increasing ordinary tori at every
fixed multiplicity and bias, including zero bias. -/
theorem exists_limit (M : ℕ) (δ : ℝ) : ∃ ν : Law, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun i => law (φ i) M δ) atTop (𝓝 ν) := CompactSpace.tendsto_subseq (fun i => law i M δ)

/-- Select the vanishing-bias subsequence after taking the volume limit
separately at each fixed bias. -/
theorem successive_limits (M : ℕ) (δ : ℕ → ℝ) (hd : Tendsto δ atTop (𝓝 0)) :
    ∃ ν : Law, ∃ νd : ℕ → Law, ∃ volume : ℕ → ℕ → ℕ, ∃ field : ℕ → ℕ,
      (∀ d, StrictMono (volume d) ∧ Tendsto (fun i => law (volume d i) M (δ d)) atTop (𝓝 (νd d))) ∧
      StrictMono field ∧ Tendsto (νd ∘ field) atTop (𝓝 ν) ∧ Tendsto (δ ∘ field) atTop (𝓝 0) := by
  choose νd volume hvol using fun d => exists_limit M (δ d)
  obtain ⟨ν,field,hm,hlim⟩ := CompactSpace.tendsto_subseq νd
  exact ⟨ν,νd,volume,field,hvol,hm,hlim,hd.comp hm.tendsto_atTop⟩

end
end AKLT.DiamondTorusLaw
