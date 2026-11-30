/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondPhysicalSymbols
import AKLT.DiamondMarginal
import AKLT.DiamondTorusLaw

/-! Reconstruction of compatible local observables from their coherent
measurements. In particular, translations and the staggered axial
first moment pass from the infinite spherical law to the spin state. -/
namespace AKLT.DiamondLawReconstruction
open MeasureTheory DiamondStars DiamondState DiamondWalk DiamondMagnetic DiamondMarginal
open DiamondMeasurement DiamondGibbsLimit
open scoped ComplexOrder
noncomputable section

def window (V : Finset Site) (s : Site → Spin) : V → Spin :=
  DiamondOutcome.stagger (s ∘ Subtype.val)
theorem window_cont (V : Finset Site) : Continuous (window V) :=
  DiamondOutcome.stagger_continuous.comp (continuous_pi fun _ => continuous_apply _)

def realizesLaw (M : ℕ) (ν : Law) (V : Finset Site) (Q : Observable M V) : Prop :=
  ∀ f : C((V → Spin),ℂ), (Q*quant (areaV V) (povm (4*M)) f).trace =
    ∫ s, f (window V s) ∂ν

def assemble {M : ℕ} {ν : Law} (Q : ∀ V, Observable M V) (pos : ∀ V, (Q V).PosSemidef)
    (norm : ∀ V, (Q V).trace=1) (hit : ∀ V, realizesLaw M ν V (Q V)) : State M where
  density := Q
  positive := pos
  normalized := norm
  compatible := by
    intro V W h A
    obtain ⟨f,rfl⟩ := DiamondPhysicalSymbols.quant_surjective (4*M) A
    let g : C((W → Spin),ℂ) := ⟨fun s => f (s ∘ within h),f.continuous.comp
      (continuous_pi fun x => continuous_apply (within h x))⟩
    rw [←quant_restrict M h f]
    exact (hit W g).trans (hit V f).symm

private theorem translate_complex (ν : Law) (t : Cell)
    (h : DiamondTorusLaw.invariant ν (DiamondTorusLaw.translate t)) (f : C((Site → Spin),ℂ)) :
    (∫ s, f (s ∘ DiamondTorusLaw.translate t) ∂ν)=∫ s, f s ∂ν := by
  have hc : Continuous (fun s : Site → Spin => f (s ∘ DiamondTorusLaw.translate t)) :=
    f.continuous.comp (continuous_pi fun x => continuous_apply _)
  have i₁ := hc.integrable_of_hasCompactSupport (μ := (ν : Measure _)) (HasCompactSupport.of_compactSpace _)
  have i₂ := f.continuous.integrable_of_hasCompactSupport (μ := (ν : Measure _)) (HasCompactSupport.of_compactSpace _)
  apply Complex.ext
  · exact (integral_re i₁).symm.trans ((h ⟨fun s => (f s).re,Complex.continuous_re.comp f.continuous⟩).trans (integral_re i₂))
  · exact (integral_im i₁).symm.trans ((h ⟨fun s => (f s).im,Complex.continuous_im.comp f.continuous⟩).trans (integral_im i₂))

theorem translation {M : ℕ} {ν : Law} (ω : State M) (hit : ∀ V, realizesLaw M ν V (ω.density V))
    (t : Cell) (h : DiamondTorusLaw.invariant ν (DiamondTorusLaw.translate t)) : TranslationInvariantAt ω t := by
  intro V A
  obtain ⟨f,rfl⟩ := DiamondPhysicalSymbols.quant_surjective (4*M) A
  let W := shifted V t
  let g : C((W → Spin),ℂ) := ⟨fun s => f (s ∘ move V t),f.continuous.comp
    (continuous_pi fun x => continuous_apply (move V t x))⟩
  change (ω.density W * (quant (areaV V) (povm (4*M)) f).submatrix
    (fun i => i ∘ move V t) (fun j => j ∘ move V t)).trace=_
  rw [←quant_relabel M (move V t) f]
  change (ω.density W*quant (areaV W) (povm (4*M)) g).trace=_
  rw [hit W g]
  unfold expect
  rw [hit V f]
  have perm (s : Site → Spin) : g (window W s)=f (window V (s ∘ DiamondTorusLaw.translate t)) := by
    change f _=f _
    congr 1
    funext x
    simp [window,DiamondOutcome.stagger,move,DiamondPeriods.translate,DiamondTorusLaw.translate,Function.comp_def,add_comm]
  simp_rw [perm]
  exact translate_complex ν t h ⟨_,f.continuous.comp (window_cont V)⟩

theorem moment {M : ℕ} {ν : Law} (ω : State M) (hit : ∀ V, realizesLaw M ν V (ω.density V)) (x : Site) :
    sign x * siteMoment ω x = (2*M+1:ℝ)*(∫ s : Site → Spin, (s x).val 2 ∂ν) := by
  let V : Finset Site := {x}
  let v : V := ⟨x,by simp [V]⟩
  let f : C((V → Spin),ℂ) := ⟨fun s => (((s v).val 2:ℝ):ℂ),by fun_prop⟩
  have hq : ((2*M+1:ℂ)) • quant (areaV V) (povm (4*M)) f=spinZ M v := by
    rw [show quant (areaV V) (povm (4*M)) f=_ from product_height (4*M) v]
    ext a b
    by_cases e : a=b
    · subst b
      simp [spinZ,Matrix.smul_apply,smul_eq_mul]
      push_cast
      field_simp <;> ring
    · simp [spinZ,e]
  have eq := congrArg Complex.re (hit V f)
  have obs (s : Site → Spin) : f (window V s)=((sign x*(s x).val 2:ℝ):ℂ) := by
    cases e : x.2 <;> simp [f,window,v,DiamondOutcome.stagger,DiamondOutcome.reverse,
      DiamondSpinor.antipode,sign,e]
  simp_rw [obs] at eq
  rw [integral_complex_ofReal,Complex.ofReal_re,integral_const_mul] at eq
  change sign x*(ω.density V*spinZ M v).trace.re=_
  rw [←hq,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  simp only [Complex.mul_re,Complex.add_re,Complex.re_ofNat,Complex.natCast_re,Complex.one_re,
    Complex.add_im,Complex.im_ofNat,Complex.natCast_im,Complex.one_im,zero_mul,mul_zero,add_zero,sub_zero,eq]
  cases e : x.2 <;> simp [sign,e] <;> ring

end
end AKLT.DiamondLawReconstruction
