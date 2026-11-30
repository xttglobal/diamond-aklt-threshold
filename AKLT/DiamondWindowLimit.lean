/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondLawReconstruction
import AKLT.DiamondExteriorBias
import AKLT.DiamondDensityLimit

/-! Closedness of the finite-window quantum realization, including a
specified vanishing bond test. Only the window under consideration
needs a density subsequence. Upper symbols identify the resulting
density uniquely and give compatibility for all windows. -/
namespace AKLT.DiamondWindowLimit
open MeasureTheory Filter DiamondStars DiamondWalk DiamondState DiamondMagnetic DiamondMeasurement
open DiamondLawReconstruction DiamondExteriorBias DiamondGibbsLimit
open scoped Topology ComplexOrder
noncomputable section

def observeC (M : ℕ) (V : Finset Site) (ν : Law) (δ : ℝ) (f : C((V → Spin),ℂ)) : ℂ :=
  ⟨observed M (fun x : V => x.val) ν δ ⟨fun s => (f (window V s)).re,Complex.continuous_re.comp
    (f.continuous.comp (window_cont V))⟩,
   observed M (fun x : V => x.val) ν δ ⟨fun s => (f (window V s)).im,Complex.continuous_im.comp
    (f.continuous.comp (window_cont V))⟩⟩

theorem ratio (M : ℕ) (V : Finset Site) (ν : Law) (δ : ℝ) (f : C((V → Spin),ℂ)) :
    observeC M V ν δ f=(∫ s, f (window V s)*(correction M (fun v : V => v.val) δ s:ℂ) ∂ν)/
      ((∫ s, correction M (fun v : V => v.val) δ s ∂ν : ℝ):ℂ) := by
  have hc := (continuous_correction M (fun v : V => v.val)).comp (continuous_const.prodMk continuous_id :
    Continuous (fun s : Site → Spin => (δ,s)))
  have int := ((f.continuous.comp (window_cont V)).mul
    (Complex.continuous_ofReal.comp hc)).integrable_of_hasCompactSupport
    (μ := (ν : Measure _)) (HasCompactSupport.of_compactSpace _)
  let G (s : Site → Spin) := f (window V s)*(correction M (fun v : V => v.val) δ s:ℂ)
  have reInt : (∫ s, G s ∂ν).re=∫ s, (G s).re ∂ν := (integral_re int).symm
  have imInt : (∫ s, G s ∂ν).im=∫ s, (G s).im ∂ν := (integral_im int).symm
  dsimp only [G] at reInt imInt
  apply Complex.ext
  · simp only [observeC,observed,ContinuousMap.coe_mk,Complex.div_ofReal_re,reInt,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  · simp only [observeC,observed,ContinuousMap.coe_mk,Complex.div_ofReal_im,imInt,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]

theorem zero (M : ℕ) (V : Finset Site) (ν : Law) (f : C((V → Spin),ℂ)) :
    observeC M V ν 0 f=∫ s, f (window V s) ∂ν := by
  simp [ratio,correction_zero]

theorem one (M : ℕ) (V : Finset Site) (ν : Law) (δ : ℝ) :
    observeC M V ν δ 1=1 := by
  rw [ratio]
  simp only [ContinuousMap.one_apply,one_mul,integral_complex_ofReal]
  exact div_self (Complex.ofReal_ne_zero.mpr (denominator_positive M (fun v : V => v.val) ν δ).ne')

theorem convergence (M : ℕ) (V : Finset Site) (μ : ℕ → Law) (ν : Law) (a : ℕ → ℝ) (δ : ℝ)
    (hμ : Tendsto μ atTop (𝓝 ν)) (ha : Tendsto a atTop (𝓝 δ)) (f : C((V → Spin),ℂ)) :
    Tendsto (fun k => observeC M V (μ k) (a k) f) atTop (𝓝 (observeC M V ν δ f)) := by
  let r : C((Site → Spin),ℝ) := ⟨fun s => (f (window V s)).re,Complex.continuous_re.comp
    (f.continuous.comp (window_cont V))⟩
  let t : C((Site → Spin),ℝ) := ⟨fun s => (f (window V s)).im,Complex.continuous_im.comp
    (f.continuous.comp (window_cont V))⟩
  have hr := DiamondExteriorBias.limit M (fun x : V => x.val) μ ν a δ hμ ha r
  have hi := DiamondExteriorBias.limit M (fun x : V => x.val) μ ν a δ hμ ha t
  exact Complex.equivRealProdCLM.symm.continuous.continuousAt.tendsto.comp (hr.prodMk_nhds hi)

def realized (M : ℕ) (V : Finset Site) (A : Observable M V) (ν : Law) (δ : ℝ) : Prop :=
  ∃ Q : Observable M V, Q.PosSemidef ∧ Q.trace=1 ∧ (Q*A).trace=0 ∧
    ∀ f : C((V → Spin),ℂ), (Q*quant (areaV V) (povm (4*M)) f).trace=observeC M V ν δ f

theorem closed {M : ℕ} {V : Finset Site} {A : Observable M V} {μ : ℕ → Law} {ν : Law} {a : ℕ → ℝ} {δ : ℝ}
    (hμ : Tendsto μ atTop (𝓝 ν)) (ha : Tendsto a atTop (𝓝 δ))
    (hit : ∀ᶠ k in atTop, realized M V A (μ k) (a k)) : realized M V A ν δ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hit
  let v (k : ℕ) := k+N
  have vm : StrictMono v := fun _ _ h => Nat.add_lt_add_right h N
  choose R positive norm kill measured using fun k => hN (v k) (Nat.le_add_left N k)
  obtain ⟨Q,pos,unit,φ,mono,entry⟩ := DiamondDensityLimit.subsequence R positive norm
  refine ⟨Q,pos,unit,?_,?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (DiamondDensityLimit.expect_limit entry A)
      tendsto_const_nhds (Eventually.of_forall fun k => kill (φ k))
  · intro f
    have h := (convergence M V μ ν a δ hμ ha f).comp (vm.tendsto_atTop.comp mono.tendsto_atTop)
    exact tendsto_nhds_unique_of_eventuallyEq (DiamondDensityLimit.expect_limit entry _) h
      (Eventually.of_forall fun k => measured (φ k) f)

theorem result {M : ℕ} {ν : Law}
    (windows : ∀ V, realized M V 0 ν 0)
    (edges : ∀ (p : Cell) (j : Fin 4),
      let x : Site := (p,false)
      let y := next x j
      realized M (DiamondLocalAlgebra.pair x y) (bond M _ (DiamondLocalAlgebra.left x y) (DiamondLocalAlgebra.right x y)) ν 0) :
    ∃ ω : State M, FrustrationFree ω ∧ ∀ V, realizesLaw M ν V (ω.density V) := by
  choose Q hp hn killedZero hit using windows
  have all (V : Finset Site) : realizesLaw M ν V (Q V) := fun f => (hit V f).trans (zero M V ν f)
  let ω := assemble Q hp hn all
  refine ⟨ω,DiamondLocalAlgebra.frustration_free_of_pair ω ?_,all⟩
  intro p j
  let x : Site := (p,false)
  let y := next x j
  let V := DiamondLocalAlgebra.pair x y
  obtain ⟨R,_,_,kill,seen⟩ := edges p j
  have eq : Q V=R := by
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro B
    obtain ⟨f,rfl⟩ := DiamondPhysicalSymbols.quant_surjective (4*M) B
    exact (hit V f).trans (seen f).symm
  change (Q V*_).trace=0
  rw [eq]
  exact kill

end
end AKLT.DiamondWindowLimit
