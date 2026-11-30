/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondWindowLimit
import AKLT.DiamondTorusBondKernel
import AKLT.DiamondFiniteExpectation

/-! Removing the bias inside a finite window gives a positive
quantum density on that window. On a bond the density is supported in
the allowed pair-spin space. -/
namespace AKLT.DiamondFiniteWindowState
open MeasureTheory DiamondStars DiamondState DiamondMagnetic DiamondMeasurement DiamondTorusLaw
open DiamondWindowTensor DiamondWindowLimit DiamondExteriorBias DiamondLawReconstruction
open DiamondFiniteExpectation DiamondTorusVector DiamondTorusNetwork
open scoped ComplexOrder
noncomputable section
variable {L M : ℕ} {V : Finset DiamondWalk.Site} {J : Type*} [Fintype J] [DecidableEq J]

def rev (s : Site L → Spin) (x : Site L) := DiamondOutcome.reverse x.2 (s x)
theorem rev_cont : Continuous (@rev L) := continuous_pi fun x =>
  (DiamondOutcome.reverse_continuous _).comp (continuous_apply x)
theorem rev_self (s : Site L → Spin) : rev (rev s)=s := by
  funext x
  cases h : x.2 <;> simp [rev,DiamondOutcome.reverse,h,DiamondSpinor.antipode]
theorem rev_preserving : MeasurePreserving (@rev L) (base L) (base L) := by
  apply measurePreserving_pi
  intro x
  cases h : x.2
  · exact MeasurePreserving.id _
  · exact DiamondRotation.preserving (LinearIsometryEquiv.neg ℝ)

def extWeight {M : ℕ} (e : V ⊕ J ≃ Site L) (δ : ℝ) : C((J → Spin),ℝ) :=
  ⟨fun t => ∏ j, DiamondGibbs.bias M δ (DiamondOutcome.reverse (e (.inr j)).2 (t j)),by
    have cb : Continuous (DiamondGibbs.bias M δ) := (DiamondGibbs.bias_continuous M).comp (continuous_const.prodMk continuous_id)
    apply continuous_finsetProd
    intro j _
    exact cb.comp ((DiamondOutcome.reverse_continuous (e (.inr j)).2).comp (continuous_apply j))⟩
theorem ext_pos (e : V ⊕ J ≃ Site L) (δ : ℝ) (s : J → Spin) : 0<extWeight (M := M) e δ s :=
  Finset.prod_pos fun j _ => DiamondGibbs.bias_pos ..

theorem cancellation (e : V ⊕ J ≃ Site L) (il : ∀ x, e (.inl x)=quotient L x.val) (δ : ℝ) (s : Site L → Spin) :
    energy L M δ s * correction M (fun x : V => x.val) δ (periodic L s)=
      energy L M 0 s * extWeight (M := M) e δ (outside e (rev s)) := by
  have weights : (∏ x, DiamondGibbs.bias M δ (s x))=
      (∏ x : V, DiamondGibbs.bias M δ (periodic L s x.val)) *
        ∏ j : J, DiamondGibbs.bias M δ (s (e (.inr j))) := by
    rw [←e.prod_comp,Fintype.prod_sum_type]; simp only [il,periodic,Function.comp_apply]
  have extw : extWeight (M := M) e δ (outside e (rev s))=∏ j : J, DiamondGibbs.bias M δ (s (e (.inr j))) := by
    apply Finset.prod_congr rfl
    intro j _
    exact congrArg (DiamondGibbs.bias M δ) (congrFun (rev_self s) (e (.inr j)))
  simp only [energy,weights,DiamondGibbs.bias_zero,Finset.prod_const_one,mul_one,extw]
  have h := correction_bias M (fun x : V => x.val) δ (periodic L s)
  linear_combination (∏ p : Cell L, ∏ j : Fin 4, kernel (s (p,false))
    (s (p+modCell L (DiamondWalk.offset j),true))^M)*(∏ j : J, DiamondGibbs.bias M δ (s (e (.inr j))))*h

def raw (e : V ⊕ J ≃ Site L) (δ : ℝ) : Observable M V :=
  reduced e (4*M) (vector (destinations L M)) (extWeight (M := M) e δ)

def scale (M L : ℕ) (V : Finset DiamondWalk.Site) (δ : ℝ) : ℝ :=
  (4*M+1:ℝ)^Fintype.card (Site L)*DiamondTorusLaw.Z L M δ*
    ∫ s, correction M (fun x : V => x.val) δ s ∂law L M δ

theorem scale_pos (M L : ℕ) (V : Finset DiamondWalk.Site) (δ : ℝ) : 0<scale M L V δ :=
  mul_pos (mul_pos (pow_pos (by positivity) _) (Z_pos ..)) (denominator_positive ..)

private def test (M : ℕ) (δ : ℝ) (f : C((V → Spin),ℂ)) : C(DiamondWalk.Site → Spin,ℂ) := by
  have hc := (continuous_correction M (fun x : V => x.val)).comp
    (continuous_const.prodMk continuous_id : Continuous (fun s : DiamondWalk.Site → Spin => (δ,s)))
  exact ⟨fun s => f (window V s)*(correction M (fun x : V => x.val) δ s:ℂ),
    (f.continuous.comp (window_cont V)).mul (Complex.continuous_ofReal.comp hc)⟩

private def integrand (M : ℕ) (e : V ⊕ J ≃ Site L) (δ : ℝ) (f : C((V → Spin),ℂ)) (s : Site L → Spin) :=
  (f (inside e s)*(extWeight (M := M) e δ (outside e s):ℂ))*((density (destinations L M))*povm (4*M) s).trace

private theorem continuous_integrand (M : ℕ) (e : V ⊕ J ≃ Site L) (δ : ℝ) (f : C((V → Spin),ℂ)) :
    Continuous (integrand M e δ f) := by
  have ct : Continuous (fun s : Site L → Spin => ((density (destinations L M))*povm (4*M) s).trace) := by
    have hp := povm_continuous (V := Site L) (4*M)
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,dotProduct]; fun_prop
  have hin : Continuous (inside e (A := Spin)) := continuous_pi fun x => continuous_apply (e (.inl x))
  have hout : Continuous (outside e (A := Spin)) := continuous_pi fun j => continuous_apply (e (.inr j))
  exact ((f.continuous.comp hin).mul (Complex.continuous_ofReal.comp
    ((extWeight (M := M) e δ).continuous.comp hout))).mul ct

private theorem pointwise (e : V ⊕ J ≃ Site L) (il : ∀ x, e (.inl x)=quotient L x.val)
    (δ : ℝ) (f : C((V → Spin),ℂ)) (s : Site L → Spin) :
    integrand M e δ f (rev s)=(4*M+1:ℂ)^Fintype.card (Site L)*((energy L M δ s:ℂ)*test M δ f (periodic L s)) := by
  have win : inside e (rev s)=window V (periodic L s) := by
    funext x
    change DiamondOutcome.reverse (e (.inl x)).2 (s (e (.inl x)))=_
    rw [il]
    rfl
  have E := congrArg Complex.ofReal (cancellation (M := M) e il δ s)
  simp only [Complex.ofReal_mul] at E
  have tr : ((density (destinations L M))*povm (4*M) (rev s)).trace=
      (4*M+1:ℂ)^Fintype.card (Site L)*(energy L M 0 s:ℂ) := physical L M s
  unfold integrand
  rw [tr,win]
  dsimp only [test,ContinuousMap.coe_mk]
  linear_combination -((4*M+1:ℂ)^Fintype.card (Site L))*(f (window V (periodic L s)))*E

private theorem scalar_normalize (k z r a : ℂ) (hz : z≠0) (hr : r≠0) :
    k*a=(k*z*r)*((a/z)/r) := by field_simp

theorem raw_test (e : V ⊕ J ≃ Site L) (il : ∀ x, e (.inl x)=quotient L x.val) (δ : ℝ) (f : C((V → Spin),ℂ)) :
    (raw (M := M) e δ * quant (areaV V) (povm (4*M)) f).trace =
      (scale M L V δ:ℂ)*observeC M V (law L M δ) δ f := by
  let F := integrand M e δ f
  have mp := @rev_preserving L
  have sub := integral_map mp.aemeasurable (continuous_integrand M e δ f).aestronglyMeasurable
  rw [mp.map_eq] at sub
  have start : (raw (M := M) e δ * quant (areaV V) (povm (4*M)) f).trace =
      ∫ s, F s ∂base L := reduced_test e (4*M) (vector (destinations L M)) (extWeight (M := M) e δ) f
  refine start.trans (sub.trans ?_)
  simp only [pointwise e il,integral_const_mul]
  rw [ratio]
  change _=(scale M L V δ:ℂ)*((∫ s, test M δ f s ∂law L M δ)/_)
  rw [complex_periodic]
  simp only [scale,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast,Complex.ofReal_ofNat]
  exact scalar_normalize _ _ _ _ (Complex.ofReal_ne_zero.mpr (Z_pos L M δ).ne')
    (Complex.ofReal_ne_zero.mpr (denominator_positive M (fun x : V => x.val) (law L M δ) δ).ne')

theorem realize (e : V ⊕ J ≃ Site L) (il : ∀ x, e (.inl x)=quotient L x.val) (δ : ℝ)
    (A : Observable M V) (kill : (raw e δ*A).trace=0) : realized M V A (law L M δ) δ := by
  let Q := (scale M L V δ)⁻¹ • raw (M := M) e δ
  have hit (f : C((V → Spin),ℂ)) : (Q*quant (areaV V) (povm (4*M)) f).trace=observeC M V (law L M δ) δ f := by
    simp only [Q,Matrix.smul_mul,Matrix.trace_smul,Complex.real_smul,Complex.ofReal_inv,raw_test e il,←mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (scale_pos M L V δ).ne'),one_mul]
  refine ⟨Q,(reduced_pos e _ _ _ (fun s => (ext_pos (M := M) e δ s).le)).smul (inv_pos.mpr (scale_pos ..)).le,?_,?_,hit⟩
  · simpa only [ContinuousMap.coe_one,Pi.one_def,product_identity,Matrix.mul_one,one] using hit 1
  · simp [Q,Matrix.smul_mul,Matrix.trace_smul,kill]

noncomputable def parts {I T : Type*} (u : I → T) (hu : Function.Injective u) :
    I ⊕ {x : T // x∉Set.range u} ≃ T := by
  classical
  exact ((Equiv.ofInjective u hu).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl (·∈Set.range u))

theorem finite_window (M L : ℕ) (V : Finset DiamondWalk.Site) (h : Function.Injective (fun x : V => quotient L x.val))
    (δ : ℝ) : realized M V 0 (law L M δ) δ := by
  classical
  let e := parts (fun x : V => quotient L x.val) h
  exact realize e (fun _ => rfl) δ 0 (by simp)

end
end AKLT.DiamondFiniteWindowState
