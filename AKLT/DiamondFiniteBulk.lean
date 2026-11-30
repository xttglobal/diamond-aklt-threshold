/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondFourierBulk
import AKLT.DiamondTorusMeans

/-! Positive field controls the bulk variance of arbitrary linear
statistics by their squared coefficient sum. The constant can depend
on the field and the single-site function, and is uniform in the torus. -/
namespace AKLT.DiamondFiniteBulk
open MeasureTheory DiamondStars DiamondTorusLaw DiamondBulkProbe DiamondFourierBulk
noncomputable section

def mean (L M : ℕ) (δ : ℝ) (U : C(Spin,ℝ)) := ∫ s : Site L → Spin, U (s (0,false)) ∂finiteLaw L M δ
def centered (L M : ℕ) (δ : ℝ) (U : C(Spin,ℝ)) (x : Site L) : C((Site L → Spin),ℝ) :=
  ⟨fun s => U (s x)-mean L M δ U,(U.continuous.comp (continuous_apply x)).sub continuous_const⟩

theorem integrate_center {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (f : C(X,ℝ)) :
    (∫ s, (f s-(∫ x, f x ∂μ))^2 ∂μ)=(∫ s, (f s)^2 ∂μ)-(∫ s, f s ∂μ)^2 := by
  let a := ∫ x, f x ∂μ
  have eq (s) : (f s-a)^2=f s^2-(2*a)*f s+a^2 := by ring
  have int {g : X → ℝ} (h : Continuous g) := h.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  change (∫ s, (f s-a)^2 ∂μ)=_
  simp_rw [eq]
  rw [integral_add (int (by fun_prop)) (integrable_const _),integral_sub (int (by fun_prop)) (int (by fun_prop)),
    integral_const_mul,integral_const,probReal_univ,one_smul]
  dsimp only [a]; ring

private theorem one (M : ℕ) {δ : ℝ} (hδ : 0<δ) (U : C(Spin,ℝ)) :
    ∃ K : ℝ, 0≤K ∧ ∀ L (b : Bool) (f : Cell L → ℝ),
      (∫ s, (∑ x, f x*centered L M δ U (x,b) s)^2 ∂finiteLaw L M δ)≤K*∑ x, (f x)^2 := by
  obtain ⟨C,hC,raw⟩ := volume_variance M hδ U
  refine ⟨4*C,by positivity,?_⟩
  intro L b f
  let μ := finiteLaw L M δ
  let N := (Fintype.card (Cell L):ℝ)
  let u (x : Cell L) : C((Site L → Spin),ℂ) := ⟨fun s => (centered L M δ U (x,b) s:ℂ),
    Complex.continuous_ofReal.comp (centered L M δ U (x,b)).continuous⟩
  have int {g : (Site L → Spin) → ℝ} (h : Continuous g) :=
    h.integrable_of_hasCompactSupport (μ := (μ : Measure _)) (HasCompactSupport.of_compactSpace _)
  have size : (Fintype.card (Site L):ℝ)=2*N := by simp [N,Site,mul_comm,Fintype.card_prod]
  have capped (a : Cell L → Coeff) : (∫ s, (∑ x, (a x).val*centered L M δ U (x,b) s)^2 ∂μ)≤C*(2*N) := by
    let z : Coeff := ⟨0,by norm_num⟩
    let W (v : Site L) := if v.2=b then a v.1 else z
    let F : C((Site L → Spin),ℝ) := ⟨fun s => ∑ x, (a x).val*U (s (x,b)),by fun_prop⟩
    have obs (s : Site L → Spin) : observable L W U s=F s := by
      cases b <;> simp [observable,W,z,F,Fintype.sum_prod_type,Fintype.sum_bool]
    have av : (∫ s, F s ∂μ)=∑ x, (a x).val*mean L M δ U := by
      change (∫ s : Site L → Spin, ∑ x, (a x).val*U (s (x,b)) ∂μ)=_
      rw [integral_finsetSum _ (fun x _ => int (by fun_prop))]
      simp only [integral_const_mul,DiamondTorusMeans.finite,mean,μ]
    have cmp (s : Site L → Spin) : (∑ x, (a x).val*centered L M δ U (x,b) s)=F s-∫ t,F t ∂μ := by
      rw [av]
      simp [centered,F,mul_sub,Finset.sum_sub_distrib]
    simp_rw [cmp,integrate_center]
    simpa only [obs,size,μ] using raw L W
  have mode (χ : AddChar (Cell L) ℂ) : (∫ s, Complex.normSq (fourier (fun x => u x s) χ) ∂μ)≤N*(4*C) := by
    let r (x : Cell L) : Coeff := ⟨(χ x).re,abs_le.mp ((Complex.abs_re_le_norm _).trans_eq (χ.norm_apply x))⟩
    let t (x : Cell L) : Coeff := ⟨(χ x).im,abs_le.mp ((Complex.abs_im_le_norm _).trans_eq (χ.norm_apply x))⟩
    have eq (s : Site L → Spin) : Complex.normSq (fourier (fun x => u x s) χ)=
        (∑ x, (r x).val*centered L M δ U (x,b) s)^2+(∑ x, (t x).val*centered L M δ U (x,b) s)^2 := by
      simp [DiamondFourierBulk.fourier,u,r,t,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,sq]
    simp_rw [eq]
    rw [integral_add (int (by fun_prop)) (int (by fun_prop))]
    linarith only [capped r,capped t]
  let g (x : Cell L) := (f x:ℂ)
  have invariant (t : Cell L) : (∫ s, Complex.normSq (shiftedSum g (fun x => u x s) t) ∂μ)=
      ∫ s, Complex.normSq (∑ x, g x*u x s) ∂μ := by
    exact finite_shift_invariant L M δ t (fun s => Complex.normSq (∑ x, g x*u x s))
  have e := linear_bound (μ : Measure _) u g (4*C) mode invariant
  simpa only [g,u,ContinuousMap.coe_mk,←Complex.ofReal_mul,←Complex.ofReal_sum,Complex.normSq_ofReal,←sq,μ] using e

set_option maxHeartbeats 600000 in
theorem estimate (M : ℕ) {δ : ℝ} (hδ : 0<δ) (U : C(Spin,ℝ)) :
    ∃ K : ℝ, 0≤K ∧ ∀ L (f : Site L → ℝ),
      (∫ s, (∑ x, f x*centered L M δ U x s)^2 ∂finiteLaw L M δ)≤K*∑ x, (f x)^2 := by
  obtain ⟨C,hC,bound⟩ := one M hδ U
  refine ⟨2*C,by positivity,?_⟩
  intro L f
  let F (b : Bool) : C((Site L → Spin),ℝ) := ⟨fun s => ∑ p : Cell L, f (p,b)*centered L M δ U (p,b) s,by fun_prop⟩
  have split (s) : (∑ x, f x*centered L M δ U x s)=F false s+F true s := by
    simp only [F,ContinuousMap.coe_mk,Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_add_distrib] <;> ac_rfl
  have int {g : (Site L → Spin) → ℝ} (h : Continuous g) :=
    h.integrable_of_hasCompactSupport (μ := (finiteLaw L M δ : Measure _)) (HasCompactSupport.of_compactSpace _)
  simp_rw [split]
  have e := integral_mono (int (by fun_prop)) (int (by fun_prop))
    (fun s : Site L → Spin => by nlinarith [sq_nonneg (F false s-F true s)] :
      ∀ s, (F false s+F true s)^2≤2*((F false s)^2+(F true s)^2))
  rw [integral_const_mul,integral_add (int (by fun_prop)) (int (by fun_prop))] at e
  apply e.trans
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Finset.sum_add_distrib]
  dsimp only [F,ContinuousMap.coe_mk]
  linarith only [bound L false (fun p => f (p,false)),bound L true (fun p => f (p,true))]

end
end AKLT.DiamondFiniteBulk
