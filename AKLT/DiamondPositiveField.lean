/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondTorusMeans
import AKLT.DiamondSource
import AKLT.DiamondRotation

/-! The sign of the zero-field axial moment is selected by the positive
field. Comparing a finite configuration with its global antipode gives
a volume-uniform lower bound tending to zero as the field is removed. -/
namespace AKLT.DiamondPositiveField
open MeasureTheory DiamondStars DiamondTorusLaw DiamondGibbs Filter
open scoped Topology
noncomputable section

def opposite (s : Spin) : Spin := DiamondRotation.act (LinearIsometryEquiv.neg ℝ) s
private theorem opp (s : Spin) : opposite (opposite s)=s := Subtype.ext (neg_neg _)
private theorem opp_coord (s : Spin) (i : Fin 3) : (opposite s).val i= -s.val i := rfl
private theorem opp_kernel (s t : Spin) : kernel (opposite s) (opposite t)=kernel s t := by
  simp [kernel,opposite,DiamondRotation.act]

def score (M : ℕ) (δ : ℝ) (s : Spin) := Real.log (bias M δ s)-Real.log (bias M δ (opposite s))
theorem score_cont (M : ℕ) (δ : ℝ) : Continuous (score M δ) := by
  have h := ((bias_continuous M).comp (continuous_const.prodMk continuous_id)).log
    (fun s => (bias_pos M δ s).ne')
  exact h.sub (h.comp (DiamondRotation.act_continuous _))

theorem comparison (L M : ℕ) (δ : ℝ) (x : Site L) : 0≤∫ s : Site L → Spin, score M δ (s x) ∂finiteLaw L M δ := by
  letI : IsProbabilityMeasure (base L) := by unfold base; infer_instance
  let R (s : Site L → Spin) := opposite ∘ s
  let W (s : Site L → Spin) := ∏ v, bias M δ (s v)
  let S (s : Site L → Spin) := ∑ v, score M δ (s v)
  let F (s : Site L → Spin) := energy L M δ s*S s
  have wp (s : Site L → Spin) : 0<W s := Finset.prod_pos fun v _ => bias_pos ..
  have anti (s : Site L → Spin) : S (R s)= -S s := by
    simp [S,R,score,opp,Finset.sum_sub_distrib]
  have logw (s : Site L → Spin) : S s=Real.log (W s)-Real.log (W (R s)) := by
    simp [S,W,R,score,Finset.sum_sub_distrib,Real.log_prod (fun v _ => (bias_pos ..).ne')]
  have ev (s : Site L → Spin) : energy L M δ s=energy L M 0 s*W s := by simp [energy,W]
  have even (s : Site L → Spin) : energy L M 0 (R s)=energy L M 0 s := by
    simp [R,energy,opp_kernel]
  have point (s : Site L → Spin) : 0≤F s+F (R s) := by
    have sign : 0≤(W s-W (R s))*S s := by
      rw [logw]
      rcases le_total (W (R s)) (W s) with h|h
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.log_le_log (wp _) h))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (Real.log_le_log (wp _) h))
    have bound := mul_nonneg (energy_nonneg L M 0 s) sign
    simp only [F,ev,even,anti]
    linarith only [bound]
  have cS : Continuous S := continuous_finsetSum _ (fun v _ => (score_cont M δ).comp (continuous_apply v))
  have cF : Continuous F := (energy_continuous ..).mul cS
  have cR : Continuous R := continuous_pi fun v => (DiamondRotation.act_continuous _).comp (continuous_apply v)
  have mp : MeasurePreserving R (base L) (base L) :=
    measurePreserving_pi _ _ (fun v => DiamondRotation.preserving (LinearIsometryEquiv.neg ℝ))
  have sub := integral_map mp.aemeasurable cF.aestronglyMeasurable
  rw [mp.map_eq] at sub
  have integ := integral_nonneg (μ := base L) (f := fun s => F s+F (R s)) point
  have co : Continuous (fun s => F (R s)) := cF.comp cR
  rw [integral_add (cF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (co.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),←sub] at integ
  have total : 0≤∫ s, S s ∂finiteLaw L M δ := by
    rw [finite_expect]
    exact div_nonneg (by change 0≤∫ s, F s ∂base L; linarith only [integ]) (Z_pos ..).le
  unfold S at total
  have ci (v : Site L) : Continuous (fun s : Site L → Spin => score M δ (s v)) := (score_cont M δ).comp (continuous_apply v)
  rw [integral_finsetSum _ (fun v _ => (ci v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at total
  have eq (v : Site L) : (∫ s : Site L → Spin, score M δ (s v) ∂finiteLaw L M δ)=
      ∫ s : Site L → Spin, score M δ (s x) ∂finiteLaw L M δ :=
    (DiamondTorusMeans.finite L M δ _ v).trans (DiamondTorusMeans.finite L M δ _ x).symm
  rw [Finset.sum_congr rfl (fun v _ => eq v),Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at total
  exact nonneg_of_mul_nonneg_right total (Nat.cast_pos.mpr Fintype.card_pos)

private theorem score_upper (M : ℕ) {δ : ℝ} (hδ : 0<δ) (s : Spin) :
    let k := Real.tanh δ
    score M δ s ≤ (4*M+2:ℝ)*(2*k*s.val 2+k^2/(1-k)) := by
  let k := Real.tanh δ
  have hk : 0<k := by rw [show k=Real.sinh δ/Real.cosh δ from Real.tanh_eq_sinh_div_cosh _]; exact div_pos (Real.sinh_pos_iff.mpr hδ) (Real.cosh_pos _)
  have lt : k<1 := Real.tanh_lt_one _
  let x := k*s.val 2
  have hx : |x|≤k := by rw [abs_mul,abs_of_pos hk]; exact mul_le_of_le_one_right hk.le (DiamondSource.coord_bound s 2)
  have xlo : 0<1+x := by linarith [(abs_le.mp hx).1]
  have xhi : 0<1-x := by linarith [(abs_le.mp hx).2]
  have a := Real.log_le_sub_one_of_pos xlo
  have b := Real.log_le_sub_one_of_pos (inv_pos.mpr xhi)
  rw [Real.log_inv] at b
  have inv : (1-x)⁻¹-1=x+x^2/(1-x) := by field_simp [xhi.ne']; ring
  have sq : x^2≤k^2 := (sq_le_sq).mpr (by simpa [abs_of_pos hk] using hx)
  have rest := div_le_div₀ (sq_nonneg k) sq (sub_pos.mpr lt) (by linarith [(abs_le.mp hx).2] : 1-k≤1-x)
  have id : score M δ s=(4*M+2:ℝ)*(Real.log (1+x)-Real.log (1-x)) := by
    simp only [score,bias,Real.log_inv,Real.log_pow,DiamondSource.normalized_denominator,
      DiamondSource.base,opp_coord,mul_neg,sub_neg_eq_add]
    change -(_*Real.log (Real.cosh δ*(1-x)))+_*Real.log (Real.cosh δ*(1+x))=_
    rw [Real.log_mul (Real.cosh_pos _).ne' xhi.ne',Real.log_mul (Real.cosh_pos _).ne' xlo.ne']
    push_cast
    ring
  rw [id]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_assoc 2]
  change _≤2*x+k^2/(1-k)
  linarith only [a,b,inv,rest]

private theorem scalar_lower (a k m : ℝ) (ha : 0<a) (hk : 0<k) (lt : k<1)
    (h : 0≤a*(2*k*m+k^2/(1-k))) : -k/(2*(1-k))≤m := by
  have t := nonneg_of_mul_nonneg_right h ha
  have d := sub_pos.mpr lt
  apply (div_le_iff₀ (mul_pos (by norm_num) d)).mpr
  apply (mul_le_mul_iff_of_pos_right hk).mp
  have q := mul_nonneg t d.le
  rw [add_mul,div_mul_cancel₀ _ d.ne'] at q
  linarith only [q]

theorem finite_lower (L M : ℕ) {δ : ℝ} (hδ : 0<δ) (x : Site L) :
    -(Real.tanh δ)/(2*(1-Real.tanh δ)) ≤ ∫ s : Site L → Spin, (s x).val 2 ∂finiteLaw L M δ := by
  let k := Real.tanh δ
  have hk : 0<k := by
    change 0<Real.tanh δ
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hδ) (Real.cosh_pos _)
  have lt : k<1 := Real.tanh_lt_one _
  have hc : Continuous (fun s : Site L → Spin => (s x).val 2) := by fun_prop
  have int {g : (Site L → Spin) → ℝ} (h : Continuous g) :=
    h.integrable_of_hasCompactSupport (μ := (finiteLaw L M δ : Measure _)) (HasCompactSupport.of_compactSpace _)
  let μ : Measure (Site L → Spin) := finiteLaw L M δ
  let X (s : Site L → Spin) := (s x).val 2
  have Xint : Integrable (fun s => (2*k)*X s) μ := int (continuous_const.mul hc)
  have cu : Continuous (fun s : Site L → Spin => (4*M+2:ℝ)*(2*k*(s x).val 2+k^2/(1-k))) :=
    continuous_const.mul ((continuous_const.mul hc).add continuous_const)
  have ci : Continuous (fun s : Site L → Spin => score M δ (s x)) := (score_cont M δ).comp (continuous_apply x)
  have le := (comparison L M δ x).trans (integral_mono (int ci) (int cu) (fun s => score_upper M hδ (s x)))
  change 0≤∫ s : Site L → Spin, (4*M+2:ℝ)*(2*k*(s x).val 2+k^2/(1-k)) ∂finiteLaw L M δ at le
  rw [integral_const_mul,integral_add Xint (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at le
  exact scalar_lower _ k _ (by positivity) hk lt le

end
end AKLT.DiamondPositiveField
