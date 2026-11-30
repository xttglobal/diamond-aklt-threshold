/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondRealBondSource
import AKLT.DiamondFinitePressure
import AKLT.DiamondPressureCurvature

/-! Cauchy control and the real pressure inequality give a uniform
upper bound tending to zero for the second cumulant per cell. -/
namespace AKLT.DiamondBondCurvatureLimit
open MeasureTheory Filter Metric DiamondStars DiamondComplexSource DiamondBondPressure DiamondRealBondSource
open DiamondTorusLaw DiamondFinitePressure
open scoped Topology
noncomputable section

def cumulant (L M : ℕ) (δ : ℝ) (i : Fin 3) (c : Cell L → Fin 4 → ℝ) :=
  ((4*M+2:ℝ)/4)^2*(∫ s, statistic δ i c s^2 ∂finiteLaw L M δ)-
    (1/4:ℝ)*(∫ s, cost M δ i c s ∂finiteLaw L M δ)

theorem height_cont (δ : ℝ) (i : Fin 3) : Continuous (DiamondSource.Y (Real.tanh δ) i) := by
  apply Continuous.div₀
  · unfold DiamondSource.slope; fun_prop
  · unfold DiamondSource.base; fun_prop
  · intro s
    have h := DiamondGibbs.denominator_pos δ s
    rw [DiamondSource.normalized_denominator] at h
    exact (pos_of_mul_pos_right h (Real.cosh_pos _).le).ne'

theorem cost_cont (M : ℕ) (δ : ℝ) (i : Fin 3) : Continuous (DiamondSource.J (4*M+2) (Real.tanh δ) i) := by
  unfold DiamondSource.J
  apply continuous_const.mul
  apply Continuous.sub _ ((height_cont δ i).pow 2)
  apply Continuous.div₀
  · unfold DiamondSource.accel; fun_prop
  · unfold DiamondSource.base; fun_prop
  · intro s
    have h := DiamondGibbs.denominator_pos δ s
    rw [DiamondSource.normalized_denominator] at h
    exact (pos_of_mul_pos_right h (Real.cosh_pos _).le).ne'

private theorem jets {L M : ℕ} {δ : ℝ} (hδ : 0<δ) (i : Fin 3) (c : Array L)
    {g : ℂ → ℂ} {r : ℝ} (hr : 0<r)
    (hd : ∀ z∈ball 0 r, HasDerivAt g (deriv (DiamondSourceJets.partition M δ i (profile c)) z /
      DiamondSourceJets.partition M δ i (profile c) z) z) :
    deriv g 0=0 ∧ (iteratedDeriv 2 g 0).re=cumulant L M δ i (realArray c) := by
  let a := profile c
  let μ := finiteLaw L M δ
  let F := DiamondSourceJets.partition M δ i a
  let U := DiamondSourceJets.tilted M δ i a
  let G := DiamondSourceJets.exponent M (DiamondSourceJets.first δ i) a
  let H := DiamondSourceJets.exponent M (DiamondSourceJets.second δ i) a
  let dF (z : ℂ) := ∫ s, U z s * G z s ∂μ
  obtain ⟨r₁,hr₁,valid⟩ := uniform_disk M hδ i
  have d (z : ℂ) (hz : z∈ball 0 r₁) := DiamondSourceJets.derivatives M δ i a
    (fun w hw => (valid w hw).1) hz
  have u (s) : U 0 s=1 := (jets_zero M δ i a s).1
  have v (s) : G 0 s=(linear M δ i a s:ℂ) := (jets_zero M δ i a s).2.1
  have w (s) : H 0 s=(curvature M δ i a s:ℂ) := (jets_zero M δ i a s).2.2
  have zero : F 0=1 := by change (∫ s, U 0 s ∂μ)=1; simp [u]
  have first : dF 0=0 := by
    simp only [dF,u,v,one_mul,integral_complex_ofReal,a,linear_stat,integral_const_mul,μ,statistic_zero,mul_zero,Complex.ofReal_zero]
  have eq : deriv g =ᶠ[𝓝 0] (fun z => dF z/F z) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr),isOpen_ball.mem_nhds (mem_ball_self hr₁)] with z hz hz'
    exact (hd z hz).deriv.trans (congrArg (fun a => a/F z) (d z hz').1.deriv)
  let dd := ∫ s, U 0 s*(G 0 s^2+H 0 s) ∂μ
  have df₀ : HasDerivAt F (dF 0) 0 := (d 0 (mem_ball_self hr₁)).1
  have dd₀ : HasDerivAt dF dd 0 := (d 0 (mem_ball_self hr₁)).2
  have md : HasDerivAt (fun z => dF z/F z) ((dd*F 0-dF 0*dF 0)/(F 0)^2) 0 :=
    dd₀.div df₀ (by rw [zero]; exact one_ne_zero)
  refine ⟨by rw [eq.eq_of_nhds,first,zero,zero_div],?_⟩
  rw [iteratedDeriv_succ,iteratedDeriv_one,eq.deriv_eq,md.deriv]
  simp only [dd,u,v,w,one_mul,first,zero,one_pow,mul_one,zero_mul,sub_zero,div_one,
    ←Complex.ofReal_pow,←Complex.ofReal_add,integral_complex_ofReal,Complex.ofReal_re,a,linear_stat,curvature_cost]
  let K := (4*M+2:ℝ)/4
  let Y := statistic δ i (realArray c)
  let J := cost M δ i (realArray c)
  have yc : Continuous Y := by
    unfold Y statistic
    exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun j _ => continuous_const.mul
      (((height_cont δ i).comp (continuous_apply (p,false))).sub ((height_cont δ i).comp (continuous_apply (dst L p j,true))))
  have jc : Continuous J := by
    unfold J cost
    exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun j _ => continuous_const.mul
      (((cost_cont M δ i).comp (continuous_apply (p,false))).add ((cost_cont M δ i).comp (continuous_apply (dst L p j,true))))
  change (∫ s, (-((4*M+2:ℕ):ℝ)/4*Y s)^2+ -(1/4:ℝ)*J s ∂μ)=_
  simp_rw [mul_pow]
  have cy : Continuous (fun s => (-((4*M+2:ℕ):ℝ)/4)^2*(Y s)^2) := continuous_const.mul (yc.pow 2)
  have cj : Continuous (fun s => -(1/4:ℝ)*J s) := continuous_const.mul jc
  rw [integral_add (cy.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (cj.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),integral_const_mul,integral_const_mul]
  unfold cumulant
  push_cast
  dsimp only [μ,Y,J]
  ring

theorem cap (M : ℕ) {δ : ℝ} (hδ : 0<δ) (i : Fin 3) (η : ℝ) (hη : 0<η) :
    ∀ᶠ L : ℕ in atTop, ∀ c : Array L, cumulant L M δ i (realArray c)≤η*size L := by
  obtain ⟨r,B,hr,hB,control⟩ := controlled M hδ i
  obtain ⟨e,he,dom⟩ := domination M δ i
  let R := min (r/2) 1
  have hR : 0<R := lt_min (by positivity) zero_lt_one
  let t := min (R/2) (η*R^3/(32*B))
  have ht : 0<t := lt_min (by positivity) (by positivity)
  have small : t≤R/2 := min_le_left ..
  have t1 : t≤1 := by have := min_le_right (r/2) 1; dsimp [R] at *; linarith
  have lim := he.eventually_lt tendsto_const_nhds (by positivity : (0:ℝ)<η*t^2/4)
  filter_upwards [lim] with L hL
  intro c
  obtain ⟨g,g0,dg,exp,coeff⟩ := control L (profile c)
  obtain ⟨first,second⟩ := jets hδ i c hr dg
  let N := size L
  have hN : 0<N := Nat.cast_pos.mpr Fintype.card_pos
  have vol : (Fintype.card (Site L):ℝ)=2*N := by simp [N,size,Site,Fintype.card_prod,mul_comm]
  have Rr : R≤r/2 := min_le_left ..
  have est := DiamondPressureCurvature.second_bound hR (show 0≤4*B*N by positivity) ht small
    (fun z hz => (dg z (ball_subset_ball (by linarith : R≤r) hz)).differentiableAt.differentiableWithinAt)
    g0 first (fun n => (coeff n).trans (by
      rw [vol]
      have h := pow_le_pow_left₀ hR.le Rr n
      apply (div_le_div_iff₀ (pow_pos (by positivity) n) (pow_pos hR n)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left h (by positivity : 0≤(n.factorial:ℝ)*(4*B*N))]))
  rw [second] at est
  let ct : Array L := fun p j => ⟨t*(c p j).val,abs_le.mp (by
    rw [abs_mul,abs_of_pos ht]; exact (mul_le_of_le_one_right ht.le (abs_le.mpr (c p j).property)).trans t1)⟩
  let Zt := DiamondConstantSource.sourceIntegral L M δ i (realArray ct)
  let Z0 := DiamondTorusLaw.Z L M δ
  have z0 : 0<Z0 := Z_pos ..
  have nonneg : 0≤Zt := integral_nonneg (fun s => Finset.prod_nonneg (fun p _ => Finset.prod_nonneg
    (fun j _ => mul_nonneg (pow_nonneg (kernel_nonneg ..) _) (mul_nonneg (DiamondConstantSource.endpoint_pos ..).le
      (DiamondConstantSource.endpoint_pos ..).le))))
  have inr : (t:ℂ)∈ball (0:ℂ) r := mem_ball_zero_iff.mpr (by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]; linarith)
  have exp' : Complex.exp (g t)=(Zt/Z0:ℝ) := (exp _ inr).trans (real_partition M δ i c t)
  have ratio : 0<Zt/Z0 := lt_of_le_of_ne (div_nonneg nonneg z0.le) (fun h =>
    (Complex.exp_ne_zero (g t)) (by rw [exp',←h,Complex.ofReal_zero]))
  have re : (g t).re=Real.log Zt-Real.log Z0 := by
    rw [←Real.log_div ((div_pos_iff_of_pos_right z0).mp ratio).ne' z0.ne',←Real.log_exp (g t).re,
      ←Complex.norm_exp,exp',Complex.norm_real,Real.norm_eq_abs,abs_of_pos ratio]
  have p := dom L ct
  change Real.log Zt/N≤Real.log Z0/N+e L at p
  have p' := (div_le_iff₀ hN).mp p
  rw [add_mul,div_mul_cancel₀ _ hN.ne'] at p'
  have tr := (le_div_iff₀ (show 0<32*B by positivity)).mp (min_le_right (R/2) (η*R^3/(32*B)))
  change t*(32*B)≤η*R^3 at tr
  have rem : 2*(4*B*N)*(t/R)^3≤N*η*t^2/4 := by
    rw [div_pow]
    field_simp [hR.ne']
    linarith only [tr]
  rw [re] at est
  apply le_of_mul_le_mul_right (a := t^2) _ (sq_pos_of_pos ht)
  linarith only [est,rem,p',mul_le_mul_of_nonneg_right hL.le hN.le]

end
end AKLT.DiamondBondCurvatureLimit
