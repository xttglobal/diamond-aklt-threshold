/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondBondPressure
import AKLT.DiamondConstantSource
import AKLT.DiamondTorusMeans

/-! The real restriction of the holomorphic endpoint source is precisely
the ordinary torus partition with opposite rapidities at the ends of
each labelled bond. Its linear expectation vanishes on every torus. -/
namespace AKLT.DiamondRealBondSource
open MeasureTheory DiamondStars DiamondTorusLaw DiamondComplexSource DiamondConstantSource
open DiamondLorentz DiamondBondPressure
noncomputable section
variable {L : ℕ}
abbrev Array (L : ℕ) := Cell L → Fin 4 → Set.Icc (-1:ℝ) 1
def dst (L : ℕ) (p : Cell L) (j : Fin 4) := p+modCell L (DiamondWalk.offset j)
def profile (c : Array L) (x : Site L) (j : Fin 4) : Set.Icc (-1:ℝ) 1 :=
  if x.2 then ⟨-(c (x.1-modCell L (DiamondWalk.offset j)) j).val,by
    have h := (c (x.1-modCell L (DiamondWalk.offset j)) j).property
    constructor <;> linarith [h.1,h.2]⟩ else c x.1 j

private def den (δ : ℝ) (i : Fin 3) (b : ℝ) (s : Spin) :=
  D i b s*DiamondGibbs.denominator δ (boost i b s)
private theorem den_pos (δ : ℝ) (i : Fin 3) (b : ℝ) (s : Spin) : 0<den δ i b s :=
  mul_pos (Dpos ..) (DiamondGibbs.denominator_pos ..)

private theorem real_ratio (δ : ℝ) (i : Fin 3) (j : Fin 4) (t : ℝ) (a : Profile) (s : Spin) :
    ratio δ i j (t,a,s)=(den δ i (t*(a j).val) s/DiamondGibbs.denominator δ s:ℝ) := by
  let k := Real.tanh δ
  have hb : DiamondSource.base k s≠0 := by
    have h := DiamondGibbs.denominator_pos δ s
    rw [DiamondSource.normalized_denominator] at h
    exact (pos_of_mul_pos_right h (Real.cosh_pos _).le).ne'
  rw [den,source_transform,DiamondSource.normalized_denominator]
  simp only [ratio,←Complex.ofReal_mul,←Complex.ofReal_sinh,←Complex.ofReal_cosh,←Complex.ofReal_one,
    ←Complex.ofReal_sub,←Complex.ofReal_add]
  congr 1
  unfold DiamondSource.denominator
  change DiamondSource.base (Real.tanh δ) s≠0 at hb
  field_simp [(Real.cosh_pos δ).ne',hb] <;> ring

theorem endpoint_weight (M : ℕ) (δ : ℝ) (i : Fin 3) (t : ℝ) (a : Profile) (s : Spin) :
    weight M δ i (t,a,s)=(∏ j, endpoint M δ i (t*(a j).val) s:ℝ) := by
  let d := DiamondGibbs.denominator δ s
  let u (j : Fin 4) := den δ i (t*(a j).val) s
  let A : ℝ := (4*M+2:ℕ)
  have dl : 0<d := DiamondGibbs.denominator_pos ..
  have ul (j : Fin 4) : 0<u j := den_pos ..
  have h (j : Fin 4) : Complex.log (ratio δ i j (t,a,s))=
      ((Real.log (u j)-Real.log d:ℝ):ℂ) := by
    rw [real_ratio,←Complex.ofReal_log (div_pos (ul j) dl).le,Real.log_div (ul j).ne' dl.ne']
  have bias : DiamondGibbs.bias M δ s=Real.exp (-A*Real.log d) := by
    rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log dl]
    rfl
  have scalar : -((4*M+2:ℕ):ℂ)/4=((-A/4:ℝ):ℂ) := by simp [A]
  unfold weight
  simp only [scalar]
  simp only [h,DiamondTorusNetwork.biased,ContinuousMap.coe_mk,bias,←Complex.ofReal_sum,
    ←Complex.ofReal_neg,←Complex.ofReal_ofNat,←Complex.ofReal_div,←Complex.ofReal_mul,←Complex.ofReal_exp]
  apply congrArg Complex.ofReal
  change Real.exp (-A*Real.log d)*Real.exp (-A/4*∑ j, (Real.log (u j)-Real.log d))=
    ∏ j, Real.exp (-A/4*Real.log (u j))
  rw [←Real.exp_add,←Real.exp_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,←Finset.mul_sum]
  congr 1
  norm_num
  ring

private theorem product_pairs {K : Type*} [CommMonoid K] (c : Array L)
    (f : Site L → ℝ → K) :
    (∏ x : Site L, ∏ j, f x ((profile c x j).val)) =
    ∏ p : Cell L, ∏ j : Fin 4, f (p,false) (c p j).val*f (dst L p j,true) (-(c p j).val) := by
  conv_lhs => rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_bool,profile,Bool.false_eq_true,if_false,if_true,
    Finset.prod_mul_distrib]
  have perm (j : Fin 4) : (∏ p : Cell L, f (p,true) (-(c (p-modCell L (DiamondWalk.offset j)) j).val))=
      ∏ p, f (dst L p j,true) (-(c p j).val) := by
    rw [←Equiv.prod_comp (Equiv.addRight (modCell L (DiamondWalk.offset j))) (fun p : Cell L =>
      f (p,true) (-(c (p-modCell L (DiamondWalk.offset j)) j).val))]
    simp [dst]
  have re : (∏ p : Cell L, ∏ j, f (p,true) (-(c (p-modCell L (DiamondWalk.offset j)) j).val))=
      ∏ p, ∏ j, f (dst L p j,true) (-(c p j).val) := by
    rw [Finset.prod_comm]; simp_rw [perm]; rw [Finset.prod_comm]
  rw [re]
  ac_rfl

theorem real_partition (M : ℕ) (δ : ℝ) (i : Fin 3) (c : Array L) (t : ℝ) :
    DiamondSourceJets.partition M δ i (profile c) t =
      ((sourceIntegral L M δ i (fun p j => t*(c p j).val)/DiamondTorusLaw.Z L M δ:ℝ):ℂ) := by
  rw [source_integral,Complex.ofReal_div]
  congr 1
  unfold sourceIntegral
  rw [←integral_complex_ofReal]
  apply integral_congr_ae
  apply ae_of_all
  intro s
  simp only [endpoint_weight,←Complex.ofReal_pow,←Complex.ofReal_prod,←Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [product_pairs c (fun x b => endpoint M δ i (t*b) (s x))]
  simp only [DiamondSlabTransfer.pairWeight,multiplier,ContinuousMap.coe_mk,Finset.prod_mul_distrib,
    mul_neg,dst]
  ring

def statistic (δ : ℝ) (i : Fin 3) (c : Cell L → Fin 4 → ℝ) (s : Site L → Spin) :=
  ∑ p, ∑ j, c p j*(DiamondSource.Y (Real.tanh δ) i (s (p,false))-
    DiamondSource.Y (Real.tanh δ) i (s (dst L p j,true)))

def cost (M : ℕ) (δ : ℝ) (i : Fin 3) (c : Cell L → Fin 4 → ℝ) (s : Site L → Spin) :=
  ∑ p, ∑ j, (c p j)^2*(DiamondSource.J (4*M+2) (Real.tanh δ) i (s (p,false))+
    DiamondSource.J (4*M+2) (Real.tanh δ) i (s (dst L p j,true)))

private theorem sum_pairs (c : Array L) (f : Site L → ℝ → ℝ) :
    (∑ x : Site L, ∑ j, f x ((profile c x j).val))=
      ∑ p : Cell L, ∑ j : Fin 4, (f (p,false) (c p j).val+f (dst L p j,true) (-(c p j).val)) := by
  simpa using congrArg Multiplicative.toAdd (product_pairs c (K := Multiplicative ℝ)
    (fun x b => Multiplicative.ofAdd (f x b)))

theorem linear_stat (M : ℕ) (δ : ℝ) (i : Fin 3) (c : Array L) (s : Site L → Spin) :
    linear M δ i (profile c) s= -((4*M+2:ℕ):ℝ)/4*statistic δ i (fun p j => (c p j).val) s := by
  unfold linear statistic
  rw [sum_pairs c (fun x b => b*DiamondSource.Y (Real.tanh δ) i (s x))]
  simp only [mul_sub,neg_mul,sub_eq_add_neg,mul_add,mul_neg]
theorem curvature_cost (M : ℕ) (δ : ℝ) (i : Fin 3) (c : Array L) (s : Site L → Spin) :
    curvature M δ i (profile c) s= -(1/4:ℝ)*cost M δ i (fun p j => (c p j).val) s := by
  unfold curvature cost
  rw [sum_pairs c (fun x b => b^2*DiamondSource.J (4*M+2) (Real.tanh δ) i (s x))]
  simp [mul_add]

theorem statistic_zero (M : ℕ) (δ : ℝ) (i : Fin 3) (c : Cell L → Fin 4 → ℝ) :
    (∫ s, statistic δ i c s ∂finiteLaw L M δ)=0 := by
  let Y := DiamondSource.Y (Real.tanh δ) i
  have hn (s : Spin) : DiamondSource.base (Real.tanh δ) s≠0 := by
    have h := DiamondGibbs.denominator_pos δ s
    rw [DiamondSource.normalized_denominator] at h
    exact (pos_of_mul_pos_right h (Real.cosh_pos _).le).ne'
  have hc : Continuous Y := by unfold Y DiamondSource.Y DiamondSource.base DiamondSource.slope at *; fun_prop
  have int {f : (Site L → Spin) → ℝ} (hf : Continuous f) :=
    hf.integrable_of_hasCompactSupport (μ := (finiteLaw L M δ : Measure _)) (HasCompactSupport.of_compactSpace _)
  unfold statistic
  change (∫ s : Site L → Spin, ∑ p, ∑ j, c p j*(Y (s (p,false))-Y (s (dst L p j,true))) ∂finiteLaw L M δ)=0
  let F (p : Cell L) (j : Fin 4) (s : Site L → Spin) := c p j*(Y (s (p,false))-Y (s (dst L p j,true)))
  have cy (v : Site L) : Continuous (fun s : Site L → Spin => Y (s v)) := hc.comp (continuous_apply v)
  have cf (p j) : Continuous (F p j) := continuous_const.mul ((cy _).sub (cy _))
  have edge (p j) : (∫ s, F p j s ∂finiteLaw L M δ)=0 := by
    unfold F
    rw [integral_const_mul,integral_sub (int (cy _)) (int (cy _)),
      DiamondTorusMeans.finite L M δ Y (p,false),DiamondTorusMeans.finite L M δ Y (dst L p j,true),sub_self,mul_zero]
  change (∫ s, ∑ p, ∑ j, F p j s ∂finiteLaw L M δ)=0
  rw [integral_finsetSum _ (fun p _ => int (continuous_finsetSum _ fun j _ => cf p j))]
  simp only [integral_finsetSum _ (fun j _ => int (cf _ j)),edge,Finset.sum_const_zero]

end
end AKLT.DiamondRealBondSource
