/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondProductBoost
import AKLT.DiamondTorusLaw
import AKLT.DiamondSlabTransfer

/-! A constant real bond source has exactly the unperturbed partition
at positive bias, on every regular ordinary torus and in every axis. -/
namespace AKLT.DiamondConstantSource
open MeasureTheory DiamondStars DiamondLorentz DiamondProductBoost DiamondTorusLaw
noncomputable section

def endpoint (M : ℕ) (δ : ℝ) (i : Fin 3) (b : ℝ) (s : Spin) := Real.exp
  (-((4*M+2:ℕ):ℝ)/4 * Real.log (D i b s*DiamondGibbs.denominator δ (boost i b s)))

theorem endpoint_pos (M : ℕ) (δ : ℝ) (i : Fin 3) (b : ℝ) (s : Spin) : 0<endpoint M δ i b s :=
  Real.exp_pos _

theorem endpoint_cont (M : ℕ) (δ : ℝ) (i : Fin 3) (b : ℝ) : Continuous (endpoint M δ i b) := by
  have hd : Continuous (fun s : Spin => DiamondGibbs.denominator δ (boost i b s)) := by
    unfold DiamondGibbs.denominator
    have hc := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp
      (continuous_subtype_val.comp (continuous_boost i b))
    fun_prop
  exact Real.continuous_exp.comp (continuous_const.mul (((continuous_D i b).mul hd).log
    (fun s => (mul_pos (Dpos ..) (DiamondGibbs.denominator_pos ..)).ne')))

theorem endpoint_joint (M : ℕ) (δ : ℝ) (i : Fin 3) :
    Continuous (fun q : ℝ × Spin => endpoint M δ i q.1 q.2) := by
  simp only [endpoint,source_transform]
  apply Real.continuous_exp.comp
  apply continuous_const.mul
  apply Continuous.log
  · unfold DiamondSource.denominator DiamondSource.base DiamondSource.accel DiamondSource.slope
    fun_prop
  · intro q
    rw [←source_transform]
    exact (mul_pos (Dpos ..) (DiamondGibbs.denominator_pos ..)).ne'

def multiplier (M : ℕ) (δ : ℝ) (i : Fin 3) (b : ℝ) : C(Spin × Spin,ℝ) :=
  ⟨fun q => endpoint M δ i b q.1*endpoint M δ i (-b) q.2,
   ((endpoint_cont ..).comp continuous_fst).mul ((endpoint_cont ..).comp continuous_snd)⟩

theorem endpoint_four (M : ℕ) (δ : ℝ) (i : Fin 3) (b : ℝ) (s : Spin) :
    (D i b s ^ M * endpoint M δ i b s)^4 =
      jac i b s * DiamondGibbs.bias M δ (boost i b s) := by
  let d := D i b s
  let u := DiamondGibbs.denominator δ (boost i b s)
  have hd : 0<d := Dpos ..
  have hu : 0<u := DiamondGibbs.denominator_pos ..
  have he : endpoint M δ i b s^4=((d*u)^(4*M+2))⁻¹ := by
    change (Real.exp _ )^4=_
    rw [←Real.exp_nat_mul]
    change Real.exp (4*(-((4*M+2:ℕ):ℝ)/4*Real.log (d*u)))=_
    rw [show 4*(-((4*M+2:ℕ):ℝ)/4*Real.log (d*u))= -(((4*M+2:ℕ):ℝ)*Real.log (d*u)) by ring,
      Real.exp_neg,Real.exp_nat_mul,Real.exp_log (mul_pos hd hu)]
  rw [mul_pow,he]
  change (d^M)^4*((d*u)^(4*M+2))⁻¹=(d^2)⁻¹*(u^(4*M+2))⁻¹
  rw [mul_pow,←pow_mul,show M*4=4*M by omega,pow_add]
  field_simp [hd.ne',hu.ne']

def sourceIntegral (L M : ℕ) (δ : ℝ) (i : Fin 3) (c : Cell L → Fin 4 → ℝ) :=
  ∫ s : Site L → Spin, ∏ p : Cell L, ∏ j : Fin 4,
    DiamondSlabTransfer.pairWeight M (multiplier M δ i) (c p j) (s (p,false))
      (s (p+modCell L (DiamondWalk.offset j),true)) ∂base L

theorem collect (L : ℕ) (a b : Cell L → ℝ) :
    (∏ p : Cell L, ∏ j : Fin 4, a p * b (p+modCell L (DiamondWalk.offset j))) =
      (∏ p, a p^4)*(∏ p, b p^4) := by
  have perm (j : Fin 4) : (∏ p, b (p+modCell L (DiamondWalk.offset j)))=∏ p, b p :=
    Equiv.prod_comp (Equiv.addRight (modCell L (DiamondWalk.offset j))) b
  rw [Finset.prod_comm]
  simp only [Finset.prod_mul_distrib,perm,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_pow]

theorem constant (L M : ℕ) (δ : ℝ) (i : Fin 3) (b : ℝ) :
    sourceIntegral L M δ i (fun _ _ => b)=Z L M δ := by
  let h (x : Site L) := if x.2 then -b else b
  let F : C((Site L → Spin),ℝ) := ⟨energy L M δ,energy_continuous ..⟩
  refine (integral_congr_ae (ae_of_all _ fun s => ?_)).trans (DiamondProductBoost.substitution i h F)
  let d (j : Fin 4) (p : Cell L) := p+modCell L (DiamondWalk.offset j)
  let T (x : Site L) := boost i (h x) (s x)
  let E (x : Site L) := D i (h x) (s x)^M * endpoint M δ i (h x) (s x)
  let K (p : Cell L) (j : Fin 4) := kernel (T (p,false)) (T (d j p,true))^M
  have pair (p : Cell L) (j : Fin 4) : DiamondSlabTransfer.pairWeight M (multiplier M δ i) b
      (s (p,false)) (s (d j p,true))=K p j*(E (p,false)*E (d j p,true)) := by
    unfold DiamondSlabTransfer.pairWeight
    rw [←kernel_transform i b]
    simp only [K,T,E,h,Bool.false_eq_true,if_false,if_true,mul_pow,multiplier,ContinuousMap.coe_mk]
    ring
  change (∏ p, ∏ j, DiamondSlabTransfer.pairWeight M (multiplier M δ i) b
    (s (p,false)) (s (d j p,true)))=(∏ x, jac i (h x) (s x))*energy L M δ T
  simp only [pair]
  have powers : (∏ p, ∏ j, E (p,false)*E (d j p,true)) =
      (∏ x : Site L, jac i (h x) (s x))*(∏ x, DiamondGibbs.bias M δ (T x)) := by
    rw [collect L (fun p => E (p,false)) (fun p => E (p,true))]
    have ee : (∏ x : Site L, E x^4)=(∏ p, E (p,false)^4)*(∏ p, E (p,true)^4) := by
      rw [Fintype.prod_prod_type]
      simp [Fintype.prod_bool,Finset.prod_mul_distrib,mul_comm]
    rw [←ee]
    simp only [E,endpoint_four,Finset.prod_mul_distrib,T]
  unfold energy
  change _= _ * ((∏ p, ∏ j, K p j)*_)
  rw [mul_left_comm (∏ x, jac i (h x) (s x)) (∏ p, ∏ j, K p j),←powers]
  simp only [Finset.prod_mul_distrib] <;> ring

end
end AKLT.DiamondConstantSource
