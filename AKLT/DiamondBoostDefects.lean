/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondStarBoost
import AKLT.DiamondPartitionCoordinates

/-! A local disagreement costs at most a fixed amount of log partition.
A reference rapidity is chosen at each B vertex. Integrating the A spins
first eliminates all changes of variables at consistent stars exactly. -/
namespace AKLT.DiamondBoostDefects
open MeasureTheory DiamondStars DiamondStarBoost DiamondConstantSource DiamondTorusLaw
open DiamondLorentz DiamondProductBoost DiamondSeamComparison
noncomputable section

def dest (L : ℕ) (p : Cell L) (j : Fin 4) := p+modCell L (DiamondWalk.offset j)

theorem boost_zero (i : Fin 3) (s : Spin) : boost i 0 s=s := by
  apply Subtype.ext
  ext j
  by_cases e : j=i <;> simp [boost_apply,component,D,e]

private theorem product_factors (L M : ℕ) (δ : ℝ) (i : Fin 3) (b : Cell L → ℝ) (s : Cell L → Spin) :
    (∏ x, ∏ j, factor M δ i (b (dest L x j)) (s (dest L x j))) =
      (∏ y, jac i (b y) (s y))*(∏ y, DiamondGibbs.bias M δ (boost i (b y) (s y))) := by
  have h := collect L (fun _ => 1) (fun y => factor M δ i (b y) (s y))
  simpa only [one_mul,one_pow,Finset.prod_const_one,dest,factor,endpoint_four,Finset.prod_mul_distrib] using h

private theorem tilted_integral (L M : ℕ) (δ : ℝ) (i : Fin 3) (b : Cell L → ℝ) :
    (∫ s : Cell L → Spin, ∏ x, tilted M δ i (fun j => b (dest L x j)) (fun j => s (dest L x j))
      ∂areaI (Cell L)) = DiamondTorusLaw.Z L M δ := by
  let F : C((Cell L → Spin),ℝ) := ⟨fun s => (∏ y, DiamondGibbs.bias M δ (s y))*
    ∏ x, bare M δ (fun j => s (dest L x j)),by
      apply Continuous.mul
      · exact continuous_finsetProd _ fun y _ =>
          (DiamondGibbs.bias_continuous M).comp (continuous_const.prodMk (continuous_apply y))
      · exact continuous_finsetProd _ fun x _ => (bare_cont M δ).comp
          (continuous_pi fun j => continuous_apply (dest L x j))⟩
  have same (h : Cell L → ℝ) : (∫ s : Cell L → Spin, ∏ x,
      tilted M δ i (fun j => h (dest L x j)) (fun j => s (dest L x j)) ∂areaI (Cell L))=
        ∫ s, F s ∂areaI (Cell L) := by
    unfold tilted
    simp_rw [Finset.prod_mul_distrib,product_factors]
    simpa only [F,ContinuousMap.coe_mk,areaI,mul_assoc] using DiamondProductBoost.substitution i h F
  rw [same b,←same (fun _ => 0),←constant L M δ i 0]
  have eq (s : Cell L → Spin) (x : Cell L) : tilted M δ i (fun _ => 0) (fun j => s (dest L x j)) =
      sourced M δ i (fun _ => 0) (fun j => s (dest L x j)) := by
    simpa only [neg_zero] using (constant_star M δ i 0 _).symm
  simp_rw [eq]
  exact (DiamondPartitionCoordinates.full M (multiplier M δ i) (dest L) (fun _ _ => 0)).symm

def clean {L : ℕ} (c : Cell L → Fin 4 → ℝ) (x : Cell L) : Prop :=
  ∀ j, c x j=c x 3 ∧ c (dest L x j) 3=c x 3

def bad {L : ℕ} (c : Cell L → Fin 4 → ℝ) : Finset (Cell L) := by
  classical
  exact Finset.univ.filter (fun x => ¬clean c x)

theorem compare (M : ℕ) (δ : ℝ) (i : Fin 3) (R : ℝ) (hR : 0≤R) :
    ∃ K : ℝ, 0≤K ∧ ∀ L (c : Cell L → Fin 4 → ℝ), (∀ x j, |c x j|≤R) →
      Real.log (sourceIntegral L M δ i c) ≤ Real.log (DiamondTorusLaw.Z L M δ)+(bad c).card*K := by
  classical
  obtain ⟨lo,hi,hl,hh,bound⟩ := uniform M δ i R hR
  let k := max 1 (hi/lo)
  have hk : 1≤k := le_max_left ..
  have hp : 0<k := zero_lt_one.trans_le hk
  refine ⟨Real.log k,Real.log_nonneg hk,?_⟩
  intro L c hc
  let b (y : Cell L) := -(c y 3)
  let U (x : Cell L) (s : Cell L → Spin) := sourced M δ i (c x) (fun j => s (dest L x j))
  let V (x : Cell L) (s : Cell L → Spin) := tilted M δ i (fun j => b (dest L x j)) (fun j => s (dest L x j))
  have bounds (x : Cell L) (s : Cell L → Spin) : lo≤V x s ∧ 0≤U x s ∧ U x s≤hi :=
    bound _ _ _ (fun j => by simpa [b] using hc (dest L x j) 3) (hc x)
  have agree (x : Cell L) (hx : clean c x) (s : Cell L → Spin) : U x s=V x s := by
    have e : c x=fun _ => c x 3 := funext fun j => (hx j).1
    have h : (fun j => b (dest L x j))=fun _ => -(c x 3) := funext fun j => congrArg Neg.neg (hx j).2
    change sourced _ _ _ (c x) _=tilted _ _ _ _ _
    rw [h,e,constant_star]
  have ucont (x : Cell L) : Continuous (U x) := continuous_effective M (multiplier M δ i) (dest L) c x
  have vcont (x : Cell L) : Continuous (V x) := by
    apply Continuous.mul
    · exact continuous_finsetProd _ fun j _ => (factor_cont ..).comp (continuous_apply _)
    · exact (bare_cont M δ).comp (continuous_pi fun j => (continuous_boost ..).comp (continuous_apply _))
  have src : sourceIntegral L M δ i c=∫ s, ∏ x, U x s ∂areaI (Cell L) :=
    DiamondPartitionCoordinates.full M (multiplier M δ i) (dest L) c
  have trg : (∫ s, ∏ x, V x s ∂areaI (Cell L))=DiamondTorusLaw.Z L M δ := tilted_integral L M δ i b
  have raw : sourceIntegral L M δ i c≤k^(bad c).card*DiamondTorusLaw.Z L M δ := by
    rw [src,←trg,←integral_const_mul]
    apply integral_mono ((continuous_finsetProd _ fun x _ => ucont x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ((continuous_const.mul
        (continuous_finsetProd _ fun x _ => vcont x)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    intro s
    have one (x : Cell L) : U x s≤(if x∈bad c then k else 1)*V x s := by
      by_cases h : x∈bad c
      · rw [if_pos h]
        have ratio := (div_le_iff₀ hl).mp (le_max_right 1 (hi/lo))
        exact (bounds x s).2.2.trans (ratio.trans (mul_le_mul_of_nonneg_left (bounds x s).1 hp.le))
      · rw [if_neg h,one_mul,agree x (by simpa [bad] using h)]
    have prod := Finset.prod_le_prod (s := Finset.univ) (fun x _ => (bounds x s).2.1) (fun x _ => one x)
    rw [Finset.prod_mul_distrib,Fintype.prod_ite_mem (bad c) (fun _ => k)] at prod
    change (∏ x, U x s)≤k^(bad c).card*(∏ x, V x s)
    simpa only [Finset.prod_const] using prod
  have positive : 0<sourceIntegral L M δ i c := by
    let t : Spin := Classical.choice (NormedSpace.sphere_nonempty_rclike (𝕜 := ℝ) (E := Space) (by norm_num : (0:ℝ)≤1))
    have kk : kernel t t=1 := by simp [kernel,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp t.property]
    have pos (x : Cell L) : 0<U x (fun _ => t) := by
      apply integral_pos_of_integrable_nonneg_nonzero (x := t)
      · unfold DiamondSlabTransfer.pairWeight kernel
        fun_prop
      · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
        unfold DiamondSlabTransfer.pairWeight kernel
        fun_prop
      · exact fun _ => Finset.prod_nonneg (fun _ _ => mul_nonneg (pow_nonneg (kernel_nonneg ..) _) (mul_nonneg (endpoint_pos ..).le (endpoint_pos ..).le))
      · exact (Finset.prod_pos fun j _ => mul_pos (pow_pos (by rw [kk]; norm_num) _)
          (mul_pos (endpoint_pos ..) (endpoint_pos ..))).ne'
    rw [src]
    letI : (areaI (Cell L)).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure _
    have ct := continuous_finsetProd Finset.univ (fun x _ => ucont x)
    exact integral_pos_of_integrable_nonneg_nonzero ct (ct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun s => Finset.prod_nonneg fun x _ => (bounds x s).2.1) (x := fun _ => t)
      ((Finset.prod_pos fun x _ => pos x).ne')
  have log := Real.log_le_log positive raw
  rw [Real.log_mul (pow_pos hp _).ne' (Z_pos ..).ne',Real.log_pow] at log
  linarith

end
end AKLT.DiamondBoostDefects
