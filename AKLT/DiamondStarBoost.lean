/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondConstantSource
import AKLT.DiamondSeamComparison

/-! Integrate out the A spin with four fixed B spins. The boosts at the
four B sites can be chosen independently. Whenever all incident source
labels agree, the transformed A integral is exactly the source integral.
On arbitrary stars the two integrals admit volume-independent bounds. -/
namespace AKLT.DiamondStarBoost
open MeasureTheory DiamondStars DiamondConstantSource DiamondLorentz DiamondProductBoost
open DiamondSlabTransfer
noncomputable section

def factor (M : ℕ) (δ : ℝ) (i : Fin 3) (b : ℝ) (s : Spin) :=
  D i b s ^ M * endpoint M δ i b s

theorem factor_pos (M : ℕ) (δ : ℝ) (i : Fin 3) (b : ℝ) (s : Spin) :
    0<factor M δ i b s := mul_pos (pow_pos (Dpos ..) _) (endpoint_pos ..)

theorem factor_cont (M : ℕ) (δ : ℝ) (i : Fin 3) (b : ℝ) :
    Continuous (factor M δ i b) := ((continuous_D ..).pow M).mul (endpoint_cont ..)

def bare (M : ℕ) (δ : ℝ) (p : Fin 4 → Spin) :=
  ∫ t, DiamondGibbs.bias M δ t * ∏ j, kernel t (p j)^M ∂area

theorem bare_cont (M : ℕ) (δ : ℝ) : Continuous (bare M δ) := by
  have hb := (DiamondGibbs.bias_continuous M).comp (continuous_const.prodMk continuous_snd :
    Continuous (fun q : (Fin 4 → Spin) × Spin => (δ,q.2)))
  have hc : Continuous (fun q : (Fin 4 → Spin) × Spin => DiamondGibbs.bias M δ q.2 *
      ∏ j, kernel q.2 (q.1 j)^M) := by
    apply hb.mul
    unfold kernel
    fun_prop
  unfold bare
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := area) hc isCompact_univ

def tilted (M : ℕ) (δ : ℝ) (i : Fin 3) (b : Fin 4 → ℝ) (p : Fin 4 → Spin) :=
  (∏ j, factor M δ i (b j) (p j))*bare M δ (fun j => boost i (b j) (p j))

def sourced (M : ℕ) (δ : ℝ) (i : Fin 3) (c : Fin 4 → ℝ) (p : Fin 4 → Spin) :=
  ∫ t, ∏ j, pairWeight M (multiplier M δ i) (c j) t (p j) ∂area

theorem constant_star (M : ℕ) (δ : ℝ) (i : Fin 3) (b : ℝ) (p : Fin 4 → Spin) :
    sourced M δ i (fun _ => b) p=tilted M δ i (fun _ => -b) p := by
  let T := fun j => boost i (-b) (p j)
  let F : C(Spin,ℝ) := ⟨fun t => DiamondGibbs.bias M δ t * ∏ j, kernel t (T j)^M, by
    apply ((DiamondGibbs.bias_continuous M).comp (continuous_const.prodMk continuous_id)).mul
    unfold kernel
    fun_prop⟩
  have pair (t : Spin) (j : Fin 4) : pairWeight M (multiplier M δ i) b t (p j)=
      factor M δ i (-b) (p j)*(factor M δ i b t*kernel (boost i b t) (T j)^M) := by
    unfold pairWeight
    rw [←kernel_transform i b t (p j)]
    simp only [factor,multiplier,ContinuousMap.coe_mk,mul_pow,T]
    ring
  have prod (t : Spin) : (∏ j, pairWeight M (multiplier M δ i) b t (p j))=
      (∏ j, factor M δ i (-b) (p j))*(jac i b t*F (boost i b t)) := by
    have four : (factor M δ i b t)^4=jac i b t*DiamondGibbs.bias M δ (boost i b t) := endpoint_four ..
    simp only [pair,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      four,F,ContinuousMap.coe_mk]
    ring
  unfold sourced tilted
  simp_rw [prod,integral_const_mul]
  exact congrArg (fun z => (∏ j, factor M δ i (-b) (p j))*z) (DiamondBoostArea.substitution i b F)

private theorem bare_lower (M : ℕ) (δ : ℝ) :
    ∃ l : ℝ, 0<l ∧ ∀ p, l≤bare M δ p := by
  letI : Nonempty Spin := NormedSpace.sphere_nonempty_rclike (𝕜 := ℝ) (E := Space) (by norm_num : (0:ℝ)≤1)
  let w := DiamondGibbs.bias M δ
  have hw : Continuous w := (DiamondGibbs.bias_continuous M).comp (continuous_const.prodMk continuous_id)
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hw.continuousOn
  obtain ⟨m,B,hm,h⟩ := uniform_star_bounds 4 M
  refine ⟨w v*m,mul_pos (DiamondGibbs.bias_pos ..) hm,fun p => ?_⟩
  refine (mul_le_mul_of_nonneg_left (h p).1 (DiamondGibbs.bias_pos M δ v).le).trans ?_
  unfold DiamondStars.star bare
  rw [←integral_const_mul]
  have ker (t : Spin) (j : Fin 4) : kernel (p j) t=kernel t (p j) := by
    unfold kernel; rw [real_inner_comm]
  simp_rw [ker]
  have hc : Continuous (fun t : Spin => ∏ j, kernel t (p j)^M) := by unfold kernel; fun_prop
  exact integral_mono ((continuous_const.mul hc).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ((hw.mul hc).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (fun t => mul_le_mul_of_nonneg_right
      (hv (Set.mem_univ t)) (Finset.prod_nonneg fun j _ => pow_nonneg (kernel_nonneg ..) _))

/-- The constants depend only on a compact set of rapidities, the field
and the multiplicity. The number of source labels may grow with volume. -/
theorem uniform (M : ℕ) (δ : ℝ) (i : Fin 3) (R : ℝ) (hR : 0≤R) :
    ∃ lo hi : ℝ, 0<lo ∧ 0<hi ∧ ∀ (b c : Fin 4 → ℝ) (p : Fin 4 → Spin),
      (∀ j, |b j|≤R) → (∀ j, |c j|≤R) →
      lo≤tilted M δ i b p ∧ (0≤sourced M δ i c p ∧ sourced M δ i c p≤hi) := by
  letI : Nonempty Spin := NormedSpace.sphere_nonempty_rclike (𝕜 := ℝ) (E := Space) (by norm_num : (0:ℝ)≤1)
  let I := Set.Icc (-R) R
  letI : Nonempty I := ⟨⟨0,by exact ⟨neg_nonpos.mpr hR,hR⟩⟩⟩
  let D₀ (q : I × Spin) := D i q.1.val q.2
  have hD : Continuous D₀ := by unfold D₀ D; fun_prop
  let B (q : I × Spin) := boost i q.1.val q.2
  have hB : Continuous B := by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro j
    apply Continuous.div₀ _ hD (fun q => (Dpos ..).ne')
    by_cases e : j=i <;> simp only [component,e,if_true,if_false] <;> fun_prop
  let E (q : I × Spin) := endpoint M δ i q.1.val q.2
  have hE : Continuous E := by
    have hh := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp (continuous_subtype_val.comp hB)
    have hden : Continuous (fun q => DiamondGibbs.denominator δ (B q)) := by
      unfold DiamondGibbs.denominator; fun_prop
    exact Real.continuous_exp.comp (continuous_const.mul ((hD.mul hden).log
      (fun q => (mul_pos (Dpos ..) (DiamondGibbs.denominator_pos ..)).ne')))
  have hF : Continuous (fun q : I × Spin => factor M δ i q.1.val q.2) := (hD.pow M).mul hE
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hF.continuousOn
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hE.continuousOn
  let l := factor M δ i v.1.val v.2
  let h := E u
  have hl : 0<l := factor_pos ..
  have hh : 0<h := endpoint_pos ..
  obtain ⟨m,hm,base⟩ := bare_lower M δ
  refine ⟨l^4*m,h^8,mul_pos (pow_pos hl _) hm,pow_pos hh _,?_⟩
  intro b c p hb hc
  have bd (z : ℝ) (hz : |z|≤R) (t : Spin) : endpoint M δ i z t≤h :=
    hu (Set.mem_univ ((⟨z,abs_le.mp hz⟩ : I),t))
  constructor
  · unfold tilted
    apply mul_le_mul _ (base _) hm.le (Finset.prod_nonneg fun _ _ => (factor_pos ..).le)
    simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin 4 => l)
      (fun _ _ => hl.le) (fun j _ => hv (Set.mem_univ ((⟨b j,abs_le.mp (hb j)⟩ : I),p j)))
  · have nn (j : Fin 4) (t : Spin) : 0≤pairWeight M (multiplier M δ i) (c j) t (p j) :=
      mul_nonneg (pow_nonneg (kernel_nonneg ..) _) (mul_nonneg (endpoint_pos ..).le (endpoint_pos ..).le)
    refine ⟨integral_nonneg (fun t => Finset.prod_nonneg (fun j _ => nn j t)),?_⟩
    have ct : Continuous (fun t : Spin => ∏ j, pairWeight M (multiplier M δ i) (c j) t (p j)) := by
      unfold pairWeight kernel
      fun_prop
    have up (t : Spin) (j : Fin 4) : pairWeight M (multiplier M δ i) (c j) t (p j) ≤ h*h := by
      apply (mul_le_of_le_one_left (mul_nonneg (endpoint_pos ..).le (endpoint_pos ..).le)
        (pow_le_one₀ (kernel_nonneg ..) (DiamondSiteDeletion.kernel_le_one ..))).trans
      exact mul_le_mul (bd _ (hc j) t) (bd _ (by simpa using hc j) (p j)) (endpoint_pos ..).le hh.le
    have boundAt (t : Spin) : (∏ j, pairWeight M (multiplier M δ i) (c j) t (p j))≤(h*h)^4 := by
      simpa using Finset.prod_le_prod (s := Finset.univ) (fun j _ => nn j t) (fun j _ => up t j)
    have bound := integral_mono (μ := area) (ct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const ((h*h)^4)) boundAt
    unfold sourced
    simpa only [integral_const,probReal_univ,one_smul,show (h*h)^4=h^8 by ring] using bound

end
end AKLT.DiamondStarBoost
