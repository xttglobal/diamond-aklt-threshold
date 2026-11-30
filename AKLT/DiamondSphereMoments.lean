/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondStars
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma

/-! Labelled coordinate moments of normalized area on the unit two-sphere. -/
noncomputable section
namespace AKLT.DiamondSphereMoments
open AKLT.DiamondStars MeasureTheory Metric Set
open scoped BigOperators ENNReal RealInnerProductSpace

private def mon {n : ℕ} (c : Fin n → Fin 3) (x : Space) : ℝ := ∏ i, x (c i)
private def gauss (x : Space) : ℝ := Real.exp (-‖x‖ ^ 2)
private def weighted {n : ℕ} (c : Fin n → Fin 3) := ∫ x, mon c x * gauss x
private def rad (n : ℕ) := ∫ r : Ioi (0 : ℝ), (r : ℝ)^n * Real.exp (-(r : ℝ)^2)
  ∂Measure.volumeIoiPow 2
private def surf := (volume : Measure Space).toSphere
private def mass := surf.real univ
private def moment {n : ℕ} (c : Fin n → Fin 3) := ∫ s : Spin, mon c s.val ∂area

private theorem rad_gamma (n : ℕ) : rad n = (1/2) * Real.Gamma (((n:ℝ)+3)/2) := by
  unfold rad
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul, integral_subtype_comap measurableSet_Ioi
    (fun r : ℝ ↦ Real.toNNReal (r^2) • (r^n * Real.exp (-r^2)))]
  · calc
      _ = ∫ r in Ioi (0:ℝ), r ^ ((n+2 : ℕ) : ℝ) * Real.exp (-r^(2:ℝ)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        dsimp only
        rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg r), Real.rpow_natCast,
          Real.rpow_two, pow_add]; ring
      _ = _ := by
        rw [integral_rpow_mul_exp_neg_rpow (by norm_num) (by exact_mod_cast (by omega : -1 < ((n+2:ℕ):ℤ)))]
        congr 2; push_cast; ring
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

private theorem rad_pos (n : ℕ) : 0 < rad n := by
  rw [rad_gamma]; exact mul_pos (by norm_num) (Real.Gamma_pos_of_pos (by positivity))

private theorem rad_step (n : ℕ) : 2 * rad (n+2) = ((n:ℝ)+3) * rad n := by
  rw [rad_gamma, rad_gamma]
  push_cast
  rw [show ((n:ℝ)+2+3)/2 = ((n:ℝ)+3)/2 + 1 by ring,
    Real.Gamma_add_one (by positivity)]
  ring

private theorem decomp {n : ℕ} (c : Fin n → Fin 3) :
    weighted c = (∫ s : Spin, mon c s.val ∂surf) * rad n := by
  let e := homeomorphUnitSphereProd Space
  let F := fun x : Space ↦ mon c x * gauss x
  have split (p : Spin × Ioi (0:ℝ)) : F (e.symm p).val =
      mon c p.1.val * ((p.2:ℝ)^n * Real.exp (-(p.2:ℝ)^2)) := by
    obtain ⟨s,r⟩ := p
    have hs := mem_sphere_zero_iff_norm.mp s.property
    simp [e, F, mon, gauss, homeomorphUnitSphereProd_symm_apply_coe, norm_smul, hs,
      Real.norm_of_nonneg r.property.le, PiLp.smul_apply, Finset.prod_mul_distrib, mul_left_comm,
      mul_comm, mul_assoc]
  calc
    weighted c = ∫ x : ({(0:Space)}ᶜ : Set Space), F x.val ∂(volume.comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]; rfl
    _ = ∫ p, F (e.symm p).val ∂surf.prod (Measure.volumeIoiPow 2) := by
      have hp := (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _) (fun p ↦ F (e.symm p).val)
      simpa [e, surf] using hp
    _ = _ := by
      simp_rw [split]
      unfold surf
      exact integral_prod_mul (fun s : Spin ↦ mon c s.val)
        (fun r : Ioi (0:ℝ) ↦ (r:ℝ)^n * Real.exp (-(r:ℝ)^2))

private theorem mass_pos : 0 < mass := by
  unfold mass surf
  apply (ENNReal.toReal_pos _ (measure_ne_top _ _))
  exact Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero (volume : Measure Space))

private theorem polar {n : ℕ} (c : Fin n → Fin 3) : weighted c = mass * rad n * moment c := by
  rw [decomp]; unfold moment area
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  change _ = mass * rad n * (mass⁻¹ * _)
  field_simp [mass_pos.ne']; unfold surf; ring

private theorem integrable_weighted {n : ℕ} (c : Fin n → Fin 3) :
    Integrable (fun x ↦ mon c x * gauss x) := by
  have hi : Integrable (fun x : Space ↦ ‖x‖^n * Real.exp (-‖x‖^2)) := by
    rw [integrable_fun_norm_addHaar (volume : Measure Space)
      (f := fun r ↦ r^n * Real.exp (-r^2))]
    have aux := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) zero_lt_one
      (s := ((n+2 : ℕ) : ℝ)) (by exact_mod_cast (by omega : -1 < ((n+2:ℕ):ℤ)))
    simp only [Real.rpow_natCast] at aux
    simpa [pow_add, mul_assoc, mul_left_comm, mul_comm] using aux
  apply hi.mono' (by unfold mon gauss; fun_prop)
  filter_upwards with x
  rw [norm_mul, gauss, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  calc ‖mon c x‖ = ∏ i, ‖x (c i)‖ := by simp [mon, norm_prod]
       _ ≤ ∏ _ : Fin n, ‖x‖ := Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _)
          (fun i _ ↦ PiLp.norm_apply_le x (c i))
       _ = _ := by simp

private def rest {n : ℕ} (c : Fin (n+2) → Fin 3) (i : Fin (n+1)) (j : Fin n) : Fin 3 :=
  c (i.succAbove j).succ

private def delta (a b : Fin 3) : ℝ := if a = b then 1 else 0

private theorem dmon {n : ℕ} (c : Fin (n+1) → Fin 3) (a : Fin 3) (x : Space) :
    fderiv ℝ (mon c) x (EuclideanSpace.single a 1) = ∑ i,
      delta a (c i) * mon (fun j ↦ c (i.succAbove j)) x := by
  classical
  have hf (i : Fin (n+1)) : HasFDerivAt (fun x : Space ↦ x (c i)) (EuclideanSpace.proj (𝕜 := ℝ) (c i)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (c i)).hasFDerivAt
  unfold mon
  rw [(HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ ↦ hf i)).fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  have herase : (Finset.univ.erase i) = Finset.univ.map i.succAboveEmb := by
    rw [Fin.univ_succAbove n i, Finset.erase_cons]
  simp [herase, delta, EuclideanSpace.proj, PiLp.single_apply, eq_comm, mul_comm]

private theorem dgauss (a : Fin 3) (x : Space) :
    fderiv ℝ gauss x (EuclideanSpace.single a 1) = -2*x a*gauss x := by
  have hg := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg).exp
  simp only [Pi.neg_apply] at hg
  unfold gauss
  rw [hg.fderiv]
  simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]; ring

private theorem weighted_step {n : ℕ} (c : Fin (n+2) → Fin 3) :
    2 * weighted c = ∑ i, delta (c 0) (c i.succ) * weighted (rest c i) := by
  let t : Fin (n+1) → Fin 3 := fun i ↦ c i.succ
  let v : Space := EuclideanSpace.single (c 0) 1
  have hh (x : Space) : mon t x * fderiv ℝ gauss x v = -2 * (mon c x * gauss x) := by
    rw [dgauss]; simp only [mon, Fin.prod_univ_succ (fun i ↦ x (c i))]; simp only [t]; ring
  have hd (x : Space) : fderiv ℝ (mon t) x v * gauss x =
      ∑ i, delta (c 0) (t i) * (mon (rest c i) x * gauss x) := by
    rw [dmon, Finset.sum_mul]; simp only [t, mul_assoc]; rfl
  have hi (i : Fin (n+1)) : Integrable (fun x ↦ delta (c 0) (t i) * (mon (rest c i) x * gauss x)) :=
    (integrable_weighted (rest c i)).const_mul _
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Space))
    (f := mon t) (g := gauss) (v := v)
    (by simp_rw [hd]; exact integrable_finsetSum _ (fun i _ ↦ hi i))
    (by simp_rw [hh]; exact (integrable_weighted c).const_mul _)
    (integrable_weighted t) (by
      intro x _; exact (HasFDerivAt.finsetProd (u := Finset.univ)
        (fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (t i)).hasFDerivAt (x := x))).differentiableAt)
    (fun x _ ↦ ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg.exp).differentiableAt)
  simp_rw [hd, hh] at h
  rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ hi i)] at h
  simp_rw [integral_const_mul] at h
  unfold weighted
  linarith

private theorem sphere_step {n : ℕ} (c : Fin (n+2) → Fin 3) :
    ((n:ℝ)+3) * moment c = ∑ i, delta (c 0) (c i.succ) * moment (rest c i) := by
  have h := weighted_step c
  simp_rw [polar] at h
  apply mul_left_cancel₀ (mul_pos mass_pos (rad_pos n)).ne'
  rw [Finset.mul_sum]
  calc
    _ = 2 * (mass * rad (n+2) * moment c) := by linear_combination -(mass * moment c) * rad_step n
    _ = _ := by rw [h]; congr 1; ext i; ring

/-- Remove slot zero and its partner, preserving all surviving slot labels. -/
theorem sphere_moment_erase_pair {n : ℕ} (c : Fin (n+2) → Fin 3) :
    ((n:ℝ)+3) * (∫ s : Spin, ∏ k, s.val (c k) ∂area) =
      ∑ i : Fin (n+1), (if c 0 = c i.succ then (1:ℝ) else 0) *
        (∫ s : Spin, ∏ j : Fin n, s.val (c (i.succAbove j).succ) ∂area) := by
  exact sphere_step c

/-- Choose the partner of the first remaining labelled slot, then match the
remaining slots in their inherited order. `Pairing 0` is the empty matching. -/
def Pairing : ℕ → Type
  | 0 => Unit
  | r+1 => Fin (2*r+1) × Pairing r

instance pairingFintype : (r : ℕ) → Fintype (Pairing r)
  | 0 => inferInstanceAs (Fintype Unit)
  | r+1 => letI := pairingFintype r; inferInstanceAs (Fintype (_ × Pairing r))

theorem card_pairing (r : ℕ) : Fintype.card (Pairing r) = ∏ j ∈ Finset.range r, (2*j+1) := by
  induction r with
  | zero => simp [Pairing]
  | succ r ih =>
    change Fintype.card (Fin (2*r+1) × Pairing r) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih, Finset.prod_range_succ, Nat.mul_comm]

/-- Product of the Kronecker deltas attached to the labelled pairs. -/
def pairingWeight : (r : ℕ) → (Fin (2*r) → Fin 3) → Pairing r → ℝ
  | 0, _, _ => 1
  | r+1, c, (i,p) => delta (c 0) (c i.succ) * pairingWeight r (rest c i) p

/-- The `false` and `true` endpoints of each edge in the original slot labels. -/
def endpoint : (r : ℕ) → Pairing r → Fin r → Bool → Fin (2*r)
  | 0, _, e, _ => e.elim0
  | r+1, (i,p), e, b => Fin.cases (if b then i.succ else 0)
      (fun j ↦ (i.succAbove (endpoint r p j b)).succ) e

/-- Each original label occurs at exactly one edge endpoint. -/
theorem endpoint_bijective (r : ℕ) (p : Pairing r) :
    Function.Bijective (fun eb : Fin r × Bool ↦ endpoint r p eb.1 eb.2) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_, by simp [Nat.mul_comm]⟩
  induction r with
  | zero => intro v; exact v.elim0
  | succ r ih =>
    obtain ⟨i,p⟩ := p
    intro v
    refine Fin.cases ⟨(0,false), rfl⟩ (fun k ↦ ?_) v
    by_cases hk : k = i
    · subst k; exact ⟨(0,true),rfl⟩
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hk
      obtain ⟨⟨e,b⟩, he⟩ := ih p j
      exact ⟨(e.succ,b), by simp [endpoint, he]⟩

theorem pairingWeight_eq_product (r : ℕ) (c : Fin (2*r) → Fin 3) (p : Pairing r) :
    pairingWeight r c p = ∏ e, if c (endpoint r p e false) = c (endpoint r p e true)
      then (1:ℝ) else 0 := by
  induction r with
  | zero => simp [pairingWeight]
  | succ r ih =>
    obtain ⟨i,p⟩ := p
    rw [Fin.prod_univ_succ, pairingWeight, ih]
    rfl

private theorem weighted_odd {n : ℕ} (c : Fin n → Fin 3) (hn : Odd n) : weighted c = 0 := by
  have oddF (x : Space) : mon c (-x) * gauss (-x) = -(mon c x * gauss x) := by
    simp [mon, gauss, Finset.prod_neg, hn.neg_one_pow]
  have h := integral_neg_eq_self (μ := (volume : Measure Space)) (fun x ↦ mon c x * gauss x)
  simp only [oddF, integral_neg] at h
  unfold weighted; linarith

/-- Odd labelled coordinate moments vanish. -/
theorem sphere_moment_odd {n : ℕ} (c : Fin n → Fin 3) (hn : Odd n) :
    ∫ s : Spin, ∏ i, s.val (c i) ∂area = 0 := by
  have h := weighted_odd c hn
  rw [polar] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_pos mass_pos (rad_pos n)).ne'

/-- The normalized even moment in the recursive pairing representation. -/
theorem sphere_moment_even (r : ℕ) (c : Fin (2*r) → Fin 3) :
    ∫ s : Spin, ∏ i, s.val (c i) ∂area =
      (∑ p : Pairing r, pairingWeight r c p) / ∏ j ∈ Finset.range r, (2*(j:ℝ)+3) := by
  change moment c = _
  induction r with
  | zero => simp [moment, mon, pairingWeight, Pairing]
  | succ r ih =>
    let den := ∏ j ∈ Finset.range r, (2 * (j:ℝ) + 3)
    have hd : 0 < den := Finset.prod_pos (fun i _ ↦ by positivity)
    have hs := sphere_step (n := 2*r) c
    have hp : (∑ p : Pairing (r+1), pairingWeight (r+1) c p) =
        ∑ i, delta (c 0) (c i.succ) * ∑ p : Pairing r, pairingWeight r (rest c i) p := by
      change (∑ p : Fin (2*r+1) × Pairing r,
        delta (c 0) (c p.1.succ) * pairingWeight r (rest c p.1) p.2) = _
      rw [Fintype.sum_prod_type]; simp_rw [Finset.mul_sum]
    rw [hp, Finset.prod_range_succ]
    change moment c = _ / (den * (2 * (r:ℝ) + 3))
    apply (eq_div_iff (mul_pos hd (by positivity)).ne').mpr
    calc
      _ = (((2*r:ℕ):ℝ) + 3) * moment c * den := by push_cast; ring
      _ = _ := by
        rw [hs, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [ih]
        change _ * (_ / den) * den = _
        field_simp [hd.ne']

/-- The sum of the colour-delta products over labelled perfect pairings. -/
theorem sphere_moment_pairings (r : ℕ) (c : Fin (2*r) → Fin 3) :
    ∫ s : Spin, ∏ i, s.val (c i) ∂area =
      (∑ p : Pairing r, ∏ e, if c (endpoint r p e false) = c (endpoint r p e true)
        then (1:ℝ) else 0) / ∏ j ∈ Finset.range r, (2*(j:ℝ)+3) := by
  simpa only [pairingWeight_eq_product] using sphere_moment_even r c

end AKLT.DiamondSphereMoments
