/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondBondCurvatureLimit
import AKLT.DiamondSignSources

/-! Sign averaging the finite Gaussian domination inequality extracts the
squared norm of one translated gradient test. The error is uniform over
all coefficient arrays with bounded total absolute mass. -/
namespace AKLT.DiamondFiniteGradient
open MeasureTheory Filter DiamondStars DiamondTorusLaw DiamondRealBondSource DiamondFinitePressure
open DiamondSignSources DiamondPermutationAverage DiamondFoldAverages DiamondBondCurvatureLimit
noncomputable section

def height (δ : ℝ) (i : Fin 3) : C(Spin,ℝ) := ⟨_,height_cont δ i⟩
def localCost (M : ℕ) (δ : ℝ) (i : Fin 3) : C(Spin,ℝ) := ⟨_,cost_cont M δ i⟩

def mass {L : ℕ} (g : Cell L → Fin 4 → ℝ) := ∑ p, ∑ j, |g p j|
def energy2 {L : ℕ} (g : Cell L → Fin 4 → ℝ) := ∑ p, ∑ j, (g p j)^2

private theorem permutation_sum {L : ℕ} (p : Cell L) (f : Cell L → ℝ) :
    (∑ t, f (p-t))=∑ x, f x := by
  simpa [sub_eq_add_neg] using Equiv.sum_comp ((Equiv.neg _).trans (Equiv.addLeft p)) f

private theorem bounded_sign {L : ℕ} (g : Cell L → Fin 4 → ℝ) (σ : Signs (Cell L)) (p : Cell L) (j : Fin 4) :
    |source g σ p j|≤mass g := by
  have hs (t : Cell L) : |sign σ t|=1 := by cases h : σ t <;> simp [sign,h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul,hs,one_mul]
  rw [permutation_sum p (fun x => |g x j|)]
  exact Finset.sum_le_sum fun x _ => Finset.single_le_sum (fun k _ => abs_nonneg (g x k)) (Finset.mem_univ j)

private theorem cost_mean (L M : ℕ) (δ : ℝ) (i : Fin 3) (g : Cell L → Fin 4 → ℝ) :
    (∫ s, cost M δ i g s ∂finiteLaw L M δ)=(2*∫ s : Site L → Spin, localCost M δ i (s (0,false)) ∂finiteLaw L M δ)*energy2 g := by
  let F := localCost M δ i
  have int {f : (Site L → Spin) → ℝ} (hf : Continuous f) :=
    hf.integrable_of_hasCompactSupport (μ := (finiteLaw L M δ : Measure _)) (HasCompactSupport.of_compactSpace _)
  change (∫ s : Site L → Spin, ∑ p, ∑ j, (g p j)^2*(F (s (p,false))+F (s (dst L p j,true))) ∂finiteLaw L M δ)=_
  let w := ∫ s : Site L → Spin, F (s (0,false)) ∂finiteLaw L M δ
  let T (p : Cell L) (j : Fin 4) (s : Site L → Spin) := (g p j)^2*(F (s (p,false))+F (s (dst L p j,true)))
  have point (v : Site L) : Continuous (fun s : Site L → Spin => F (s v)) := F.continuous.comp (continuous_apply v)
  have ct (p j) : Continuous (T p j) := continuous_const.mul ((point _).add (point _))
  have edge (p j) : (∫ s, T p j s ∂finiteLaw L M δ)=(2*w)*(g p j)^2 := by
    unfold T
    rw [integral_const_mul,integral_add (int (point _)) (int (point _)),DiamondTorusMeans.finite L M δ F (p,false),
      DiamondTorusMeans.finite L M δ F (dst L p j,true)]
    dsimp only [w]; ring
  change (∫ s, ∑ p, ∑ j, T p j s ∂finiteLaw L M δ)=(2*w)*energy2 g
  rw [integral_finsetSum _ (fun p _ => int (continuous_finsetSum _ fun j _ => ct p j))]
  simp only [integral_finsetSum _ (fun j _ => int (ct _ j)),edge,energy2,Finset.mul_sum]

private theorem square_sign (L M : ℕ) (δ : ℝ) (i : Fin 3) (g : Cell L → Fin 4 → ℝ) :
    avg (fun σ : Signs (Cell L) => ∫ s, statistic δ i (source g σ) s^2 ∂finiteLaw L M δ)=
      size L * ∫ s, statistic δ i g s^2 ∂finiteLaw L M δ := by
  let μ := finiteLaw L M δ
  let Y := height δ i
  let edge (p : Cell L) (j : Fin 4) (s : Site L → Spin) := Y (s (p,false))-Y (s (dst L p j,true))
  let F (t : Cell L) : C((Site L → Spin),ℝ) := ⟨fun s => ∑ p, ∑ j, g p j*edge (p+t) j s,by
    unfold edge; fun_prop⟩
  have trans (σ : Signs (Cell L)) (s : Site L → Spin) : statistic δ i (source g σ) s=∑ t, sign σ t * F t s :=
    translates g (fun p j => edge p j s) σ
  have shiftF (t : Cell L) (s : Site L → Spin) : F t s=statistic δ i g (s ∘ shift t) := by
    simp [F,edge,statistic,dst,Y,height,shift,add_right_comm,Function.comp_def]
  have zero (t : Cell L) : (∫ s, F t s ∂μ)=0 := by
    simp_rw [shiftF]
    exact (finite_shift_invariant L M δ t (statistic δ i g)).trans (statistic_zero M δ i g)
  have all (σ : Signs (Cell L)) : (∫ s, ∑ t, sign σ t*F t s ∂μ)=0 := by
    simp_rw [←trans]
    exact statistic_zero M δ i (source g σ)
  have sq (t : Cell L) : (∫ s, (F t s)^2 ∂μ)=∫ s, (statistic δ i g s)^2 ∂μ := by
    simp_rw [shiftF]; exact finite_shift_invariant L M δ t (fun s => statistic δ i g s^2)
  simpa only [trans,all,zero,zero_pow (by decide : 2≠0),sub_zero,sq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,size,μ]
    using variance (μ : Measure _) F

private theorem energy_sign {L : ℕ} (g : Cell L → Fin 4 → ℝ) :
    avg (fun σ : Signs (Cell L) => energy2 (source g σ))=size L*energy2 g := by
  have perm (p : Cell L) (j : Fin 4) : (∑ t, (g (p-t) j)^2)=∑ q, (g q j)^2 :=
    permutation_sum p (fun q => (g q j)^2)
  simp only [energy2,avg_sum,source_square,perm,←Finset.mul_sum]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  congr 1
  rw [Finset.sum_comm]

theorem one_axis (M : ℕ) {δ : ℝ} (hδ : 0<δ) (i : Fin 3) (η : ℝ) (hη : 0<η) :
    ∀ᶠ L : ℕ in atTop, ∀ g : Cell L → Fin 4 → ℝ,
      ((4*M+2:ℝ)/4)^2*(∫ s, statistic δ i g s^2 ∂finiteLaw L M δ)≤
        (1/2:ℝ)*(∫ s : Site L → Spin, localCost M δ i (s (0,false)) ∂finiteLaw L M δ)*energy2 g+η*(1+mass g)^2 := by
  filter_upwards [cap M hδ i η hη] with L constraint
  intro g
  let K := 1+mass g
  have hmass : 0≤mass g := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hK : 0<K := by dsimp [K]; linarith
  let c (σ : Signs (Cell L)) : Array L := fun p j => ⟨source g σ p j/K,abs_le.mp (by
    rw [abs_div,abs_of_pos hK,div_le_one hK]
    exact (bounded_sign g σ p j).trans (by dsimp [K]; linarith))⟩
  let a := ((4*M+2:ℝ)/4)^2
  let U (f : Cell L → Fin 4 → ℝ) := ∫ s, statistic δ i f s^2 ∂finiteLaw L M δ
  let B := (1/2:ℝ)*∫ s : Site L → Spin, localCost M δ i (s (0,false)) ∂finiteLaw L M δ
  have each (σ) : a*U (source g σ)≤B*energy2 (source g σ)+η*size L*K^2 := by
    have h := constraint (c σ)
    rw [cumulant,cost_mean] at h
    have scale (s) : statistic δ i (realArray (c σ)) s=K⁻¹*statistic δ i (source g σ) s := by
      simp [statistic,c,realArray,div_eq_mul_inv,Finset.mul_sum,mul_comm,mul_assoc,mul_left_comm]
    have norm : energy2 (realArray (c σ))=(K^2)⁻¹*energy2 (source g σ) := by
      simp only [energy2,realArray,c,div_pow,div_eq_mul_inv,mul_pow,inv_pow,Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => mul_comm ..
    simp_rw [scale,mul_pow,integral_const_mul,inv_pow,norm] at h
    dsimp only [a,B,U]
    field_simp [hK.ne'] at h
    linarith only [h]
  have bound := avg_mono each
  simp only [avg_scale,avg_add,avg_const,energy_sign] at bound
  have sq := square_sign L M δ i g
  change avg (fun σ => U (source g σ))=size L*U g at sq
  rw [sq] at bound
  have vol : 0<size L := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left (a := size L) _ vol
  change size L*(a*U g)≤size L*(B*energy2 g+η*K^2)
  linarith only [bound]

theorem estimate (M : ℕ) {δ : ℝ} (hδ : 0<δ) (η : ℝ) (hη : 0<η) :
    ∀ᶠ L : ℕ in atTop, ∀ g : Cell L → Fin 4 → ℝ,
      ((4*M+2:ℝ)/4)^2*(∑ i : Fin 3, ∫ s, statistic δ i g s^2 ∂finiteLaw L M δ)≤
        (4*M+2:ℝ)/(1-Real.tanh δ)*energy2 g+3*η*(1+mass g)^2 := by
  filter_upwards [eventually_all.mpr (fun i : Fin 3 => one_axis M hδ i η hη)] with L h
  intro g
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i g)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
  have hcost : (∑ i, ∫ s : Site L → Spin, localCost M δ i (s (0,false)) ∂finiteLaw L M δ)≤2*(4*M+2:ℝ)/(1-Real.tanh δ) := by
    have ci (i : Fin 3) : Continuous (fun s : Site L → Spin => localCost M δ i (s (0,false))) :=
      (localCost M δ i).continuous.comp (continuous_apply _)
    rw [←integral_finsetSum _ (fun i _ => (ci i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hk : 0≤Real.tanh δ := by rw [Real.tanh_eq_sinh_div_cosh]; positivity [Real.sinh_pos_iff.mpr hδ,Real.cosh_pos δ]
    have hpt (s : Site L → Spin) := DiamondSource.sum_curvatures hk (Real.tanh_lt_one δ)
      (by positivity : 0≤(4*M+2:ℝ)) (s (0,false))
    simpa only [integral_const,probReal_univ,one_smul] using integral_mono
      ((continuous_finsetSum _ (fun i _ => ci i)).integrable_of_hasCompactSupport
        (μ := (finiteLaw L M δ : Measure _)) (HasCompactSupport.of_compactSpace _))
      (integrable_const _) hpt
  have nn : 0≤energy2 g := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [div_eq_mul_inv,Nat.cast_ofNat] at bound hcost ⊢
  linarith only [bound,mul_le_mul_of_nonneg_right hcost nn]

end
end AKLT.DiamondFiniteGradient
