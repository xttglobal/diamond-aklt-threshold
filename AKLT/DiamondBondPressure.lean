/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondSourceJets
import AKLT.DiamondBulkProbe

/-! The normalized holomorphic bond pressure on the finite
physical torus and its first two cumulants. All Cauchy bounds are per
site and use one disk for the family of bounded source profiles. -/
namespace AKLT.DiamondBondPressure
open MeasureTheory DiamondStars DiamondComplexSource DiamondTorusLaw DiamondTorusNetwork Complex Metric Filter
open scoped Topology
noncomputable section
variable {L : ℕ}

def localLog (M : ℕ) (δ : ℝ) (i : Fin 3) (q : ℂ × Params) :=
  (-((4*M+2:ℕ):ℂ)/4)*∑ j, Complex.log (ratio δ i j q)

theorem unpack (M : ℕ) (δ : ℝ) (i : Fin 3) (a : Site L → Profile) (z : ℂ) (s : Site L → Spin) :
    DiamondSourceJets.tilted M δ i a z s=∏ v, Complex.exp (localLog M δ i (z,a v,s v)) := by
  unfold DiamondSourceJets.tilted DiamondSourceJets.exponent DiamondSourceJets.logTerm localLog
  rw [Finset.mul_sum,Complex.exp_sum]

theorem source_integral (M : ℕ) (δ : ℝ) (i : Fin 3) (a : Site L → Profile) (z : ℂ) :
    DiamondSourceJets.partition M δ i a z =
      (∫ s : Site L → Spin, (∏ v, weight M δ i (z,a v,s v)) *
        ∏ p : Cell L, ∏ j : Fin 4, (kernel (s (p,false))
          (s (p+modCell L (DiamondWalk.offset j),true)):ℂ)^M ∂DiamondTorusLaw.base L)/(DiamondTorusLaw.Z L M δ:ℂ) := by
  rw [DiamondSourceJets.partition,DiamondBulkProbe.finite_complex]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro s
  simp only [energy,Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_pow,weight,biased,
    ContinuousMap.coe_mk,unpack,Finset.prod_mul_distrib,localLog]
  ring

theorem controlled (M : ℕ) {δ : ℝ} (hδ : 0<δ) (i : Fin 3) :
    ∃ r B : ℝ, 0<r ∧ 0<B ∧ ∀ L : ℕ, ∀ a : Site L → Profile,
    ∃ g : ℂ → ℂ, g 0=0 ∧
      (∀ z∈ball 0 r, HasDerivAt g (deriv (DiamondSourceJets.partition M δ i a) z /
        DiamondSourceJets.partition M δ i a z) z) ∧
      (∀ z∈ball 0 r, exp (g z)=DiamondSourceJets.partition M δ i a z) ∧
      (∀ n : ℕ, ‖iteratedDeriv n g 0‖≤n.factorial*(2*(B*Fintype.card (Site L)))/(r/2)^n) := by
  obtain ⟨r,hr,cond⟩ := uniform_disk M hδ i
  have hhalf : 0<r/2 := by positivity
  have small : closedBall (0:ℂ) (r/2) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  let K := closedBall (0:ℂ) (r/2) ×ˢ (Set.univ : Set Params)
  have hc : ContinuousOn (localLog M δ i) K := by
    intro q hq
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_const
    exact tendsto_finsetSum _ (fun j _ => (ratio_continuous δ i j).continuousAt.clog ((cond q.1 (small hq.1)).1 q.2 j))
  obtain ⟨C,bound⟩ := ((isCompact_closedBall (0:ℂ) (r/2)).prod (isCompact_univ (X := Params))).bddAbove_image
    (f := fun q => ‖localLog M δ i q‖) hc.norm
  let B := max 1 C
  have hB : 0<B := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨r/2,B,hhalf,hB,?_⟩
  intro L a
  let Z := DiamondSourceJets.partition M δ i a
  let N : ℝ := Fintype.card (Site L)
  have hN : 0<N := Nat.cast_pos.mpr Fintype.card_pos
  have zero : Z 0=1 := by
    simp [Z,DiamondSourceJets.partition,unpack,localLog,ratio_zero]
  have noZero (z : ℂ) (hz : z∈ball 0 (r/2)) : Z z≠0 := by
    rw [show Z z=_ from source_integral M δ i a z]
    exact div_ne_zero ((cond z (small (ball_subset_closedBall hz))).2 L a) (Complex.ofReal_ne_zero.mpr (Z_pos ..).ne')
  have diff : DifferentiableOn ℂ Z (ball 0 (r/2)) := fun z hz =>
    (DiamondSourceJets.derivatives M δ i a (fun w hw => (cond w hw).1)
      (small (ball_subset_closedBall hz))).1.differentiableAt.differentiableWithinAt
  have upper (z : ℂ) (hz : z∈ball 0 (r/2)) : ‖Z z‖≤Real.exp (B*N) := by
    change ‖∫ s, DiamondSourceJets.tilted M δ i a z s ∂finiteLaw L M δ‖≤Real.exp (B*N)
    apply (norm_integral_le_of_norm_le_const (μ := (finiteLaw L M δ : Measure (Site L → Spin)))
      (f := DiamondSourceJets.tilted M δ i a z) (C := Real.exp (B*N)) ?_).trans_eq
    · simp
    · apply ae_of_all
      intro s
      rw [unpack,norm_prod]
      have h (v : Site L) : ‖Complex.exp (localLog M δ i (z,a v,s v))‖≤Real.exp B := by
        rw [Complex.norm_exp,Real.exp_le_exp]
        exact (Complex.re_le_norm _).trans ((bound ⟨_,⟨ball_subset_closedBall hz,Set.mem_univ _⟩,rfl⟩).trans (le_max_right ..))
      have pp := Finset.prod_le_prod (s := Finset.univ) (fun v _ => norm_nonneg _) (fun v _ => h v)
      simpa only [Finset.prod_const,Finset.card_univ,←Real.exp_nat_mul,N,mul_comm B] using pp
  exact DiamondLogDisk.controlled_log hhalf (mul_pos hB hN) diff noZero zero upper

def linear (M : ℕ) (δ : ℝ) (i : Fin 3) (a : Site L → Profile) (s : Site L → Spin) :=
  (-((4*M+2:ℕ):ℝ)/4) * ∑ v, ∑ j, (a v j).val * DiamondSource.Y (Real.tanh δ) i (s v)
def curvature (M : ℕ) (δ : ℝ) (i : Fin 3) (a : Site L → Profile) (s : Site L → Spin) :=
  -(1/4:ℝ) * ∑ v, ∑ j, (a v j).val^2 * DiamondSource.J (4*M+2) (Real.tanh δ) i (s v)

theorem jets_zero (M : ℕ) (δ : ℝ) (i : Fin 3) (a : Site L → Profile) (s : Site L → Spin) :
    DiamondSourceJets.tilted M δ i a 0 s=1 ∧
    DiamondSourceJets.exponent M (DiamondSourceJets.first δ i) a 0 s=linear M δ i a s ∧
    DiamondSourceJets.exponent M (DiamondSourceJets.second δ i) a 0 s=curvature M δ i a s := by
  have linear_eq := fun (v : Site L) (j : Fin 4) => ratio_zero δ i j (a v,s v)
  simp only [DiamondSourceJets.tilted,DiamondSourceJets.exponent,DiamondSourceJets.logTerm,
    DiamondSourceJets.first,DiamondSourceJets.second,ratio_zero,Complex.log_one,Finset.sum_const_zero,mul_zero,
    Complex.exp_zero,DiamondSourceJets.dr,DiamondSourceJets.ddr,zero_mul,Complex.cosh_zero,Complex.sinh_zero,
    one_mul,zero_add,add_zero,div_one,true_and]
  constructor
  · simp [linear,DiamondSourceJets.slope]
  · unfold curvature DiamondSource.J DiamondSourceJets.slope DiamondSourceJets.accel
    push_cast
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro j _
    ring

end
end AKLT.DiamondBondPressure
