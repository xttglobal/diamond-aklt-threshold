/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondDisintegration

/-! A pin factor in a physical coherent density has a continuous representative.
Fixing an interior configuration where its edge product is positive and
integrating the deleted stars recovers it by division by a positive continuous
function. This allows comparison of raw moments without a bound on the pin factor. -/
namespace AKLT.DiamondStarComparison
open MeasureTheory DiamondStars DiamondDisintegration DiamondReflection
noncomputable section
variable {P X : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P] [SecondCountableTopology P]
  [MeasurableSpace P] [BorelSpace P] [TopologicalSpace X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
variable {D : Type*} [Fintype D]

def removed (pins : D → Fin 4 → P × X → Spin) (q : P × X) (s : D → Spin) :=
  ∏ d, ∏ j, kernel (pins d j q) (s d)
def integrated (pins : D → Fin 4 → P × X → Spin) (q : P × X) :=
  ∏ d, star 4 1 (fun j => pins d j q)

theorem integrate_removed (pins : D → Fin 4 → P × X → Spin) (q : P × X) :
    (∫ s, removed pins q s ∂law D)=integrated pins q := by
  simpa only [removed,integrated,law,DiamondStars.star,pow_one] using integral_fintype_prod_eq_prod
    (μ := fun _ : D => area) (fun d s => ∏ j, kernel (pins d j q) s)

theorem integrated_pos (pins : D → Fin 4 → P × X → Spin) (q : P × X) :
    0 < integrated pins q := Finset.prod_pos fun d _ => star_pos ..

theorem integrated_continuous (pins : D → Fin 4 → P × X → Spin)
    (h : ∀ d j, Continuous (pins d j)) : Continuous (integrated pins) :=
  continuous_finsetProd _ fun d _ => (star_continuous 4 1).comp (continuous_pi fun j => h d j)

theorem boundary_continuous (pins : D → Fin 4 → P × X → Spin) (h : ∀ d j, Continuous (pins d j))
    (B : P → ℝ) (Q : X → ℝ) (R : C((P × X) × (D → Spin),ℝ))
    (factor : ∀ q s, R (q,s)=B q.1*Q q.2*removed pins q s) (x : X) (hx : 0<Q x) :
    Continuous B := by
  let I (p : P) := ∫ s, R ((p,x),s) ∂law D
  have hi : Continuous I := by
    have H := continuous_parametric_integral_of_continuous (μ := law D)
      (f := fun p s => R ((p,x),s)) (R.continuous.comp (by fun_prop)) isCompact_univ
    simpa only [I,Measure.restrict_univ] using H
  have eq (p : P) : B p=I p/(Q x*integrated pins (p,x)) := by
    apply (eq_div_iff (mul_pos hx (integrated_pos pins (p,x))).ne').mpr
    simp [I,factor,integral_const_mul,integrate_removed,mul_assoc]
  rw [funext eq]
  exact hi.div (continuous_const.mul ((integrated_continuous pins h).comp
    (continuous_id.prodMk continuous_const))) (fun p => (mul_pos hx (integrated_pos pins (p,x))).ne')

def total (μ : Measure P) (ν : Measure X) (R : C((P × X) × (D → Spin),ℝ)) (Y : C(X,ℝ)) :=
  ∫ u, Y u.1.2*R u ∂(μ.prod ν).prod (law D)

private theorem reduce (μ : Measure P) (ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (pins : D → Fin 4 → P × X → Spin) (B : P → ℝ) (Q : X → ℝ)
    (R : C((P × X) × (D → Spin),ℝ)) (factor : ∀ q s, R (q,s)=B q.1*Q q.2*removed pins q s)
    (Y : C(X,ℝ)) :
    total μ ν R Y = ∫ q : P × X, B q.1*(Y q.2*Q q.2)*integrated pins q ∂μ.prod ν := by
  unfold total
  rw [integral_prod (fun u => Y u.1.2*R u) ((Y.continuous.comp continuous_fst.snd |>.mul R.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro q
  simp_rw [factor,←mul_assoc,integral_const_mul,integrate_removed]
  ring

/-- A bound for the unnormalized free moment transfers with one factor
of the ratio of star extrema per deleted center. -/
theorem comparison (μ : Measure P) (ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (pins : D → Fin 4 → P × X → Spin) (hp : ∀ d j, Continuous (pins d j))
    (B : P → ℝ) (nb : ∀ p, 0≤B p) (Q : C(X,ℝ)) (nq : ∀ x, 0≤Q x)
    (x : X) (hx : 0<Q x) (R : C((P × X) × (D → Spin),ℝ))
    (factor : ∀ q s, R (q,s)=B q.1*Q q.2*removed pins q s) (Y : C(X,ℝ)) (ny : ∀ x, 0≤Y x)
    (lo hi C : ℝ) (hl : 0<lo) (hn : 0≤hi) (hc : 0≤C)
    (bounds : ∀ p : Fin 4 → Spin, lo≤star 4 1 p ∧ star 4 1 p≤hi)
    (moment : (∫ x, Y x*Q x ∂ν) ≤ C*∫ x, Q x ∂ν) :
    total μ ν R Y ≤ (hi/lo)^Fintype.card D*C*total μ ν R 1 := by
  let d := Fintype.card D
  have hB := boundary_continuous pins hp B Q R factor x hx
  have hG := integrated_continuous pins hp
  have bound (q : P × X) : lo^d ≤ integrated pins q ∧ integrated pins q≤hi^d := by
    constructor
    · simpa [integrated,d] using Finset.prod_le_prod (s := Finset.univ) (f := fun _ : D => lo)
        (fun _ _ => hl.le) (fun k _ => (bounds (fun j => pins k j q)).1)
    · simpa [integrated,d] using Finset.prod_le_prod (s := Finset.univ) (g := fun _ : D => hi)
        (fun k _ => (star_pos 4 1 (fun j => pins k j q)).le) (fun k _ => (bounds (fun j => pins k j q)).2)
  have int {f : P × X → ℝ} (h : Continuous f) : Integrable f (μ.prod ν) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have upper : total μ ν R Y ≤ hi^d*((∫ p, B p ∂μ)*(∫ x, Y x*Q x ∂ν)) := by
    rw [reduce μ ν pins B Q R factor,←integral_prod_mul _ _,←integral_const_mul]
    apply integral_mono (int (by fun_prop)) (int (by fun_prop))
    intro q
    dsimp only
    rw [mul_comm (hi^d)]
    exact mul_le_mul_of_nonneg_left (bound q).2 (mul_nonneg (nb _) (mul_nonneg (ny _) (nq _)))
  have lower : lo^d*((∫ p, B p ∂μ)*(∫ x, Q x ∂ν)) ≤ total μ ν R 1 := by
    rw [reduce μ ν pins B Q R factor,←integral_prod_mul _ _,←integral_const_mul]
    apply integral_mono (int (by fun_prop)) (int (by fun_prop))
    intro q
    dsimp only
    simp only [ContinuousMap.one_apply,one_mul]
    rw [mul_comm (lo^d)]
    exact mul_le_mul_of_nonneg_left (bound q).1 (mul_nonneg (nb _) (nq _))
  have nonnegMass := integral_nonneg (μ := μ) (f := B) nb
  refine upper.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left moment nonnegMass)
    (pow_nonneg hn _)).trans ?_)
  calc
    _ = (hi/lo)^d*C*(lo^d*((∫ p, B p ∂μ)*(∫ x, Q x ∂ν))) := by
      rw [div_pow]; field_simp [hl.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (mul_nonneg (pow_nonneg (div_nonneg hn hl.le) _) hc)

end
end AKLT.DiamondStarComparison
