/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondPatch
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A real classical upper symbol bounds the quantum square after a
positive normalized matrix measurement. The argument also works for
sums of symbols on overlapping supports. -/
namespace AKLT.DiamondMeasurement
open MeasureTheory Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section
variable {X I : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] [Fintype I] [DecidableEq I]
abbrev Mat (I : Type*) := Matrix I I ℂ

def quant (μ : Measure X) (P : X → Mat I) (f : X → ℂ) : Mat I :=
  fun i j => ∫ x, f x * P x i j ∂μ

theorem trace_pos (R Q : Mat I) (hR : R.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (R*Q).trace.re := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hR.nonneg
  change R=B.conjTranspose*B at hB
  rw [hB,Matrix.trace_mul_cycle,Matrix.trace_mul_cycle]
  exact (RCLike.nonneg_iff.mp (hQ.mul_mul_conjTranspose_same B).trace_nonneg).1

theorem first (μ : Measure X) [IsFiniteMeasure μ] (P : X → Mat I)
    (hP : ∀ i j, Continuous fun x => P x i j) (f : X → ℂ) (hf : Continuous f) (R : Mat I) :
    (∫ x, f x*(R*P x).trace ∂μ) = (R * quant μ P f).trace := by
  have cont {g : X → ℂ} (hg : Continuous g) : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply, dotProduct,Finset.mul_sum,quant]
  have eq (x : X) (i j : I) : f x*(R i j*P x j i) = R i j*(f x*P x j i) := by ring
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ => cont (by fun_prop))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_finsetSum _ (fun j _ => cont (by fun_prop))]
    simp only [integral_const_mul]

private theorem square_trace (R A P : Mat I) (z : ℂ) :
    (R*((z • (1:Mat I)-A)*P*(z • (1:Mat I)-A))).trace =
      z^2*(R*P).trace-z*((R*A)*P).trace-z*((A*R)*P).trace+((A*R*A)*P).trace := by
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_smul,
    Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
  have c (U V W : Mat I) : (U*(V*W)).trace=((W*U)*V).trace := by
    rw [←Matrix.mul_assoc,Matrix.trace_mul_cycle]
  rw [c R P A,c R (A*P) A]
  simp only [Matrix.mul_assoc,sq]
  ring

/-- Kadison's inequality tested in an arbitrary positive state, obtained
by integrating the pointwise positive sandwich. -/
theorem second (μ : Measure X) [IsFiniteMeasure μ] (P : X → Mat I)
    (hP : ∀ i j, Continuous fun x => P x i j) (hp : ∀ x, (P x).PosSemidef)
    (unit : quant μ P (fun _ => 1)=1) (Y : X → ℝ) (hY : Continuous Y)
    (A R : Mat I) (herm : A.IsHermitian) (hR : R.PosSemidef)
    (mean : quant μ P (fun x => (Y x:ℂ))=A) :
    (R*A^2).trace.re ≤ ∫ x, Y x^2 * (R*P x).trace.re ∂μ := by
  let y (x : X) : ℂ := Y x
  have hy : Continuous y := Complex.continuous_ofReal.comp hY
  have tr (B : Mat I) : Continuous (fun x => (B*P x).trace) := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,dotProduct]
    fun_prop
  have int {g : X → ℂ} (hg : Continuous g) : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let F (x : X) := y x^2*(R*P x).trace-y x*((R*A)*P x).trace-
    y x*((A*R)*P x).trace+((A*R*A)*P x).trace
  have pos (x : X) : 0 ≤ (F x).re := by
    rw [show F x = _ from (square_trace R A (P x) (y x)).symm]
    let D := y x • (1:Mat I) - A
    have hd : D.conjTranspose=D := by simp [D,y,Matrix.conjTranspose_sub,herm.eq]
    exact trace_pos _ _ hR (by simpa only [hd] using (hp x).mul_mul_conjTranspose_same D)
  have integ := integral_nonneg (μ := μ) (f := fun x => (F x).re) pos
  have hf : Continuous F := by dsimp [F]; fun_prop
  have hF : (∫ x, (F x).re ∂μ) = (∫ x, F x ∂μ).re := integral_re (int hf)
  rw [hF] at integ
  unfold F at integ
  rw [integral_add (int (by fun_prop)) (int (tr _)),integral_sub (int (by fun_prop)) (int (by fun_prop)),
    integral_sub (int (by fun_prop)) (int (by fun_prop)),
    first μ P hP y hy (R*A),first μ P hP y hy (A*R),mean] at integ
  have hlast := first μ P hP (fun _ => 1) continuous_const (A*R*A)
  simp only [one_mul,unit,Matrix.mul_one] at hlast
  rw [hlast] at integ
  have cv (x : X) : (y x^2*(R*P x).trace).re = Y x^2*(R*P x).trace.re := by
    simp [y,← Complex.ofReal_pow]
  simp only [Complex.add_re,Complex.sub_re] at integ
  have hY2 : (∫ x, (y x^2*(R*P x).trace).re ∂μ) =
      (∫ x, y x^2*(R*P x).trace ∂μ).re := integral_re (int ((hy.pow 2).mul (tr R)))
  rw [←hY2] at integ
  simp_rw [cv] at integ
  rw [sq,←Matrix.mul_assoc]
  linarith

end
end AKLT.DiamondMeasurement
