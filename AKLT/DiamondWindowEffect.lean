/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondMagnetic

/-! Contraction of a pure finite density with a positive exterior
measurement effect. The surviving density acts on the full physical
magnetic basis of the window, and its trace pairs every observable
with the original tensor product of the observable and the effect. -/
namespace AKLT.DiamondWindowEffect
open MeasureTheory Matrix DiamondMagnetic DiamondMeasurement
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def contract (v : I × J → ℂ) (B : Matrix J J ℂ) : Matrix I I ℂ :=
  let V : Matrix I J ℂ := fun i j => v (i,j)
  V * B.transpose * V.conjTranspose

theorem positive (v : I × J → ℂ) (B : Matrix J J ℂ) (hp : B.PosSemidef) :
    (contract v B).PosSemidef := hp.transpose.mul_mul_conjTranspose_same _

theorem trace_contract (v : I × J → ℂ) (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    ((contract v B)*A).trace =
      ((Matrix.vecMulVec v (star v))*(Matrix.kronecker A B)).trace := by
  let W : Matrix I J ℂ := fun i j => v (i,j)
  change ((W*B.transpose*W.conjTranspose)*A).trace=_
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply,Matrix.conjTranspose_apply,
    W,Matrix.kronecker_apply,Matrix.vecMulVec_apply,Pi.star_apply,Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by rw [Matrix.kronecker,Matrix.kronecker_apply]; ring

theorem killed (v : I × J → ℂ) (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (h : ∀ k : J, A *ᵥ (fun i => v (i,k))=0) : ((contract v B)*A).trace=0 := by
  let V : Matrix I J ℂ := fun i k => v (i,k)
  have hz : A*V=0 := by
    ext i k
    exact congrFun (h k) i
  change ((V*B.transpose*V.conjTranspose)*A).trace=0
  rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,←Matrix.mul_assoc,hz,Matrix.zero_mul,Matrix.zero_mul,Matrix.trace_zero]

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
theorem quant_positive (μ : Measure X) [IsFiniteMeasure μ] (P : X → Matrix I I ℂ)
    (cont : ∀ i j, Continuous (fun x => P x i j)) (p : ∀ x, (P x).PosSemidef)
    (w : C(X,ℝ)) (hw : ∀ x, 0≤w x) : (quant μ P (fun x => (w x:ℂ))).PosSemidef := by
  let K (x : X) : Matrix I I ℂ := w x • P x
  have hk (x : X) : (K x).PosSemidef := (p x).smul (hw x)
  have hc (i j : I) : Continuous (fun x => K x i j) :=
    (Complex.continuous_ofReal.comp w.continuous).mul (cont i j)
  let Q : Matrix I I ℂ := fun i j => ∫ x, K x i j ∂μ
  change Q.PosSemidef
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    change conj (∫ x, K x j i ∂μ) = ∫ x, K x i j ∂μ
    rw [←integral_conj]
    exact integral_congr_ae (ae_of_all _ fun x => congrFun (congrFun (hk x).isHermitian.eq i) j)
  · intro u
    let F (x : X) := star u ⬝ᵥ (K x *ᵥ u)
    have pt (x : X) : 0≤F x := (hk x).dotProduct_mulVec_nonneg u
    have eq : (star u ⬝ᵥ (Q *ᵥ u))=∫ x, F x ∂μ := by
      have int {f : X → ℂ} (hf : Continuous f) := hf.integrable_of_hasCompactSupport
        (μ := μ) (HasCompactSupport.of_compactSpace _)
      simp only [F,Q,dotProduct,Matrix.mulVec,Finset.mul_sum]
      rw [integral_finsetSum _ (fun i _ => int (by fun_prop))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => int (by fun_prop))]
      simp only [integral_const_mul,integral_mul_const]
    rw [eq]
    have realF (x : X) : F x=((F x).re:ℂ) := Complex.ext rfl (RCLike.nonneg_iff.mp (pt x)).2
    rw [integral_congr_ae (ae_of_all _ realF),integral_complex_ofReal]
    exact_mod_cast integral_nonneg (μ := μ) (fun x => (RCLike.nonneg_iff.mp (pt x)).1)

end
end AKLT.DiamondWindowEffect
