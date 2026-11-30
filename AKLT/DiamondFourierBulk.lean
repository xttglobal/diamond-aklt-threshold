/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondBulkProbe
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! Finite Parseval on a cell group, applied to a translated linear
statistic. This turns a variance estimate for each character into the
quadratic estimate for arbitrary real coefficients. -/
namespace AKLT.DiamondFourierBulk
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def fourier (f : G → ℂ) (χ : AddChar G ℂ) := ∑ x, χ x*f x

private theorem kernel_sum (x y : G) :
    (∑ χ : AddChar G ℂ, χ x*conj (χ y)) = if x=y then (Fintype.card G:ℂ) else 0 := by
  have ident (χ : AddChar G ℂ) : χ (x-y)=χ x*conj (χ y) := by
    rw [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]
  simpa only [ident,sub_eq_zero] using AddChar.sum_apply_eq_ite (x-y)

theorem parseval (f : G → ℂ) : (∑ χ : AddChar G ℂ, Complex.normSq (fourier f χ))=
    (Fintype.card G:ℝ)*∑ x, Complex.normSq (f x) := by
  have expand (χ : AddChar G ℂ) : (Complex.normSq (fourier f χ):ℂ)=
      ∑ x, ∑ y, (χ x*conj (χ y))*(f x*conj (f y)) := by
    rw [←Complex.mul_conj,fourier,map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [map_mul]; ring
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,expand,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  simp only [←Finset.sum_mul,kernel_sum,ite_mul,zero_mul]
  simp [←Complex.mul_conj]

def shiftedSum (f g : G → ℂ) (t : G) := ∑ x, f x*g (x+t)

theorem shifted_fourier (f g : G → ℂ) (χ : AddChar G ℂ) :
    fourier (shiftedSum f g) χ = fourier f (-χ) * fourier g χ := by
  unfold fourier shiftedSum
  rw [Finset.sum_mul]
  conv_lhs => simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [←Equiv.sum_comp (Equiv.addLeft x) (fun t => χ t*g t)]
  simp only [Finset.mul_sum,Equiv.coe_addLeft,AddChar.map_add_eq_mul,AddChar.neg_apply',mul_assoc]
  exact Finset.sum_congr rfl fun t _ => by
    have hn : χ x≠0 := norm_ne_zero_iff.mp ((χ.norm_apply x).trans_ne one_ne_zero)
    field_simp [hn] <;> ring

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
theorem linear_bound (μ : Measure X) [IsProbabilityMeasure μ] (u : G → C(X,ℂ)) (f : G → ℂ)
    (B : ℝ) (mode : ∀ χ : AddChar G ℂ,
      (∫ s, Complex.normSq (fourier (fun x => u x s) χ) ∂μ) ≤ Fintype.card G*B)
    (invar : ∀ t : G,
      (∫ s, Complex.normSq (shiftedSum f (fun x => u x s) t) ∂μ)=
      ∫ s, Complex.normSq (∑ x, f x*u x s) ∂μ) :
    (∫ s, Complex.normSq (∑ x, f x*u x s) ∂μ) ≤ B*∑ x, Complex.normSq (f x) := by
  let N : ℝ := Fintype.card G
  have nN : 0<N := Nat.cast_pos.mpr Fintype.card_pos
  have eq (s : X) : N*∑ t, Complex.normSq (shiftedSum f (fun x => u x s) t)=
      ∑ χ : AddChar G ℂ, Complex.normSq (fourier f (-χ)) * Complex.normSq (fourier (fun x => u x s) χ) := by
    simpa only [shifted_fourier,map_mul] using (parseval (shiftedSum f (fun x => u x s))).symm
  have int {F : X → ℝ} (h : Continuous F) : Integrable F μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e := integral_congr_ae (ae_of_all μ eq)
  rw [integral_const_mul,integral_finsetSum _ (fun t _ => int (by unfold shiftedSum; fun_prop)),
    integral_finsetSum _ (fun χ _ => int (by unfold fourier; fun_prop))] at e
  simp only [integral_const_mul,invar,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun χ _ => mul_le_mul_of_nonneg_left (mode χ)
    (Complex.normSq_nonneg (fourier f (-χ))))
  rw [←Finset.sum_mul,show (∑ χ, Complex.normSq (fourier f (-χ)))=∑ χ, Complex.normSq (fourier f χ) from
    Equiv.sum_comp (Equiv.neg _) (fun χ => Complex.normSq (fourier f χ)),parseval] at bound
  apply le_of_mul_le_mul_left (a := N*N) _ (mul_pos nN nN)
  dsimp only [N] at *
  linarith only [e,bound]

end
end AKLT.DiamondFourierBulk
