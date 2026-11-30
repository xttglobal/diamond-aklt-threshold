/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondPermutationAverage
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Exact sign averaging of both terms in the finite-volume pressure
curvature. The covariance subtraction is included. -/
namespace AKLT.DiamondSignSources
open MeasureTheory DiamondPermutationAverage
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G]
abbrev Signs (G : Type*) := G → Bool
def sign (σ : Signs G) (x : G) : ℝ := if σ x then 1 else -1
private def flip (i : G) : Signs G ≃ Signs G :=
  Function.Involutive.toPerm (fun σ j => if j=i then !(σ j) else σ j) (by
    intro σ; funext j; by_cases e : j=i <;> simp [e])

private theorem flip_sign (i j : G) (σ : Signs G) : sign (flip i σ) j=if j=i then -sign σ j else sign σ j := by
  by_cases e : j=i
  · subst j; cases h : σ i <;> simp [sign,flip,h]
  · simp [sign,flip,e]

theorem orthogonal (i j : G) : avg (fun σ : Signs G => sign σ i*sign σ j)=if i=j then 1 else 0 := by
  by_cases e : i=j
  · subst j
    have h (σ : Signs G) : sign σ i*sign σ i=1 := by cases h : σ i <;> simp [sign,h]
    simp only [h,if_true,avg_const]
  · let f (σ : Signs G) := sign σ i*sign σ j
    have h (σ : Signs G) : f (flip i σ)= -f σ := by simp [f,flip_sign,e,Ne.symm e]
    have he := avg_perm (flip i) f
    simp only [Function.comp_apply,h,avg,Finset.sum_neg_distrib,neg_div] at he
    rw [if_neg e]
    change avg f=0
    unfold avg
    linarith only [he]

theorem squares (a : G → ℝ) :
    avg (fun σ : Signs G => (∑ i, sign σ i*a i)^2)=∑ i, (a i)^2 := by
  have point (σ : Signs G) : (∑ i, sign σ i*a i)^2=∑ i, ∑ j, sign σ i*sign σ j*(a i*a j) := by
    simp only [sq,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have scale (i j : G) : avg (fun σ : Signs G => sign σ i*sign σ j*(a i*a j)) =
      (if i=j then 1 else 0)*(a i*a j) := by
    rw [←orthogonal]
    simp [avg,←Finset.sum_mul]; ring
  simp only [point,avg_sum,scale,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,sq]

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
theorem variance (μ : Measure X) [IsProbabilityMeasure μ] (F : G → C(X,ℝ)) :
    let U (σ : Signs G) (s : X) := ∑ i, sign σ i*F i s
    avg (fun σ => (∫ s, (U σ s)^2 ∂μ)-(∫ s, U σ s ∂μ)^2)=
      ∑ i, ((∫ s, (F i s)^2 ∂μ)-(∫ s, F i s ∂μ)^2) := by
  let U (σ : Signs G) (s : X) := ∑ i, sign σ i*F i s
  have int {g : X → ℝ} (h : Continuous g) : Integrable g μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc (σ : Signs G) : Continuous (U σ) := by unfold U; fun_prop
  have one (σ : Signs G) : (∫ s, U σ s ∂μ)=∑ i, sign σ i*∫ s, F i s ∂μ := by
    unfold U
    rw [integral_finsetSum _ (fun i _ => int (g := fun s => sign σ i*F i s) (by fun_prop))]
    simp only [integral_const_mul]
  have two : avg (fun σ : Signs G => ∫ s, U σ s^2 ∂μ)=∑ i, ∫ s, F i s^2 ∂μ := by
    unfold avg
    rw [←integral_finsetSum _ (fun σ _ => int (g := fun s => (U σ s)^2) ((hc σ).pow 2)),←integral_div]
    change (∫ s, avg (fun σ : Signs G => (∑ i, sign σ i*F i s)^2) ∂μ)=_
    simp_rw [squares]
    exact integral_finsetSum _ (fun i _ => int ((F i).continuous.pow 2))
  have distribute (f g : Signs G → ℝ) : avg (fun σ => f σ-g σ)=avg f-avg g := by
    simp [avg,Finset.sum_sub_distrib,sub_div]
  change avg (fun σ : Signs G => (∫ s, U σ s^2 ∂μ)-(∫ s, U σ s ∂μ)^2)=_
  rw [distribute,two]
  simp_rw [one,squares]
  rw [Finset.sum_sub_distrib]

variable [AddCommGroup G]
def source (g : G → Fin 4 → ℝ) (σ : Signs G) (p : G) (j : Fin 4) := ∑ t, sign σ t*g (p-t) j

theorem translates (g U : G → Fin 4 → ℝ) (σ : Signs G) :
    (∑ p, ∑ j, source g σ p j*U p j)=∑ t, sign σ t*∑ p, ∑ j, g p j*U (p+t) j := by
  simp only [source,Finset.sum_mul]
  trans ∑ t, ∑ p, ∑ j, sign σ t*g (p-t) j*U p j
  · conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [←Equiv.sum_comp (Equiv.addRight t) (fun p => ∑ j, sign σ t*g (p-t) j*U p j)]
  simp only [Equiv.coe_addRight,add_sub_cancel_right,Finset.mul_sum,mul_assoc]

theorem source_square (g : G → Fin 4 → ℝ) (p : G) (j : Fin 4) :
    avg (fun σ : Signs G => (source g σ p j)^2)=∑ t, (g (p-t) j)^2 := squares _

end
end AKLT.DiamondSignSources
