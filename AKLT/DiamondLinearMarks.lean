/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondMarkedGraph

/-! Powers of a linear spin statistic on the spin-two reference graph.
Summing over labelled positions after a strand hits one of the marks
removes exactly that position, including when two positions coincide. -/
namespace AKLT.DiamondLinearMarks
open MeasureTheory DiamondStars DiamondExpansion DiamondErasure DiamondMarkedGraph
open scoped InnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def weight (ends : E → V × V) (s : V → Spin) :=
  ∏ e, (1 + inner ℝ (s (ends e).1).val (s (ends e).2).val)
def stat (w : V → ℝ) (a : Fin 3) (s : V → Spin) := ∑ v, w v * (s v).val a
def raw (ends : E → V × V) (w : V → ℝ) (a : Fin 3) (r : ℕ) :=
  ∫ s, stat w a s ^ r * weight ends s ∂Measure.pi (fun _ : V => area)
def coeff {r : ℕ} (w : V → ℝ) (p : Fin r → V) := ∏ j, w (p j)
def uniform (a : Fin 3) {r : ℕ} (_ : Fin r) : Color := some a

private theorem integrable_positions {r : ℕ} (ends : E → V × V) (p : Fin r → V)
    (m : Fin r → Color) : Integrable (fun s : V → Spin =>
      (∏ j, leg (m j) (s (p j))) * weight ends s) (Measure.pi (fun _ : V => area)) := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  apply Continuous.mul
  · apply continuous_finsetProd _
    intro j _
    cases h : m j <;> simp [leg] <;> fun_prop
  · unfold weight; fun_prop

theorem raw_diagrams (ends : E → V × V) (w : V → ℝ) (a : Fin 3) (r : ℕ) :
    raw ends w a r = ∑ p : Fin r → V, coeff w p * ∑ c, diagram ends p (uniform a) c := by
  have unroll (s : V → Spin) : stat w a s ^ r =
      ∑ p : Fin r → V, coeff w p * ∏ j, leg (uniform a j) (s (p j)) := by
    rw [stat,Finset.sum_pow']
    simp [Fintype.piFinset_univ,coeff,uniform,leg,Finset.prod_mul_distrib]
  simp only [raw,unroll,Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro p _
    rw [integral_const_mul, ← graph_integral]; rfl
  · intro p _
    exact (integrable_positions ends p (uniform a)).const_mul _

theorem raw_nonneg (ends : E → V × V) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (a : Fin 3) (r : ℕ) :
    0 ≤ raw ends w a r := by
  rw [raw_diagrams]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (Finset.prod_nonneg fun j _ => hw (p j))
    (Finset.sum_nonneg fun c _ => diagram_nonneg ..)

/-- Prescribing the position of the erased labelled mark produces a
single factor of the site's weight and the complete lower moment. -/
theorem hit_sum (ends : E → V × V) (w : V → ℝ) (a : Fin 3) (r : ℕ) (j : Fin (r+1)) (x : V) :
    (∑ p : Fin (r+1) → V, if p j=x then
      coeff w p * ∑ c, diagram ends p (remove (uniform a) j) c else 0) =
      w x * raw ends w a r := by
  rw [raw_diagrams,Finset.mul_sum]
  let e := Fin.insertNthEquiv (fun _ : Fin (r+1) => V) j
  rw [← e.sum_comp, Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp only [e,Fin.insertNthEquiv_apply,Fin.insertNth_apply_same,Fintype.sum_ite_eq']
  change coeff w (j.insertNth x p) * (∑ c, diagram ends (j.insertNth x p) (remove (uniform a) j) c) =
    w x * (coeff w p * ∑ c, diagram ends p (uniform a) c)
  have hc : coeff w (j.insertNth x p) = w x * coeff w p := by
    unfold coeff
    rw [Fin.prod_univ_succAbove _ j]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  rw [hc,mul_assoc]
  apply congrArg (fun z : ℝ => w x*(coeff w p*z))
  rw [← graph_integral,← graph_integral]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s
  dsimp only
  apply congrArg (fun m : ℝ => m*_)
  rw [Fin.prod_univ_succAbove _ j]
  simp [remove,uniform,leg,Fin.succAbove_ne]

def response (ends : E → V × V) (w : V → ℝ) (a : Fin 3) (r : ℕ) (x : V) (D : Finset E) :=
  ∑ p : Fin r → V, coeff w p * ∑ c ∈ assignments D, exposed a x (localColor ends p (uniform a) c)

private theorem cons_diagram (ends : E → V × V) (a : Fin 3) {r : ℕ} (p : Fin r → V)
    (x : V) (c : E → Color) :
    diagram ends (Fin.cons x p) (uniform a) c = exposed a x (localColor ends p (uniform a) c) := by
  have localProd (v : V) (s : Spin) :
      (∏ k, leg (localColor ends (Fin.cons x p) (uniform a) c v k) s) =
      (if x=v then s.val a else 1) * ∏ k, leg (localColor ends p (uniform a) c v k) s := by
    rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fin.prod_univ_succ]
    by_cases h : x=v <;> simp [localColor,h,uniform,leg,mul_assoc]
  unfold diagram exposed
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
  congr 1
  · simp [moment,localProd]
  · apply Finset.prod_congr rfl
    intro v hv
    simp [moment,localProd,Ne.symm (Finset.mem_erase.mp hv).1]

theorem raw_succ (ends : E → V × V) (w : V → ℝ) (a : Fin 3) (r : ℕ) :
    raw ends w a (r+1) = ∑ x, w x * response ends w a r x ∅ := by
  rw [raw_diagrams,← (Fin.consEquiv (fun _ : Fin (r+1) => V)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [response,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp [Fin.consEquiv, coeff, Fin.prod_univ_succ, cons_diagram, assignments,mul_assoc]

theorem response_nonneg (ends : E → V × V) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (a r x D) :
    0 ≤ response ends w a r x D :=
  Finset.sum_nonneg fun p _ => mul_nonneg (Finset.prod_nonneg fun j _ => hw (p j))
    (Finset.sum_nonneg fun _ _ => exposed_nonneg ..)

/-- After summing all positions of the labelled marks, a hit costs one
power of the statistic. Remaining active edges are distinct at each step. -/
theorem response_step (ends : E → V × V) (simple : ∀ e, (ends e).1 ≠ (ends e).2)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (a : Fin 3) (r : ℕ) (x : V) (D : Finset E) :
    3 * response ends w a (r+1) x D ≤
      (r+1:ℝ) * (w x * raw ends w a r) +
      ∑ e, ∑ b : Bool, if endAt ends e b=x ∧ e ∉ D then
        response ends w a (r+1) (endAt ends e (!b)) (insert e D) else 0 := by
  let A (p : Fin (r+1) → V) (j : Fin (r+1)) :=
    if p j=x then coeff w p * ∑ c, diagram ends p (remove (uniform a) j) c else 0
  let B (p : Fin (r+1) → V) (e : E) (b : Bool) :=
    if endAt ends e b=x ∧ e ∉ D then coeff w p *
      ∑ c ∈ assignments (insert e D), exposed a (endAt ends e (!b)) (localColor ends p (uniform a) c)
    else 0
  have position_bound (p : Fin (r+1) → V) :
      3 * (coeff w p * ∑ c ∈ assignments D, exposed a x (localColor ends p (uniform a) c)) ≤
        (∑ j, A p j) + ∑ e, ∑ b, B p e b := by
    have hn : 0 ≤ coeff w p := Finset.prod_nonneg fun j _ => hw (p j)
    have H := mul_le_mul_of_nonneg_left (restricted_step ends simple p (uniform a) a x D) hn
    rw [mul_left_comm]
    refine H.trans ?_
    simp only [mul_add,Finset.mul_sum,mul_ite,mul_zero]
    apply add_le_add
    · apply Finset.sum_le_sum
      intro j _
      by_cases h : p j=x
      · simp only [h,uniform, and_self,ite_true, A, true_and]
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hn
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun c _ _ => diagram_nonneg ..)
      · simp [h,A]
    · simp only [B,Finset.mul_sum,le_refl]
  rw [response, Finset.mul_sum]
  refine (Finset.sum_le_sum (fun p _ => position_bound p)).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_comm (t := Finset.univ (α := Fin (r+1)))]
  have hit (j : Fin (r+1)) : (∑ p, A p j) = w x * raw ends w a r := hit_sum ends w a r j x
  simp only [hit,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add_one]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : endAt ends e b=x ∧ e ∉ D <;> simp [B,h,response]

end
end AKLT.DiamondLinearMarks
