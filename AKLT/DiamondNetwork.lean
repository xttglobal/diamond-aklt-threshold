/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondTrace
import AKLT.DiamondPolarization

/-! Binary tensor stability under arbitrary wiring. The bijection from paired
letters to site slots records the wiring, including repeated bond copies and
the two opposite matrix-index contractions. -/
namespace AKLT.DiamondNetwork
noncomputable section
open DiamondTrace

def evalOn {I : Type*} [Fintype I] [DecidableEq I] (T : (I → Bool) → ℂ) (z : I → ℂ) : ℂ :=
  ∑ b, T b * ∏ i, if b i then z i else 1

theorem sum_bits (n : ℕ) (f : (Fin (n+1) → Bool) → ℂ) :
    ∑ u, f u = (∑ v, f (Fin.cons false v)) + ∑ v, f (Fin.cons true v) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f, Fintype.sum_prod_type]
  rw [Fintype.sum_bool]
  exact add_comm _ _

theorem eval_eq (n : ℕ) (T : Tensor n) (z : Fin n → ℂ) :
    eval n T z = evalOn T z := by
  induction n with
  | zero =>
    simp [eval,evalOn]
    exact congrArg T (Subsingleton.elim ..)
  | succ n ih =>
    rw [eval, ih, ih]
    unfold evalOn
    conv_rhs => rw [sum_bits]
    simp only [evalOn, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, face,
      Bool.false_eq_true, ↓reduceIte, one_mul, Finset.mul_sum, Fin.tail]
    congr 1
    apply Finset.sum_congr rfl
    intros
    ring

def repeated : (k : ℕ) → (Fin k → Bool) → (Fin (2*k) → Bool)
  | 0,_ => Fin.elim0
  | k+1,b => Fin.cons (b 0) (Fin.cons (b 0) (repeated k (Fin.tail b)))

theorem trace_sum (k : ℕ) (T : Tensor (2*k)) :
    pairedTrace k T = ∑ b, T (repeated k b) := by
  induction k with
  | zero => simp [pairedTrace,repeated]
  | succ k ih =>
    rw [pairedTrace, ih, sum_bits, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    simp [contract, face, repeated, Fin.tail_cons]

variable {V J : Type*} [Fintype V] [Fintype J] [DecidableEq J]

/-- Arbitrary bijection between contraction order and site order. -/
def assembled {k} (e : Fin (2*k) ≃ V × J) (T : V → (J → Bool) → ℂ) : Tensor (2*k) :=
  fun b => ∏ v, T v (fun j => b (e.symm (v,j)))

private def assign {k} (e : Fin (2*k) ≃ V × J) : (Fin (2*k) → Bool) ≃ (V → J → Bool) where
  toFun b v j := b (e.symm (v,j))
  invFun f i := f (e i).1 (e i).2
  left_inv b := by funext i; simp
  right_inv f := by funext v j; simp

theorem eval_assembled {k} (e : Fin (2*k) ≃ V × J) (T : V → (J → Bool) → ℂ)
    (z : Fin (2*k) → ℂ) :
    eval (2*k) (assembled e T) z = ∏ v, evalOn (T v) (fun j => z (e.symm (v,j))) := by
  classical
  rw [eval_eq]
  unfold evalOn
  rw [Fintype.prod_sum, ← (assign e).sum_comp]
  apply Finset.sum_congr (Finset.ext (by simp))
  intro b _
  rw [Finset.prod_mul_distrib]
  unfold assembled
  congr 1
  let f (p : V × J) : ℂ := if b (e.symm p) then z (e.symm p) else 1
  calc
    _ = ∏ p : V × J, f p := (e.symm.prod_comp (fun i => if b i then z i else 1)).symm
    _ = _ := Fintype.prod_prod_type f

/-- The contracted finite sum with both letters of every bond index equal
is nonzero for any wiring of stable local tensors at common radius r>1. -/
theorem network_ne_zero {k} (e : Fin (2*k) ≃ V × J) {r : ℝ} (hr : 1 < r)
    (T : V → (J → Bool) → ℂ)
    (hT : ∀ v z, (∀ j, ‖z j‖ < r) → evalOn (T v) z ≠ 0) :
    (∑ b, ∏ v, T v (fun j => repeated k b (e.symm (v,j)))) ≠ 0 := by
  change (∑ b, assembled e T (repeated k b)) ≠ 0
  rw [← trace_sum]
  apply pairedTrace_ne_zero k hr
  intro z hz
  rw [eval_assembled]
  exact Finset.prod_ne_zero_iff.mpr fun v _ => hT v _ (fun j => hz _)

end
end AKLT.DiamondNetwork
