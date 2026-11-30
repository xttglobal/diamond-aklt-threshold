/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.AsanoContraction

/-! Multiaffine trace contraction. The coefficient array is indexed by all
input and output bits; order the letters by the chosen matching. Tracing a
pair sums the 00 and 11 entries, with every spectator bit retained. -/

namespace AKLT.DiamondTrace
noncomputable section
abbrev Tensor (n : ℕ) := (Fin n → Bool) → ℂ

def face {n} (T : Tensor (n+1)) (b : Bool) : Tensor n := fun s => T (Fin.cons b s)

def eval : (n : ℕ) → Tensor n → (Fin n → ℂ) → ℂ
  | 0,T,_ => T Fin.elim0
  | n+1,T,z => eval n (face T false) (Fin.tail z) + z 0 * eval n (face T true) (Fin.tail z)

def Stable {n : ℕ} (r : ℝ) (T : Tensor n) : Prop :=
  ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ < r) → eval n T z ≠ 0

private lemma eval_add (n : ℕ) (T U : Tensor n) (z : Fin n → ℂ) :
    eval n (T+U) z = eval n T z + eval n U z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [eval]
    rw [show face (T+U) false = face T false + face U false by rfl,
      show face (T+U) true = face T true + face U true by rfl, ih, ih]
    ring

def contract {n} (T : Tensor (n+2)) : Tensor n :=
  face (face T false) false + face (face T true) true

/-- The strict radius gain is used only on the trace letter, which is
evaluated at r⁻² after the two active variables are rescaled by r. -/
theorem contract_stable {n : ℕ} {r : ℝ} (hr : 1 < r) (T : Tensor (n+2)) (h : Stable r T) :
    Stable r (contract T) := by
  intro z hz
  let A := eval n (face (face T false) false) z
  let B := eval n (face (face T true) false) z
  let C := eval n (face (face T false) true) z
  let D := eval n (face (face T true) true) z
  have stable : AsanoContraction.DiskStable A (B*r) (C*r) (D*r^2) := by
    intro s t hs ht
    let u : Fin (n+2) → ℂ := Fin.cons ((r:ℂ)*s) (Fin.cons ((r:ℂ)*t) z)
    have bound (v : ℂ) (hv : ‖v‖ < 1) : ‖(r:ℂ)*v‖ < r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      simpa using mul_lt_mul_of_pos_left hv (show 0<r by linarith)
    have hu : ∀ i, ‖u i‖ < r := Fin.forall_fin_succ.mpr
      ⟨bound s hs, Fin.forall_fin_succ.mpr ⟨bound t ht,hz⟩⟩
    have hn := h u hu
    simp only [u, eval, Fin.cons_zero, Fin.tail_cons] at hn
    dsimp [A,B,C,D]
    convert hn using 1 <;> ring
  have nz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have small : ‖((r:ℂ)^2)⁻¹‖ < 1 := by
    rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact inv_lt_one_of_one_lt₀ (by nlinarith : 1 < r^2)
  have htrace := AsanoContraction.asanoTrace stable _ small
  rw [contract, eval_add]
  change A+D ≠ 0
  simpa [mul_assoc,nz] using htrace

/-- Full binary trace over k pairs after their indices have been ordered
as (input₁,output₁,...,inputₖ,outputₖ). -/
def pairedTrace : (k : ℕ) → Tensor (2*k) → ℂ
  | 0,T => T Fin.elim0
  | k+1,T => pairedTrace k (contract T)

theorem pairedTrace_ne_zero (k : ℕ) {r : ℝ} (hr : 1 < r) (T : Tensor (2*k))
    (h : Stable r T) : pairedTrace k T ≠ 0 := by
  induction k with
  | zero => exact h Fin.elim0 (fun i => Fin.elim0 i)
  | succ k ih => exact ih (contract T) (contract_stable hr T h)

end
end AKLT.DiamondTrace
