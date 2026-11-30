/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Tactic

/-! Informational completeness on arbitrary finite sets of spin sites.
Stereographic coherent amplitudes have coefficients √(n choose k).
The chart denominator is the same positive scalar for every matrix entry. -/

namespace AKLT.DiamondTomography
noncomputable section
open MvPolynomial
open scoped ComplexConjugate

variable {ι : Type*}
private abbrev Poly (ι : Type*) := MvPolynomial (ι × Bool) ℂ

private def diagonal (z : ι → ℂ) (v : ι × Bool) : ℂ :=
  if v.2 then z v.1 else conj (z v.1)

private def cartesian (v : ι × Bool) : Poly ι :=
  X (v.1,false) + (if v.2 then C Complex.I else -C Complex.I) * X (v.1,true)

private lemma substitute (u : ι × Bool → ℂ) (P : Poly ι) :
    eval u (bind₁ cartesian P) = eval (fun v => eval u (cartesian v)) P :=
  eval₂Hom_bind₁ ..

/-- The independent real and imaginary coordinates give a Zariski-dense
set of assignments (conj z, z), also for products of sites. -/
theorem diagonal_ext {P Q : Poly ι}
    (h : ∀ z : ι → ℂ, eval (diagonal z) P = eval (diagonal z) Q) : P = Q := by
  have hc : bind₁ cartesian P = bind₁ cartesian Q := by
    apply MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
      (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
    intro u hu
    rw [substitute, substitute]
    choose r hr using (fun i => hu i (Set.mem_univ i))
    let z := fun i => (r (i,false) : ℂ) + Complex.I * r (i,true)
    have he : (fun v => eval u (cartesian v)) = diagonal z := by
      funext ⟨i,b⟩
      cases b <;> simp [z, diagonal, cartesian, ← hr]
    rw [he]
    exact h z
  apply MvPolynomial.funext
  intro u
  let v (p : ι × Bool) := if p.2 then (u (p.1,true)-u (p.1,false))/(2*Complex.I)
    else (u (p.1,true)+u (p.1,false))/2
  have he : (fun i => eval v (cartesian i)) = u := by
    funext ⟨i,b⟩
    cases b <;> simp [cartesian, v] <;> field_simp <;> ring
  have hh := congrArg (eval v) hc
  simpa only [substitute, he] using hh

variable [Fintype ι] [DecidableEq ι]
abbrev Index (ι : Type*) (n : ℕ) := ι → Fin (n+1)

private def powers {n : ℕ} (s t : Index ι n) : (ι × Bool) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => if v.2 then (t v.1).val else (s v.1).val

omit [DecidableEq ι] in
private theorem powers_eq {n : ℕ} (s t a b : Index ι n) :
    powers s t = powers a b ↔ s = a ∧ t = b := by
  constructor
  · intro h
    exact ⟨funext fun i => Fin.ext (congrArg (fun f : (ι × Bool) →₀ ℕ => f (i,false)) h),
      funext fun i => Fin.ext (congrArg (fun f : (ι × Bool) →₀ ℕ => f (i,true)) h)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def scale (n : ℕ) (s : Index ι n) : ℝ := ∏ i, Real.sqrt (n.choose (s i).val)

omit [DecidableEq ι] in
private theorem scale_pos (n : ℕ) (s : Index ι n) : 0 < scale n s :=
  Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (s i).isLt.le_pred)

def amplitude (n : ℕ) (z : ι → ℂ) (s : Index ι n) : ℂ :=
  (scale n s : ℂ) * ∏ i, (z i)^(s i).val

def coherentValue (n : ℕ) (A : Matrix (Index ι n) (Index ι n) ℂ) (z : ι → ℂ) : ℂ :=
  ∑ s, ∑ t, conj (amplitude n z s) * A s t * amplitude n z t

private def form (n : ℕ) (A : Matrix (Index ι n) (Index ι n) ℂ) : Poly ι :=
  ∑ s, ∑ t, monomial (powers s t) ((scale n s : ℂ) * A s t * scale n t)

private theorem form_eval (n : ℕ) (A : Matrix (Index ι n) (Index ι n) ℂ) (z : ι → ℂ) :
    eval (diagonal z) (form n A) = coherentValue n A z := by
  simp only [form, map_sum, coherentValue]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type]
  simp [diagonal, powers, Finset.prod_mul_distrib, amplitude]
  ring

private theorem form_coeff (n : ℕ) (A : Matrix (Index ι n) (Index ι n) ℂ) (s t : Index ι n) :
    coeff (powers s t) (form n A) = (scale n s : ℂ) * A s t * scale n t := by
  classical
  simp [form, coeff_sum, coeff_monomial, powers_eq, ite_and, Finset.sum_ite_irrel]

/-- All matrix entries on the full product Hilbert space are determined by
product-coherent diagonal values. This includes entangled density matrices. -/
theorem coherentValue_injective (n : ℕ) : Function.Injective (coherentValue (ι := ι) n) := by
  intro A B h
  have hf := diagonal_ext (P := form n A) (Q := form n B)
    (fun z => by simpa only [form_eval] using congrFun h z)
  ext s t
  have he := congrArg (coeff (powers s t)) hf
  simp only [form_coeff] at he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (scale_pos n s).ne')
    (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (scale_pos n t).ne') he)

end
end AKLT.DiamondTomography
