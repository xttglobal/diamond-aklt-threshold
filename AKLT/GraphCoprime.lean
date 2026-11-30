/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.GraphPolynomial
import Mathlib.RingTheory.Coprime.Lemmas

/-! Coprimality of different undirected edge factors. Reverse orientations
must be excluded: their brackets are associates and cannot be counted twice. -/
noncomputable section
namespace AKLT
open MvPolynomial
variable {V : Type*} [DecidableEq V]

/-- An endpoint present only in the second edge gives an exact evaluation
which kills the first bracket and leaves the second equal to one or minus one. -/
theorem graphSpinBracket_not_dvd_of_missing_endpoint (i j k l v : V)
    (outside : v ≠ i ∧ v ≠ j) (endpoint : v = k ∨ v = l) (distinct : k ≠ l) :
    ¬ graphSpinBracket i j ∣ graphSpinBracket k l := by
  let coordinates : V × Fin 2 → ℂ := fun x =>
    if x.2 = 0 then (if x.1 = v then 0 else 1) else (if x.1 = v then 1 else 0)
  let evaluation := eval₂Hom (RingHom.id ℂ) coordinates
  have hfirst : evaluation (graphSpinBracket i j) = 0 := by
    simp [evaluation, graphSpinBracket, coordinates, outside.1.symm, outside.2.symm]
  have hsecond : evaluation (graphSpinBracket k l) ≠ 0 := by
    rcases endpoint with h | h
    · subst v
      simp [evaluation, graphSpinBracket, coordinates, distinct.symm]
    · subst v
      simp [evaluation, graphSpinBracket, coordinates, distinct]
  intro h
  have hm := map_dvd evaluation h
  rw [hfirst, zero_dvd_iff] at hm
  exact hsecond hm

/-- Different oriented pairs which are not reverse copies have different
undirected endpoint sets, so their brackets do not divide each other. -/
theorem graphSpinBracket_not_dvd (i j k l : V)
    (secondDistinct : k ≠ l) (different : (i,j) ≠ (k,l))
    (notReverse : (i,j) ≠ (l,k)) : ¬ graphSpinBracket i j ∣ graphSpinBracket k l := by
  have hmissing : ∃ v, (v ≠ i ∧ v ≠ j) ∧ (v = k ∨ v = l) := by
    by_contra h
    have hk : k = i ∨ k = j := by
      by_contra hn
      apply h
      exact ⟨k, by simp_all, Or.inl rfl⟩
    have hl : l = i ∨ l = j := by
      by_contra hn
      apply h
      exact ⟨l, by simp_all, Or.inr rfl⟩
    rcases hk with hk | hk <;> rcases hl with hl | hl
    · exact secondDistinct (hk.trans hl.symm)
    · exact different (by simp [hk, hl])
    · exact notReverse (by simp [hk, hl])
    · exact secondDistinct (hk.trans hl.symm)
  obtain ⟨v, hv, he⟩ := hmissing
  exact graphSpinBracket_not_dvd_of_missing_endpoint i j k l v hv he secondDistinct

theorem graphSpinBracket_isRelPrime (i j k l : V) (firstDistinct : i ≠ j)
    (secondDistinct : k ≠ l) (different : (i,j) ≠ (k,l))
    (notReverse : (i,j) ≠ (l,k)) :
    IsRelPrime (graphSpinBracket i j) (graphSpinBracket k l) :=
  (graphSpinBracket_irreducible i j firstDistinct).isRelPrime_iff_not_dvd.mpr
    (graphSpinBracket_not_dvd i j k l secondDistinct different notReverse)

/-- All individual edge divisibilities are equivalent to divisibility by the
whole graph product when every undirected edge is listed exactly once. -/
theorem graphBracketProduct_dvd_iff (edges : Finset (V × V))
    (simple : ∀ e ∈ edges, e.1 ≠ e.2)
    (noReverse : ∀ e ∈ edges, (e.2,e.1) ∉ edges)
    (p : MvPolynomial (V × Fin 2) ℂ) :
    graphBracketProduct edges ∣ p ↔ ∀ e ∈ edges, graphSpinBracket e.1 e.2 ∣ p := by
  constructor
  · intro h e he
    exact (Finset.dvd_prod_of_mem (fun e : V × V => graphSpinBracket e.1 e.2) he).trans h
  · intro h
    apply Finset.prod_dvd_of_isRelPrime _ h
    intro e he f hf different
    apply graphSpinBracket_isRelPrime _ _ _ _ (simple e he) (simple f hf) different
    intro reverse
    apply noReverse e he
    have hpair : (e.2, e.1) = f := by
      have h := congrArg Prod.swap reverse
      simpa only [Prod.swap_prod_mk, Prod.swap_swap] using h
    rw [hpair]
    exact hf

end AKLT
