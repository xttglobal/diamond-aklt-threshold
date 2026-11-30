/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondPatch
import Mathlib.Topology.Algebra.MvPolynomial

/-! Coherent diagonals of arbitrary mixed physical patch restrictions,
in homogeneous spinor coordinates. The surviving scalar multiplier is the
sum of the squared residual polynomials evaluated at the boundary. -/
namespace AKLT.DiamondPatchLaw
open Foundations.Spin DiamondState DiamondWalk DiamondPatch
open scoped ComplexConjugate
noncomputable section

def evaluation {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ) (z : V × Fin 2 → ℂ) :
    SpinMany d →ₗ[ℂ] ℂ :=
  (MvPolynomial.aeval z).toLinearMap.comp
    ((ManySpinPolynomial d).subtype.comp (manyPolynomialModel d).toLinearMap)

def row {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ) (z : V × Fin 2 → ℂ)
    (s : SpinConfiguration d) := evaluation d z (spinManyBasis d s)

private theorem column {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ) (z : V × Fin 2 → ℂ)
    (v : SpinConfiguration d → ℂ) :
    ∑ s, row d z s * v s = evaluation d z ((spinManyBasis d).equivFun.symm v) := by
  have h := congrArg (evaluation d z) ((spinManyBasis d).sum_equivFun ((spinManyBasis d).equivFun.symm v))
  simpa only [LinearEquiv.apply_symm_apply, map_sum, map_smul, smul_eq_mul, row, mul_comm] using h

def quadratic {I : Type*} [Fintype I] (a : I → ℂ) (R : Matrix I I ℂ) : ℂ :=
  ∑ s, ∑ t, a s * R s t * conj (a t)

private theorem quadratic_gram {I : Type*} [Fintype I] (a : I → ℂ) (T : Matrix I I ℂ) :
    quadratic a (T*T.conjTranspose) = ∑ k, (∑ s, a s*T s k) * conj (∑ t, a t*T t k) := by
  simp only [quadratic, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
    Finset.mul_sum, Finset.sum_mul, map_sum, map_mul]
  conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro s _
  ring

def diagonal {V : Finset Site} (R : Observable 1 V) (z : V × Fin 2 → ℂ) :=
  quadratic (row (fun _ : V => 4) z) R

theorem patch_diagonal (ω : State 1) (hω : FrustrationFree ω) (V : Finset Site)
    (E : Finset (V × V)) (bonds : ∀ e ∈ E, IsBond e.1.val e.2.val) :
    ∃ q : Config 1 V → ManySpinPolynomial (fun x => 4-graphSpinDegree E x),
      ∀ z : V × Fin 2 → ℂ, diagonal (ω.density V) z =
        (Complex.normSq (MvPolynomial.aeval z (graphBracketProduct E)) : ℂ) *
        ∑ k, (Complex.normSq (MvPolynomial.aeval z (q k).val) : ℂ) := by
  classical
  obtain ⟨T,hρ,hT⟩ := density_ground_columns ω hω V E bonds
  choose q hq using hT
  refine ⟨q,fun z => ?_⟩
  rw [diagonal, hρ, quadratic_gram, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [column]
  change MvPolynomial.aeval z (manyPolynomialModel _ _).val *
    conj (MvPolynomial.aeval z (manyPolynomialModel _ _).val) = _
  rw [hq k, map_mul, map_mul, ← Complex.mul_conj, ← Complex.mul_conj]
  ring

theorem residual_only {V : Type*} [Fintype V] (d : V → ℕ) (q : ManySpinPolynomial d)
    (z w : V × Fin 2 → ℂ) (agree : ∀ x, 0 < d x → ∀ j, z (x,j) = w (x,j)) :
    MvPolynomial.aeval z q.val = MvPolynomial.aeval w q.val := by
  classical
  apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
  rintro ⟨v,i⟩ hi _
  apply agree
  obtain ⟨e,he,hm⟩ := (MvPolynomial.mem_vars_iff_mem_support _).mp hi
  have support : (q.val.support : Set _) ⊆ manySpinDegrees d := q.property
  have deg : e (v,0) + e (v,1) = d v := support he v
  have nz := Finsupp.mem_support_iff.mp hm
  rcases (show i=0 ∨ i=1 by omega) with rfl | rfl <;> omega

/-- The scalar left after factoring out the physical brackets depends only
on the variables at unsaturated sites, even for entangled mixed states. -/
theorem patch_boundary_continuous (ω : State 1) (hω : FrustrationFree ω) (V : Finset Site)
    (E : Finset (V × V)) (bonds : ∀ e ∈ E, IsBond e.1.val e.2.val) :
    ∃ B : (({x : V // graphSpinDegree E x < 4} × Fin 2) → ℂ) → ℝ,
      Continuous B ∧ (∀ p, 0 ≤ B p) ∧ ∀ z : V × Fin 2 → ℂ, diagonal (ω.density V) z =
        (Complex.normSq (MvPolynomial.aeval z (graphBracketProduct E)) : ℂ) *
        B (fun p => z (p.1.val,p.2)) := by
  classical
  let extPin (p : ({x : V // graphSpinDegree E x < 4} × Fin 2) → ℂ) (a : V × Fin 2) :=
    if h : graphSpinDegree E a.1 < 4 then p (⟨a.1,h⟩,a.2) else 0
  obtain ⟨q,hq⟩ := patch_diagonal ω hω V E bonds
  refine ⟨fun p => ∑ k, Complex.normSq (MvPolynomial.aeval (extPin p) (q k).val),
    ?_, fun p => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _, fun z => ?_⟩
  · have hc : Continuous extPin := by
      apply continuous_pi
      intro a
      by_cases h : graphSpinDegree E a.1 < 4
      · simp only [extPin,dif_pos h]
        exact continuous_apply _
      · simp [extPin,h,continuous_const]
    apply continuous_finsetSum _
    intro k _
    exact Complex.continuous_normSq.comp ((q k).val.continuous_eval.comp hc)
  ·
    rw [hq, Complex.ofReal_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    congr 2
    apply residual_only
    intro x hx j
    simp [extPin, show graphSpinDegree E x < 4 by omega]

theorem patch_boundary (ω : State 1) (hω : FrustrationFree ω) (V : Finset Site)
    (E : Finset (V × V)) (bonds : ∀ e ∈ E, IsBond e.1.val e.2.val) :
    ∃ B : (({x : V // graphSpinDegree E x < 4} × Fin 2) → ℂ) → ℝ,
      (∀ p, 0 ≤ B p) ∧ ∀ z : V × Fin 2 → ℂ, diagonal (ω.density V) z =
        (Complex.normSq (MvPolynomial.aeval z (graphBracketProduct E)) : ℂ) *
        B (fun p => z (p.1.val,p.2)) := by
  obtain ⟨B,_,hB,he⟩ := patch_boundary_continuous ω hω V E bonds
  exact ⟨B,hB,he⟩

end
end AKLT.DiamondPatchLaw
