/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.PolynomialSiteHomogeneity
import AKLT.ConstantGraphGround
import Foundations.Spin.ClebschGordan.BidegreeAction

/-! Diagonal SU2 substitution on the many-site polynomial ring. -/
noncomputable section
namespace AKLT
open MvPolynomial Foundations.Spin
variable {V : Type*} [Fintype V] [DecidableEq V]

def manySpinPolynomialAction (g : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial (V × Fin 2) ℂ →ₐ[ℂ] MvPolynomial (V × Fin 2) ℂ :=
  aeval fun i => ∑ j : Fin 2, g j i.2 • X (i.1,j)

@[simp] theorem manySpinPolynomialAction_X (g : Matrix (Fin 2) (Fin 2) ℂ) (i : V × Fin 2) :
    manySpinPolynomialAction g (X i) = ∑ j : Fin 2, g j i.2 • X (i.1,j) :=
  aeval_X _ _

theorem manySpinPolynomialAction_mul (g h : Matrix (Fin 2) (Fin 2) ℂ) :
    manySpinPolynomialAction (V := V) (g*h) =
      (manySpinPolynomialAction g).comp (manySpinPolynomialAction h) := by
  ext1 i
  simp only [AlgHom.comp_apply, manySpinPolynomialAction_X, map_sum, map_smul,
    Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_comm]

@[simp] theorem manySpinPolynomialAction_one :
    manySpinPolynomialAction (V := V) 1 = AlgHom.id ℂ _ := by
  ext1 i
  simp [Matrix.one_apply]

theorem manySpinPolynomialAction_mem (d : V → ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ)
    (p : MvPolynomial (V × Fin 2) ℂ) (member : p ∈ ManySpinPolynomial d) :
    manySpinPolynomialAction g p ∈ ManySpinPolynomial d := by
  rw [manySpinPolynomial_mem_iff_site_homogeneous] at member ⊢
  intro v
  apply spinWeighted_aeval (member v)
  intro i
  apply IsWeightedHomogeneous.sum
  intro j hj
  apply (weightedHomogeneousSubmodule ℂ (polynomialSiteWeight v)
    (polynomialSiteWeight v i)).smul_mem
  exact isWeightedHomogeneous_X ℂ (polynomialSiteWeight v) (i.1,j)

def manyPolySpinAction (d : V → ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    ManySpinPolynomial d →ₗ[ℂ] ManySpinPolynomial d where
  toFun p := ⟨manySpinPolynomialAction g p.val, manySpinPolynomialAction_mem d g p.val p.property⟩
  map_add' p q := Subtype.ext (map_add _ _ _)
  map_smul' c p := Subtype.ext ((manySpinPolynomialAction g).toLinearMap.map_smul c p.val)

def manyPolySpinRep (d : V → ℕ) : Representation ℂ SU2 (ManySpinPolynomial d) where
  toFun g := manyPolySpinAction d g.val
  map_one' := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    exact congrArg (fun f : MvPolynomial (V × Fin 2) ℂ →ₐ[ℂ] MvPolynomial (V × Fin 2) ℂ => f p.val)
      manySpinPolynomialAction_one
  map_mul' g h := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    exact congrArg (fun f : MvPolynomial (V × Fin 2) ℂ →ₐ[ℂ] MvPolynomial (V × Fin 2) ℂ => f p.val)
      (manySpinPolynomialAction_mul g.val h.val)

theorem manySpinPolynomialAction_bracket (g : Matrix (Fin 2) (Fin 2) ℂ) (i j : V) :
    manySpinPolynomialAction g (graphSpinBracket i j) = g.det • graphSpinBracket i j := by
  simp [graphSpinBracket, Matrix.det_fin_two, Fin.sum_univ_two, Algebra.smul_def]
  ring

theorem graphSpinBracket_invariant (g : SU2) (i j : V) :
    manySpinPolynomialAction g.val (graphSpinBracket i j) = graphSpinBracket i j := by
  rw [manySpinPolynomialAction_bracket, (Matrix.mem_specialUnitaryGroup_iff.mp g.property).2,
    one_smul]

theorem graphBracketProduct_invariant (g : SU2) (edges : Finset (V × V)) :
    manySpinPolynomialAction g.val (graphBracketProduct edges) = graphBracketProduct edges := by
  simp only [graphBracketProduct, map_prod, graphSpinBracket_invariant]

theorem graphPolynomialMultiply_intertwines (g : SU2) (edges : Finset (V × V))
    (r : V → ℕ) (p : ManySpinPolynomial r) :
    graphPolynomialMultiply edges r (manyPolySpinRep r g p) =
      manyPolySpinRep (graphSpinDegree edges + r) g (graphPolynomialMultiply edges r p) := by
  apply Subtype.ext
  change graphBracketProduct edges * manySpinPolynomialAction g.val p.val =
    manySpinPolynomialAction g.val (graphBracketProduct edges * p.val)
  rw [map_mul, graphBracketProduct_invariant]

end AKLT
