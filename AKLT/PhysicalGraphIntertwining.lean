/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.ManyTensorPolynomial

/-! Full physical tensor equivariance of graph-bracket multiplication. -/
noncomputable section
set_option maxRecDepth 4000
namespace AKLT
open MvPolynomial Foundations.Spin
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem siteRename_action (g : Matrix (Fin 2) (Fin 2) ℂ) (v : V)
    (p : MvPolynomial (Fin 2) ℂ) :
    rename (fun a : Fin 2 => (v,a)) (spinPolynomialAction g p) =
      manySpinPolynomialAction g (rename (fun a : Fin 2 => (v,a)) p) := by
  have equal : (rename (fun a : Fin 2 => (v,a))).comp (spinPolynomialAction g) =
      (manySpinPolynomialAction g).comp (rename (fun a : Fin 2 => (v,a))) := by
    ext1 a
    simp only [AlgHom.comp_apply, spinPolynomialAction_X, map_sum, map_smul,
      rename_X, manySpinPolynomialAction_X]
  exact congrArg (fun f : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (V × Fin 2) ℂ => f p) equal

theorem manyPolynomialModel_intertwines (d : V → ℕ) (g : SU2) (v : SpinMany d) :
    manyPolynomialModel d (spinManyRep d g v) =
      manyPolySpinRep d g (manyPolynomialModel d v) := by
  have equal : (manyPolynomialModel d).toLinearMap.comp (spinManyRep d g) =
      (manyPolySpinRep d g).comp (manyPolynomialModel d).toLinearMap := by
    apply (spinManyBasis d).ext
    intro s
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [spinManyBasis_tprod, spinManyRep_tprod]
    apply Subtype.ext
    change (manyPolynomialModel d (PiTensorProduct.tprod ℂ
        (fun i => spinRep (d i) g (EuclideanSpace.single (s i) 1)))).val =
      manySpinPolynomialAction g.val (manyPolynomialModel d (PiTensorProduct.tprod ℂ
        (fun i => EuclideanSpace.single (s i) 1))).val
    rw [manyPolynomialModel_tprod, manyPolynomialModel_tprod]
    change (∏ i, rename (fun a : Fin 2 => (i,a))
        (polynomialModel (d i) (spinRep (d i) g (EuclideanSpace.single (s i) 1))).val) =
      manySpinPolynomialAction g.val (∏ i, rename (fun a : Fin 2 => (i,a))
        (polynomialModel (d i) (EuclideanSpace.single (s i) 1)).val)
    simp only [polynomialModel_intertwines, map_prod]
    apply Finset.prod_congr rfl
    intro i hi
    exact siteRename_action g.val i _
  exact LinearMap.congr_fun equal v

theorem constantGraphGroundMap_intertwines (d : ℕ) (edges : Finset (V × V))
    (r : V → ℕ) (degree : graphSpinDegree edges + r = fun _ => d)
    (g : SU2) (p : ManySpinPolynomial r) :
    constantGraphGroundMap d edges r degree (manyPolySpinRep r g p) =
      spinManyRep (fun _ : V => d) g (constantGraphGroundMap d edges r degree p) := by
  apply (manyPolynomialModel (fun _ : V => d)).injective
  rw [manyPolynomialModel_intertwines]
  change manyPolynomialModel (fun _ : V => d)
      ((manyPolynomialModel (fun _ : V => d)).symm _) =
    manyPolySpinRep (fun _ : V => d) g
      (manyPolynomialModel (fun _ : V => d) ((manyPolynomialModel (fun _ : V => d)).symm _))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  change graphBracketProduct edges * manySpinPolynomialAction g.val p.val =
    manySpinPolynomialAction g.val (graphBracketProduct edges * p.val)
  rw [map_mul, graphBracketProduct_invariant]

end AKLT
