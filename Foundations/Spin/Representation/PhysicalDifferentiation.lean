/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.ActionDifferentiation

/-! # The physical generators are differentiated SU(2) actions

With covariant column substitution, the three
explicit subgroup tangents act as 2i Jz, i(Jplus+Jminus), and Jplus−Jminus.
-/

noncomputable section
namespace Foundations.Spin

/-- Differentiate the constructed physical representation along an SU(2) curve. -/
theorem hasDerivAt_spinRep (n : ℕ) {g : ℝ → SU2} {h : Matrix (Fin 2) (Fin 2) ℂ}
    {t : ℝ} (hg : ∀ i j, HasDerivAt (fun s => (g s).val i j) (h i j) t)
    (hgt : g t = 1) (v : SpinSpace n) :
    HasDerivAt (fun s => spinRep n (g s) v) (physicalOperator n (polyMatrixDifferential n h) v) t := by
  have hp := hasDerivAt_polySpinAction n hg (congrArg Subtype.val hgt) (polynomialModel n v)
  let C : PolySpin n →L[ℝ] SpinSpace n :=
    (polySpinCoordinates n).toLinearMap.toContinuousLinearMap.restrictScalars ℝ
  exact C.hasFDerivAt.comp_hasDerivAt t hp

/-- The diagonal subgroup differentiates to 2i Jz with the chosen sign convention. -/
theorem spinRep_su2Z_hasDerivAt (n : ℕ) (v : SpinSpace n) :
    HasDerivAt (fun t : ℝ => spinRep n (su2Z t) v) ((2 * Complex.I) • Jz n v) 0 := by
  have hh := hasDerivAt_spinRep n su2Z_hasDerivAt su2Z_zero v
  convert hh using 1
  apply (polynomialModel n).injective
  rw [map_smul, Jz, physicalOperator_model, physicalOperator_model]
  simp [polyMatrixDifferential, polyJz]
  module

/-- The imaginary off-diagonal subgroup differentiates to i(Jplus+Jminus). -/
theorem spinRep_su2X_hasDerivAt (n : ℕ) (v : SpinSpace n) :
    HasDerivAt (fun t : ℝ => spinRep n (su2X t) v)
      (Complex.I • (Jplus n v + Jminus n v)) 0 := by
  have hh := hasDerivAt_spinRep n su2X_hasDerivAt su2X_zero v
  convert hh using 1
  apply (polynomialModel n).injective
  rw [map_smul, map_add, Jplus, Jminus, physicalOperator_model,
    physicalOperator_model, physicalOperator_model]
  simp [polyMatrixDifferential, polyJplus, polyJminus, smul_add]

/-- The real off-diagonal subgroup differentiates to Jplus−Jminus. -/
theorem spinRep_su2Y_hasDerivAt (n : ℕ) (v : SpinSpace n) :
    HasDerivAt (fun t : ℝ => spinRep n (su2Y t) v) (Jplus n v - Jminus n v) 0 := by
  have hh := hasDerivAt_spinRep n su2Y_hasDerivAt su2Y_zero v
  convert hh using 1
  apply (polynomialModel n).injective
  rw [map_sub, Jplus, Jminus, physicalOperator_model,
    physicalOperator_model, physicalOperator_model]
  simp [polyMatrixDifferential, polyJplus, polyJminus, sub_eq_add_neg]

end Foundations.Spin
