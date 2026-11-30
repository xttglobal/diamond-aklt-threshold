/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.Adjoints
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.RealDeriv

/-! # Explicit SU(2) subgroup curves

The diagonal and two real off-diagonal parameter
curves supply the three physical infinitesimal generators.
-/

noncomputable section
namespace Foundations.Spin

/-- A special unitary matrix from its unit complex row. -/
def su2OfRow (a b : ℂ) (h : a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b = 1) : SU2 :=
  ⟨!![a, b; -star b, star a], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, h, mul_comm, add_comm]
    · simp [Matrix.det_fin_two, h]⟩

/-- Diagonal SU(2) curve, with tangent diag(i,−i). -/
def su2Z (t : ℝ) : SU2 :=
  su2OfRow ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) 0 (by
    have h := Real.sin_sq_add_cos_sq t
    apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin, Complex.mul_re, Complex.mul_im, pow_two] at * <;> nlinarith)

/-- Imaginary off-diagonal SU(2) curve, with tangent i times the first Pauli matrix. -/
def su2X (t : ℝ) : SU2 :=
  su2OfRow (Real.cos t) (Complex.I * (Real.sin t : ℂ)) (by
    have h := Real.sin_sq_add_cos_sq t
    apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin, Complex.mul_re, Complex.mul_im, pow_two] at * <;> nlinarith)

/-- Real off-diagonal SU(2) curve, with tangent entries (0,1;−1,0). -/
def su2Y (t : ℝ) : SU2 :=
  su2OfRow (Real.cos t) (Real.sin t) (by
    have h := Real.sin_sq_add_cos_sq t
    apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin, Complex.mul_re, Complex.mul_im, pow_two] at * <;> nlinarith)

@[simp] theorem su2Z_zero : su2Z 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Z, su2OfRow, Matrix.one_apply]

@[simp] theorem su2X_zero : su2X 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2X, su2OfRow, Matrix.one_apply]

@[simp] theorem su2Y_zero : su2Y 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Y, su2OfRow, Matrix.one_apply]

/-- Exact one-parameter subgroup law for the diagonal curve. -/
theorem su2Z_add (s t : ℝ) : su2Z (s + t) = su2Z s * su2Z t := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, su2Z, su2OfRow, Matrix.mul_apply, Fin.sum_univ_two,
      Real.cos_add, Real.sin_add, mul_add, add_mul] <;> ring

/-- Exact one-parameter subgroup law for the imaginary off-diagonal curve. -/
theorem su2X_add (s t : ℝ) : su2X (s + t) = su2X s * su2X t := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, su2X, su2OfRow, Matrix.mul_apply, Fin.sum_univ_two,
      Real.cos_add, Real.sin_add, mul_add, add_mul] <;> ring

/-- Exact one-parameter subgroup law for the real off-diagonal curve. -/
theorem su2Y_add (s t : ℝ) : su2Y (s + t) = su2Y s * su2Y t := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, su2Y, su2OfRow, Matrix.mul_apply, Fin.sum_univ_two,
      Real.cos_add, Real.sin_add, mul_add, add_mul] <;> ring

/-- Tangent matrix of the diagonal subgroup at the identity. -/
theorem su2Z_hasDerivAt (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => (su2Z t).val i j) (!![Complex.I, 0; 0, -Complex.I] i j) 0 := by
  have hc : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) 0 0 := by
    simpa using (Real.hasDerivAt_cos 0).ofReal_comp
  have hs : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) 1 0 := by
    simpa using (Real.hasDerivAt_sin 0).ofReal_comp
  fin_cases i <;> fin_cases j
  · simpa [Pi.add_def, Pi.sub_def, Pi.neg_def, -Complex.ofReal_cos, -Complex.ofReal_sin, su2Z, su2OfRow] using hc.add (hs.const_mul Complex.I)
  · simpa [su2Z, su2OfRow] using (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  · simpa [su2Z, su2OfRow] using (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  · simpa [Pi.add_def, Pi.sub_def, Pi.neg_def, -Complex.ofReal_cos, -Complex.ofReal_sin, su2Z, su2OfRow, sub_eq_add_neg] using hc.sub (hs.const_mul Complex.I)

/-- Tangent matrix of the imaginary off-diagonal subgroup at the identity. -/
theorem su2X_hasDerivAt (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => (su2X t).val i j) (!![0, Complex.I; Complex.I, 0] i j) 0 := by
  have hc : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) 0 0 := by
    simpa using (Real.hasDerivAt_cos 0).ofReal_comp
  have hs : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) 1 0 := by
    simpa using (Real.hasDerivAt_sin 0).ofReal_comp
  fin_cases i <;> fin_cases j
  · simpa [-Complex.ofReal_cos, su2X, su2OfRow] using hc
  · simpa [-Complex.ofReal_sin, su2X, su2OfRow] using hs.const_mul Complex.I
  · simpa [-Complex.ofReal_sin, su2X, su2OfRow] using hs.const_mul Complex.I
  · simpa [-Complex.ofReal_cos, su2X, su2OfRow] using hc

/-- Tangent matrix of the real off-diagonal subgroup at the identity. -/
theorem su2Y_hasDerivAt (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => (su2Y t).val i j) (!![(0 : ℂ), 1; -1, 0] i j) 0 := by
  have hc : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) 0 0 := by
    simpa using (Real.hasDerivAt_cos 0).ofReal_comp
  have hs : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) 1 0 := by
    simpa using (Real.hasDerivAt_sin 0).ofReal_comp
  fin_cases i <;> fin_cases j
  · simpa [-Complex.ofReal_cos, su2Y, su2OfRow] using hc
  · simpa [Pi.neg_def, -Complex.ofReal_sin, su2Y, su2OfRow] using hs
  · simpa [Pi.neg_def, -Complex.ofReal_sin, su2Y, su2OfRow] using hs.neg
  · simpa [-Complex.ofReal_cos, su2Y, su2OfRow] using hc

end Foundations.Spin
