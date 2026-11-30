/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.TensorGenerators

/-! # Physical SU(2) subgroup derivatives on two spins

The tensor-product derivatives identify
2i Jz_total, i(Jplus_total+Jminus_total), and Jplus_total−Jminus_total.
-/

noncomputable section
open scoped TensorProduct
namespace Foundations.Spin

/-- Diagonal subgroup derivative on the Hilbert tensor product. -/
theorem spinPairRep_su2Z_hasDerivAt (n m : ℕ) (v : SpinPair n m) :
    HasDerivAt (fun t : ℝ => spinPairRep n m (su2Z t) v) ((2 * Complex.I) • pairJz n m v) 0 := by
  have hh := hasDerivAt_spinPairRep n m su2Z_hasDerivAt su2Z_zero v
  have hf (p : ℕ) : physicalOperator p (polyMatrixDifferential p !![Complex.I, 0; 0, -Complex.I]) =
      (2 * Complex.I) • Jz p := by
    apply ContinuousLinearMap.ext
    intro x
    exact (hasDerivAt_spinRep p su2Z_hasDerivAt su2Z_zero x).unique (spinRep_su2Z_hasDerivAt p x)
  rw [hf n, hf m] at hh
  convert hh using 1
  simp only [pairJz, spinPairLift, TensorProduct.mapL_smul_left,
    TensorProduct.mapL_smul_right, add_apply, smul_apply]
  module

/-- Imaginary off-diagonal subgroup derivative on the Hilbert tensor product. -/
theorem spinPairRep_su2X_hasDerivAt (n m : ℕ) (v : SpinPair n m) :
    HasDerivAt (fun t : ℝ => spinPairRep n m (su2X t) v)
      (Complex.I • (pairJplus n m v + pairJminus n m v)) 0 := by
  have hh := hasDerivAt_spinPairRep n m su2X_hasDerivAt su2X_zero v
  have hf (p : ℕ) : physicalOperator p (polyMatrixDifferential p !![0, Complex.I; Complex.I, 0]) =
      Complex.I • (Jplus p + Jminus p) := by
    apply ContinuousLinearMap.ext
    intro x
    exact (hasDerivAt_spinRep p su2X_hasDerivAt su2X_zero x).unique (spinRep_su2X_hasDerivAt p x)
  rw [hf n, hf m] at hh
  convert hh using 1
  simp only [pairJplus, pairJminus, spinPairLift, TensorProduct.mapL_smul_left,
    TensorProduct.mapL_smul_right, TensorProduct.mapL_add_left, TensorProduct.mapL_add_right,
    add_apply, smul_apply]
  module

/-- Real off-diagonal subgroup derivative on the Hilbert tensor product. -/
theorem spinPairRep_su2Y_hasDerivAt (n m : ℕ) (v : SpinPair n m) :
    HasDerivAt (fun t : ℝ => spinPairRep n m (su2Y t) v)
      (pairJplus n m v - pairJminus n m v) 0 := by
  have hh := hasDerivAt_spinPairRep n m su2Y_hasDerivAt su2Y_zero v
  have hf (p : ℕ) : physicalOperator p (polyMatrixDifferential p !![0, 1; -1, 0]) =
      Jplus p - Jminus p := by
    apply ContinuousLinearMap.ext
    intro x
    exact (hasDerivAt_spinRep p su2Y_hasDerivAt su2Y_zero x).unique (spinRep_su2Y_hasDerivAt p x)
  rw [hf n, hf m] at hh
  convert hh using 1
  simp only [pairJplus, pairJminus, spinPairLift, sub_eq_add_neg,
    ← neg_one_smul ℂ (Jminus n), ← neg_one_smul ℂ (Jminus m),
    TensorProduct.mapL_smul_left, TensorProduct.mapL_smul_right,
    TensorProduct.mapL_add_left, TensorProduct.mapL_add_right,
    add_apply, smul_apply]
  module

end Foundations.Spin
