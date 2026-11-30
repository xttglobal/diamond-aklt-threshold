/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.HighestSpinSpectral

/-! # Self-adjointness and maximality of the total physical Casimir

The differentiated tensor Casimir is self-adjoint
in the physical Hilbert metric. Its highest-spin eigenvalue is
strictly larger than every other admissible summand eigenvalue.
-/

noncomputable section
namespace Foundations.Spin

/-- The total lowering operator is the adjoint of the total raising operator. -/
theorem pairJminus_adjoint (n m : ℕ) : (pairJminus n m).adjoint = pairJplus n m := by
  rw [← pairJplus_adjoint, ContinuousLinearMap.adjoint_adjoint]

/-- The total physical Casimir is self-adjoint. -/
theorem pairJsq_adjoint (n m : ℕ) : (pairJsq n m).adjoint = pairJsq n m := by
  simp only [pairJsq, map_add, map_smulₛₗ, ContinuousLinearMap.adjoint_comp,
    pairJz_adjoint, pairJplus_adjoint, pairJminus_adjoint, map_div₀, map_one, map_ofNat]

/-- The highest spin has strictly greater Casimir than every other admissible spin. -/
theorem cgCasimir_lt_highest (n m : ℕ) (r : CGIndex n m) (hr : r ≠ 0) :
    (spinCasimirEigenvalue (cgDegree n m r)).re < (spinCasimirEigenvalue (n + m)).re := by
  have h0 := cgIndex_le_left n m r
  have h1 := cgIndex_le_right n m r
  have hr0 : 0 < r.val := by
    by_contra h
    apply hr
    apply Fin.ext
    simp only [Fin.val_zero]
    omega
  have hd : cgDegree n m r < n + m := by dsimp [cgDegree]; omega
  have hd' : (cgDegree n m r : ℝ) < ((n + m : ℕ) : ℝ) := by exact_mod_cast hd
  have hp : (0 : ℝ) ≤ cgDegree n m r := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ ((n + m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hs := mul_self_lt_mul_self hp hd'
  push_cast at hd' hq hs
  simp [spinCasimirEigenvalue, Complex.mul_re]
  nlinarith

end Foundations.Spin
