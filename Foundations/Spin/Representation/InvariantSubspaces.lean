/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.PhysicalDifferentiation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.RepresentationTheory.Irreducible

/-! # Differentiated stability of SU(2) invariant subspaces

Finite-dimensional complex subspaces are closed;
limits of difference quotients therefore preserve group-invariant subspaces.
-/

noncomputable section
open scoped Topology
namespace Foundations.Spin

/-- Derivatives of curves contained in a physical complex subspace remain in it. -/
theorem spinSubmodule_derivative_mem {n : ℕ} (S : Submodule ℂ (SpinSpace n))
    {f : ℝ → SpinSpace n} {f' : SpinSpace n} {t : ℝ}
    (hf : HasDerivAt f f' t) (hm : ∀ s, f s ∈ S) : f' ∈ S := by
  apply S.closed_of_finiteDimensional.mem_of_tendsto hf.tendsto_slope_zero
  exact Filter.Eventually.of_forall fun s =>
    (S.restrictScalars ℝ).smul_mem s⁻¹ (S.sub_mem (hm (t + s)) (hm t))

/-- A group-invariant subspace is stable under the physical magnetic operator. -/
theorem spinSubrepresentation_Jz_mem {n : ℕ} (S : Subrepresentation (spinRep n))
    {v : SpinSpace n} (hv : v ∈ S) : Jz n v ∈ S := by
  have hh := spinSubmodule_derivative_mem S.toSubmodule (spinRep_su2Z_hasDerivAt n v)
    (fun t => S.apply_mem_toSubmodule (su2Z t) hv)
  exact (S.toSubmodule.smul_mem_iff (by simp : (2 : ℂ) * Complex.I ≠ 0)).mp hh

/-- A group-invariant subspace is stable under the physical raising operator. -/
theorem spinSubrepresentation_Jplus_mem {n : ℕ} (S : Subrepresentation (spinRep n))
    {v : SpinSpace n} (hv : v ∈ S) : Jplus n v ∈ S := by
  have hx := spinSubmodule_derivative_mem S.toSubmodule (spinRep_su2X_hasDerivAt n v)
    (fun t => S.apply_mem_toSubmodule (su2X t) hv)
  have hy := spinSubmodule_derivative_mem S.toSubmodule (spinRep_su2Y_hasDerivAt n v)
    (fun t => S.apply_mem_toSubmodule (su2Y t) hv)
  have hh := S.toSubmodule.add_mem
    ((S.toSubmodule.smul_mem_iff Complex.I_ne_zero).mp hx) hy
  have he : Jplus n v + Jminus n v + (Jplus n v - Jminus n v) = (2 : ℂ) • Jplus n v := by module
  rw [he] at hh
  exact (S.toSubmodule.smul_mem_iff (by norm_num : (2 : ℂ) ≠ 0)).mp hh

/-- A group-invariant subspace is stable under the physical lowering operator. -/
theorem spinSubrepresentation_Jminus_mem {n : ℕ} (S : Subrepresentation (spinRep n))
    {v : SpinSpace n} (hv : v ∈ S) : Jminus n v ∈ S := by
  have hx := spinSubmodule_derivative_mem S.toSubmodule (spinRep_su2X_hasDerivAt n v)
    (fun t => S.apply_mem_toSubmodule (su2X t) hv)
  have hh := S.toSubmodule.sub_mem
    ((S.toSubmodule.smul_mem_iff Complex.I_ne_zero).mp hx)
    (spinSubrepresentation_Jplus_mem S hv)
  change Jminus n v ∈ S.toSubmodule
  simpa only [add_sub_cancel_left] using hh

end Foundations.Spin
