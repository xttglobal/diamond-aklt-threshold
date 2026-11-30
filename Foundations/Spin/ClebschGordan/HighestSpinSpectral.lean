/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.HighestSpinProjection
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Physical highest-spin spectral identification

Completeness of the unitary CG map and
distinct total-Casimir eigenvalues identify the highest-spin image with
the exact maximal-spin eigenspace.
-/

noncomputable section
namespace Foundations.Spin

/-- The highest admissible summand has doubled spin n+m. -/
@[simp] theorem cgDegree_zero (n m : ℕ) : cgDegree n m 0 = n + m := by
  simp [cgDegree]

/-- Each CG coordinate sees precisely its physical Casimir eigenvalue. -/
theorem clebschGordan_casimir_coordinate (n m : ℕ) (v : SpinPair n m) (r : CGIndex n m) :
    clebschGordan n m (pairJsq n m v) r =
      spinCasimirEigenvalue (cgDegree n m r) • clebschGordan n m v r := by
  rw [clebschGordan_casimir]
  rfl

/-- A maximal-Casimir eigenvector has no lower-spin CG coordinate. -/
theorem highestCasimir_coordinate_zero (n m : ℕ) (v : SpinPair n m)
    (hv : pairJsq n m v = spinCasimirEigenvalue (n + m) • v)
    (r : CGIndex n m) (hr : r ≠ 0) : clebschGordan n m v r = 0 := by
  have hh := clebschGordan_casimir_coordinate n m v r
  rw [hv, map_smul] at hh
  change spinCasimirEigenvalue (n + m) • (clebschGordan n m v r) =
    spinCasimirEigenvalue (cgDegree n m r) • (clebschGordan n m v r) at hh
  have hz : (spinCasimirEigenvalue (cgDegree n m r) - spinCasimirEigenvalue (n + m)) •
      clebschGordan n m v r = 0 := by rw [sub_smul, hh, sub_self]
  apply (smul_eq_zero.mp hz).resolve_left
  apply sub_ne_zero.mpr
  simpa only [cgDegree_zero] using (cgCasimirEigenvalue_injective n m).ne hr

/-- The highest-spin image is exactly the maximal physical Casimir eigenspace. -/
theorem highestSpinRange_eq_eigenspace (n m : ℕ) :
    highestSpinRange n m = Module.End.eigenspace (pairJsq n m).toLinearMap (spinCasimirEigenvalue (n + m)) := by
  ext v
  rw [Module.End.mem_eigenspace_iff]
  constructor
  · rintro ⟨u, hu⟩
    change cgPhysicalSummand n m 0 u = v at hu
    rw [← hu]
    change pairJsq n m (cgPhysicalSummand n m 0 u) =
      spinCasimirEigenvalue (n + m) • cgPhysicalSummand n m 0 u
    have hs : ((cgDegree n m 0 : ℂ) / 2 * ((cgDegree n m 0 : ℂ) / 2 + 1)) =
        spinCasimirEigenvalue (n + m) := by rw [cgDegree_zero]; rfl
    exact (cgPhysicalSummand_casimir n m 0 u).trans
      (congrArg (fun c : ℂ => c • cgPhysicalSummand n m 0 u) hs)
  · intro hv
    have hc : clebschGordan n m v = PiLp.single 2 0 (clebschGordan n m v 0) := by
      ext r k
      by_cases hr : r = 0
      · subst r; simp
      · have hz := highestCasimir_coordinate_zero n m v hv r hr
        simp [hz, hr]
    have hh := congrArg (clebschGordan n m).symm hc
    rw [LinearIsometryEquiv.symm_apply_apply, clebschGordan_symm_single] at hh
    exact ⟨clebschGordan n m v 0, hh.symm⟩

/-- The physical highest-spin projection is precisely the orthogonal spectral projection
of the total Casimir for ((n+m)/2)((n+m)/2+1). -/
theorem highestSpinProjection_spectral (n m : ℕ) :
    highestSpinProjection n m =
      (Module.End.eigenspace (pairJsq n m).toLinearMap (spinCasimirEigenvalue (n + m))).starProjection := by
  unfold highestSpinProjection
  congr 1
  exact highestSpinRange_eq_eigenspace n m

end Foundations.Spin
