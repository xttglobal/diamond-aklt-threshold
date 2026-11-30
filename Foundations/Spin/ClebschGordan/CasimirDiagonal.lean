/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.SummandGenerators

/-! # Diagonalization of the physical total Casimir

The unitary CG coordinates diagonalize
the differentiated total Casimir. Distinct admissible summands have
distinct eigenvalues.
-/

noncomputable section
namespace Foundations.Spin

/-- Casimir eigenvalue for doubled physical spin. -/
def spinCasimirEigenvalue (p : ℕ) : ℂ := (p : ℂ) / 2 * ((p : ℂ) / 2 + 1)

/-- Distinct nonnegative physical spins have distinct Casimir eigenvalues. -/
theorem spinCasimirEigenvalue_injective : Function.Injective spinCasimirEigenvalue := by
  intro p q h
  have hr := congrArg Complex.re h
  simp [spinCasimirEigenvalue, Complex.mul_re, Complex.div_re] at hr
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rcases lt_trichotomy p q with hlt | heq | hgt
  · have hc : (p : ℝ) < q := by exact_mod_cast hlt
    nlinarith
  · exact heq
  · have hc : (q : ℝ) < p := by exact_mod_cast hgt
    nlinarith

/-- Coordinatewise multiplication by the physical Casimir eigenvalues. -/
def cgCasimirDiagonal (n m : ℕ) : CGSpace n m →ₗ[ℂ] CGSpace n m where
  toFun v := WithLp.toLp 2 fun r => spinCasimirEigenvalue (cgDegree n m r) • v r
  map_add' v w := by ext r k; simp [smul_add]
  map_smul' c v := by ext r k; simp [smul_smul, mul_comm]

/-- The diagonal Casimir acts by its required scalar on each whole direct-sum coordinate. -/
theorem cgCasimirDiagonal_single (n m : ℕ) (r : CGIndex n m)
    (v : SpinSpace (cgDegree n m r)) :
    cgCasimirDiagonal n m (PiLp.single 2 r v) =
      PiLp.single 2 r (spinCasimirEigenvalue (cgDegree n m r) • v) := by
  ext s k
  by_cases h : s = r
  · subst s; simp [cgCasimirDiagonal]
  · simp [cgCasimirDiagonal, h]

/-- The inverse unitary CG map diagonalizes the total physical Casimir. -/
theorem clebschGordan_symm_casimir (n m : ℕ) (v : CGSpace n m) :
    (clebschGordan n m).symm (cgCasimirDiagonal n m v) =
      pairJsq n m ((clebschGordan n m).symm v) := by
  rw [← cgDirectSum_sum_single n m v]
  simp only [map_sum, cgCasimirDiagonal_single, clebschGordan_symm_single,
    map_smul, cgPhysicalSummand_casimir, spinCasimirEigenvalue]

/-- Diagonalization of the differentiated total Casimir. -/
theorem clebschGordan_casimir (n m : ℕ) (v : SpinPair n m) :
    clebschGordan n m (pairJsq n m v) = cgCasimirDiagonal n m (clebschGordan n m v) := by
  apply (clebschGordan n m).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply, clebschGordan_symm_casimir,
    LinearIsometryEquiv.symm_apply_apply]

/-- The eigenvalues on all admissible summands are distinct. -/
theorem cgCasimirEigenvalue_injective (n m : ℕ) :
    Function.Injective (fun r : CGIndex n m => spinCasimirEigenvalue (cgDegree n m r)) :=
  spinCasimirEigenvalue_injective.comp (cgDegree_injective n m)

end Foundations.Spin
