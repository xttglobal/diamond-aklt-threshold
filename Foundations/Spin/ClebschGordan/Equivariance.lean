/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.Decomposition
import Mathlib.Algebra.DirectSum.Module

/-! # Equivariance and direct-sum APIs of the unitary CG map

The independently defined coordinatewise SU(2)
action on the finite Hilbert direct sum intertwines the constructed CG
map. The same coordinates agree with the algebraic direct-sum API.
-/

noncomputable section
open Module
open scoped DirectSum
namespace Foundations.Spin

/-- Coordinatewise SU(2) action on the finite Hilbert direct sum. -/
def cgDirectSumAction (n m : ℕ) (g : SU2) : CGSpace n m →ₗ[ℂ] CGSpace n m where
  toFun v := WithLp.toLp 2 fun r => spinRep (cgDegree n m r) g (v r)
  map_add' v w := by ext r k; simp
  map_smul' c v := by ext r k; simp

/-- The direct sum of all physical spin representations. -/
def cgDirectSumRep (n m : ℕ) : Representation ℂ SU2 (CGSpace n m) where
  toFun := cgDirectSumAction n m
  map_one' := by ext v r k; simp [cgDirectSumAction]
  map_mul' g h := by
    ext v r k
    change spinRep (cgDegree n m r) (g * h) (v r) k =
      spinRep (cgDegree n m r) g (spinRep (cgDegree n m r) h (v r)) k
    rw [map_mul, Module.End.mul_apply]

/-- Direct-sum action on each entire coordinate summand. -/
theorem cgDirectSumRep_single (n m : ℕ) (g : SU2) (r : CGIndex n m)
    (v : SpinSpace (cgDegree n m r)) :
    cgDirectSumRep n m g (PiLp.single 2 r v) =
      PiLp.single 2 r (spinRep (cgDegree n m r) g v) := by
  ext s k
  by_cases h : s = r
  · subst s; simp [cgDirectSumRep, cgDirectSumAction]
  · simp [cgDirectSumRep, cgDirectSumAction, h]

/-- Every Hilbert direct-sum vector is the sum of its coordinate injections. -/
theorem cgDirectSum_sum_single (n m : ℕ) (v : CGSpace n m) :
    (∑ r : CGIndex n m, PiLp.single 2 r (v r)) = v := by
  ext r k
  simp

/-- The inverse CG decomposition intertwines all direct-sum and bidegree actions. -/
theorem cgPolynomialDecomposition_symm_intertwines (n m : ℕ) (g : SU2) (v : CGSpace n m) :
    (cgPolynomialDecomposition n m).symm (cgDirectSumRep n m g v) =
      biPolySpinRep n m g ((cgPolynomialDecomposition n m).symm v) := by
  rw [← cgDirectSum_sum_single n m v]
  simp only [map_sum, cgDirectSumRep_single, cgPolynomialDecomposition_symm_single,
    cgSummand_intertwines]

/-- The unitary Clebsch–Gordan map intertwines the independently constructed group actions. -/
theorem clebschGordan_intertwines (n m : ℕ) (g : SU2) (v : SpinPair n m) :
    clebschGordan n m (spinPairRep n m g v) = cgDirectSumRep n m g (clebschGordan n m v) := by
  apply (cgPolynomialDecomposition n m).symm.injective
  change (cgPolynomialDecomposition n m).symm
    (cgPolynomialDecomposition n m (biPolyTensorModel n m (spinPairRep n m g v))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, biPolyTensorModel_intertwines,
    cgPolynomialDecomposition_symm_intertwines]
  simp [clebschGordan]

/-- The algebraic direct sum and the finite Hilbert direct sum have the same linear coordinates. -/
def cgAlgebraicDirectSumEquiv (n m : ℕ) :
    (⨁ r : CGIndex n m, SpinSpace (cgDegree n m r)) ≃ₗ[ℂ] CGSpace n m :=
  (DirectSum.linearEquivFunOnFintype ℂ (CGIndex n m) (fun r => SpinSpace (cgDegree n m r))).trans
    (WithLp.linearEquiv 2 ℂ (∀ r : CGIndex n m, SpinSpace (cgDegree n m r))).symm

/-- Agreement with each algebraic direct-sum injection. -/
theorem cgAlgebraicDirectSumEquiv_lof (n m : ℕ) (r : CGIndex n m)
    (v : SpinSpace (cgDegree n m r)) :
    cgAlgebraicDirectSumEquiv n m (DirectSum.lof ℂ (CGIndex n m)
      (fun r => SpinSpace (cgDegree n m r)) r v) = PiLp.single 2 r v := by
  change WithLp.toLp 2 ((DirectSum.linearEquivFunOnFintype ℂ (CGIndex n m)
    (fun r => SpinSpace (cgDegree n m r))) (DirectSum.lof ℂ (CGIndex n m)
      (fun r => SpinSpace (cgDegree n m r)) r v)) = _
  rw [DirectSum.linearEquivFunOnFintype_lof]
  rfl

end Foundations.Spin
