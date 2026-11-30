/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.TensorIntertwining

/-! # Differentiated total-spin generators on the Hilbert tensor product

The product rule gives the sum of the two factor
infinitesimal actions. These operators have their physical tensor-adjoint
relations in the product Hilbert metric.
-/

noncomputable section
open scoped TensorProduct
namespace Foundations.Spin

instance spinPairComplete (n m : ℕ) : CompleteSpace (SpinPair n m) :=
  FiniteDimensional.complete ℂ _

instance spinPairNormedReal (n m : ℕ) : NormedSpace ℝ (SpinPair n m) where
  __ := (inferInstance : Module ℝ (SpinPair n m))
  norm_smul_le c v := by
    rw [← algebraMap_smul ℂ c v]
    exact (norm_smul_le (algebraMap ℝ ℂ c) v).trans_eq (by rw [norm_algebraMap'])

/-- The continuous bilinear pure-tensor map. -/
def spinPairTmul (n m : ℕ) : SpinSpace n →L[ℂ] SpinSpace m →L[ℂ] SpinPair n m :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (TensorProduct.mk ℂ (SpinSpace n) (SpinSpace m))).toContinuousLinearMap

/-- The total lift of two factor operators. -/
def spinPairLift (n m : ℕ) (A : SpinSpace n →L[ℂ] SpinSpace n) (B : SpinSpace m →L[ℂ] SpinSpace m) :
    SpinPair n m →L[ℂ] SpinPair n m :=
  TensorProduct.mapL A (ContinuousLinearMap.id ℂ (SpinSpace m)) +
    TensorProduct.mapL (ContinuousLinearMap.id ℂ (SpinSpace n)) B

@[simp] theorem spinPairLift_tmul (n m : ℕ) (A : SpinSpace n →L[ℂ] SpinSpace n)
    (B : SpinSpace m →L[ℂ] SpinSpace m) (v : SpinSpace n) (w : SpinSpace m) :
    spinPairLift n m A B (v ⊗ₜ[ℂ] w) = A v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] B w := by
  simp [spinPairLift]

/-- The total magnetic operator. -/
def pairJz (n m : ℕ) := spinPairLift n m (Jz n) (Jz m)
/-- The total raising operator. -/
def pairJplus (n m : ℕ) := spinPairLift n m (Jplus n) (Jplus m)
/-- The total lowering operator. -/
def pairJminus (n m : ℕ) := spinPairLift n m (Jminus n) (Jminus m)

/-- The total raising and lowering operators are Hilbert adjoints. -/
theorem pairJplus_adjoint (n m : ℕ) : (pairJplus n m).adjoint = pairJminus n m := by
  simp [pairJplus, pairJminus, spinPairLift, Jplus_adjoint]

/-- The total magnetic operator is self-adjoint. -/
theorem pairJz_adjoint (n m : ℕ) : (pairJz n m).adjoint = pairJz n m := by
  simp [pairJz, spinPairLift, Jz_adjoint]

/-- Product-rule differentiation of the physical tensor representation. -/
theorem hasDerivAt_spinPairRep (n m : ℕ) {g : ℝ → SU2}
    {h : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (hg : ∀ i j, HasDerivAt (fun s => (g s).val i j) (h i j) t) (hgt : g t = 1)
    (v : SpinPair n m) :
    HasDerivAt (fun s => spinPairRep n m (g s) v)
      (spinPairLift n m (physicalOperator n (polyMatrixDifferential n h))
        (physicalOperator m (polyMatrixDifferential m h)) v) t := by
  induction v using TensorProduct.induction_on with
  | zero => simpa using hasDerivAt_const t (0 : SpinPair n m)
  | tmul v w =>
    have hh := ((spinPairTmul n m).bilinearRestrictScalars ℝ).hasDerivAt_of_bilinear
      (fun _ => hasDerivAt_spinRep n hg hgt v) (fun _ => hasDerivAt_spinRep m hg hgt w)
    simpa [spinPairRep, Representation.tprod_apply, spinPairLift_tmul, hgt, spinPairTmul,
      add_comm] using hh
  | add v w hv hw =>
    simpa only [map_add, Pi.add_def] using hv.add hw

/-- The total quadratic Casimir operator. -/
def pairJsq (n m : ℕ) : SpinPair n m →L[ℂ] SpinPair n m :=
  (pairJz n m).comp (pairJz n m) + (1 / 2 : ℂ) •
    ((pairJplus n m).comp (pairJminus n m) + (pairJminus n m).comp (pairJplus n m))

end Foundations.Spin
