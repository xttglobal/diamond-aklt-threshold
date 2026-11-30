/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.Equivariance
import Foundations.Spin.ClebschGordan.TensorIntertwinerGenerators

/-! # Physical generators on every constructed CG summand

The normalized polynomial summands define
isometries into the Hilbert tensor product. Differentiation of
their group intertwining identifies each physical ladder and
its total-Casimir eigenvalue.
-/

noncomputable section
namespace Foundations.Spin

/-- Every normalized CG summand in the physical tensor product. -/
def cgPhysicalSummand (n m : ℕ) (r : CGIndex n m) :
    SpinSpace (cgDegree n m r) →ₗᵢ[ℂ] SpinPair n m :=
  (biPolyTensorModel n m).symm.toLinearIsometry.comp (cgSummand n m r)

/-- Group equivariance of each physical tensor summand. -/
theorem cgPhysicalSummand_intertwines (n m : ℕ) (r : CGIndex n m) (g : SU2)
    (v : SpinSpace (cgDegree n m r)) :
    cgPhysicalSummand n m r (spinRep (cgDegree n m r) g v) =
      spinPairRep n m g (cgPhysicalSummand n m r v) := by
  apply (biPolyTensorModel n m).injective
  change (biPolyTensorModel n m) ((biPolyTensorModel n m).symm
    (cgSummand n m r (spinRep (cgDegree n m r) g v))) =
      (biPolyTensorModel n m) (spinPairRep n m g ((biPolyTensorModel n m).symm (cgSummand n m r v)))
  rw [LinearIsometryEquiv.apply_symm_apply, biPolyTensorModel_intertwines,
    LinearIsometryEquiv.apply_symm_apply, cgSummand_intertwines]

/-- The constructed summand as a tensor representation intertwiner. -/
def cgPhysicalIntertwiner (n m : ℕ) (r : CGIndex n m) :
    Representation.IntertwiningMap (spinRep (cgDegree n m r)) (spinPairRep n m) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap (spinRep (cgDegree n m r)) (spinPairRep n m)
    (cgPhysicalSummand n m r).toLinearMap (cgPhysicalSummand_intertwines n m r)

/-- The inverse unitary CG map realizes the entire physical summand. -/
theorem clebschGordan_symm_single (n m : ℕ) (r : CGIndex n m)
    (v : SpinSpace (cgDegree n m r)) :
    (clebschGordan n m).symm (PiLp.single 2 r v) = cgPhysicalSummand n m r v := by
  change (biPolyTensorModel n m).symm
    ((cgPolynomialDecomposition n m).symm (PiLp.single 2 r v)) = _
  rw [cgPolynomialDecomposition_symm_single]
  rfl

/-- Magnetic weight operator on each physical CG summand. -/
theorem cgPhysicalSummand_Jz (n m : ℕ) (r : CGIndex n m)
    (v : SpinSpace (cgDegree n m r)) :
    cgPhysicalSummand n m r (Jz (cgDegree n m r) v) = pairJz n m (cgPhysicalSummand n m r v) :=
  spinPairIntertwiner_Jz (cgPhysicalIntertwiner n m r) v

/-- Raising operator on each physical CG summand. -/
theorem cgPhysicalSummand_Jplus (n m : ℕ) (r : CGIndex n m)
    (v : SpinSpace (cgDegree n m r)) :
    cgPhysicalSummand n m r (Jplus (cgDegree n m r) v) = pairJplus n m (cgPhysicalSummand n m r v) :=
  spinPairIntertwiner_Jplus (cgPhysicalIntertwiner n m r) v

/-- Lowering operator on each physical CG summand. -/
theorem cgPhysicalSummand_Jminus (n m : ℕ) (r : CGIndex n m)
    (v : SpinSpace (cgDegree n m r)) :
    cgPhysicalSummand n m r (Jminus (cgDegree n m r) v) = pairJminus n m (cgPhysicalSummand n m r v) :=
  spinPairIntertwiner_Jminus (cgPhysicalIntertwiner n m r) v

/-- Total-Casimir eigenvalue on every constructed CG summand. -/
theorem cgPhysicalSummand_casimir (n m : ℕ) (r : CGIndex n m)
    (v : SpinSpace (cgDegree n m r)) :
    pairJsq n m (cgPhysicalSummand n m r v) =
      ((cgDegree n m r : ℂ) / 2 * ((cgDegree n m r : ℂ) / 2 + 1)) • cgPhysicalSummand n m r v :=
  spinPairIntertwiner_casimir_eigenvalue (cgPhysicalIntertwiner n m r) v

end Foundations.Spin
