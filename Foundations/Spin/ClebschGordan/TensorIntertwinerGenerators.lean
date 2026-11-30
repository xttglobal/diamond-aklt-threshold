/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.TensorDifferentiation

/-! # Ladder and Casimir identities for tensor intertwiners

Differentiating SU(2) intertwining gives
intertwining of total physical generators. Each embedded spin therefore
has its total-Casimir eigenvalue.
-/

noncomputable section
namespace Foundations.Spin

/-- Differentiation of a physical-to-tensor group intertwiner. -/
theorem spinPairIntertwiner_derivative {n m p : ℕ}
    (f : Representation.IntertwiningMap (spinRep p) (spinPairRep n m))
    {g : ℝ → SU2} {v v' : SpinSpace p} {w' : SpinPair n m} {t : ℝ}
    (hs : HasDerivAt (fun s => spinRep p (g s) v) v' t)
    (ht : HasDerivAt (fun s => spinPairRep n m (g s) (f v)) w' t) : f v' = w' := by
  let F : SpinSpace p →L[ℝ] SpinPair n m := f.toLinearMap.toContinuousLinearMap.restrictScalars ℝ
  have hh := F.hasFDerivAt.comp_hasDerivAt t hs
  have he : (fun s => F (spinRep p (g s) v)) = fun s => spinPairRep n m (g s) (f v) := by
    funext s
    exact Representation.IntertwiningMap.isIntertwining (spinRep p) (spinPairRep n m) f (g s) v
  change HasDerivAt (fun s => F (spinRep p (g s) v)) (F v') t at hh
  rw [he] at hh
  exact hh.unique ht

/-- A tensor intertwiner preserves the magnetic operator. -/
theorem spinPairIntertwiner_Jz {n m p : ℕ}
    (f : Representation.IntertwiningMap (spinRep p) (spinPairRep n m)) (v : SpinSpace p) :
    f (Jz p v) = pairJz n m (f v) := by
  have hh := spinPairIntertwiner_derivative f (spinRep_su2Z_hasDerivAt p v)
    (spinPairRep_su2Z_hasDerivAt n m (f v))
  have hc := congrArg (fun w : SpinPair n m => (2 * Complex.I)⁻¹ • w) hh
  simpa [map_smul, smul_smul] using hc

/-- A tensor intertwiner preserves the sum of the ladders. -/
theorem spinPairIntertwiner_Jsum {n m p : ℕ}
    (f : Representation.IntertwiningMap (spinRep p) (spinPairRep n m)) (v : SpinSpace p) :
    f (Jplus p v + Jminus p v) = pairJplus n m (f v) + pairJminus n m (f v) := by
  have hh := spinPairIntertwiner_derivative f (spinRep_su2X_hasDerivAt p v)
    (spinPairRep_su2X_hasDerivAt n m (f v))
  have hc := congrArg (fun w : SpinPair n m => Complex.I⁻¹ • w) hh
  simpa only [map_smul, smul_smul, inv_mul_cancel₀ Complex.I_ne_zero, one_smul] using hc

/-- A tensor intertwiner preserves the difference of the ladders. -/
theorem spinPairIntertwiner_Jdifference {n m p : ℕ}
    (f : Representation.IntertwiningMap (spinRep p) (spinPairRep n m)) (v : SpinSpace p) :
    f (Jplus p v - Jminus p v) = pairJplus n m (f v) - pairJminus n m (f v) :=
  spinPairIntertwiner_derivative f (spinRep_su2Y_hasDerivAt p v)
    (spinPairRep_su2Y_hasDerivAt n m (f v))

/-- A tensor intertwiner preserves the raising ladder. -/
theorem spinPairIntertwiner_Jplus {n m p : ℕ}
    (f : Representation.IntertwiningMap (spinRep p) (spinPairRep n m)) (v : SpinSpace p) :
    f (Jplus p v) = pairJplus n m (f v) := by
  calc
    _ = (1 / 2 : ℂ) • (f (Jplus p v + Jminus p v) + f (Jplus p v - Jminus p v)) := by
      simp only [map_add, map_sub]
      module
    _ = (1 / 2 : ℂ) • ((pairJplus n m (f v) + pairJminus n m (f v)) +
        (pairJplus n m (f v) - pairJminus n m (f v))) := by
      rw [spinPairIntertwiner_Jsum, spinPairIntertwiner_Jdifference]
    _ = _ := by module

/-- A tensor intertwiner preserves the lowering ladder. -/
theorem spinPairIntertwiner_Jminus {n m p : ℕ}
    (f : Representation.IntertwiningMap (spinRep p) (spinPairRep n m)) (v : SpinSpace p) :
    f (Jminus p v) = pairJminus n m (f v) := by
  calc
    _ = f (Jplus p v + Jminus p v) - f (Jplus p v) := by rw [map_add]; abel
    _ = _ := by rw [spinPairIntertwiner_Jsum, spinPairIntertwiner_Jplus]; abel

/-- A tensor intertwiner preserves the quadratic Casimir. -/
theorem spinPairIntertwiner_Jsq {n m p : ℕ}
    (f : Representation.IntertwiningMap (spinRep p) (spinPairRep n m)) (v : SpinSpace p) :
    f (Jsq p v) = pairJsq n m (f v) := by
  simp only [Jsq, pairJsq, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    map_add, map_smul, spinPairIntertwiner_Jz, spinPairIntertwiner_Jplus,
    spinPairIntertwiner_Jminus]

/-- Every embedded spin has its required total-Casimir eigenvalue. -/
theorem spinPairIntertwiner_casimir_eigenvalue {n m p : ℕ}
    (f : Representation.IntertwiningMap (spinRep p) (spinPairRep n m)) (v : SpinSpace p) :
    pairJsq n m (f v) = ((p : ℂ) / 2 * ((p : ℂ) / 2 + 1)) • f v := by
  rw [← spinPairIntertwiner_Jsq, Jsq_eq]
  simp only [smul_apply, ContinuousLinearMap.id_apply, map_smul]

end Foundations.Spin
