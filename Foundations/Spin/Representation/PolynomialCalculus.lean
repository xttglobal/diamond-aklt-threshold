/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.SubgroupCurves
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Calculus in homogeneous polynomial Hilbert spaces

Polynomial multiplication is a continuous
bilinear map between the finite-dimensional homogeneous Hilbert spaces.
This permits differentiation of the constructed polynomial action.
-/

noncomputable section
namespace Foundations.Spin

/-- Multiplication of homogeneous polynomials as a bilinear map. -/
def polySpinMul (n m : ℕ) : PolySpin n →ₗ[ℂ] PolySpin m →ₗ[ℂ] PolySpin (n + m) where
  toFun p :=
    { toFun := fun q => ⟨p.val * q.val, p.property.mul q.property⟩
      map_add' := by intros; apply Subtype.ext; simp [mul_add]
      map_smul' := by intros; apply Subtype.ext; simp }
  map_add' := by intros; apply LinearMap.ext; intro q; apply Subtype.ext; simp [add_mul]
  map_smul' := by intros; apply LinearMap.ext; intro q; apply Subtype.ext; simp

/-- Multiplication with the finite-dimensional Hilbert topologies. -/
def polySpinMulContinuous (n m : ℕ) :
    PolySpin n →L[ℂ] PolySpin m →L[ℂ] PolySpin (n + m) :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (polySpinMul n m)).toContinuousLinearMap

@[simp] theorem polySpinMulContinuous_coe (n m : ℕ) (p : PolySpin n) (q : PolySpin m) :
    (polySpinMulContinuous n m p q : MvPolynomial (Fin 2) ℂ) = p.val * q.val := rfl

/-- The product rule for real curves of homogeneous polynomials. -/
theorem hasDerivAt_polySpinMul {n m : ℕ} {p : ℝ → PolySpin n} {q : ℝ → PolySpin m}
    {p' : PolySpin n} {q' : PolySpin m} {t : ℝ}
    (hp : HasDerivAt p p' t) (hq : HasDerivAt q q' t) :
    HasDerivAt (fun s => polySpinMulContinuous n m (p s) (q s))
      (polySpinMulContinuous n m (p t) q' + polySpinMulContinuous n m p' (q t)) t := by
  exact ((polySpinMulContinuous n m).bilinearRestrictScalars ℝ).hasDerivAt_of_bilinear
    (fun _ => hp) (fun _ => hq)

/-- Substitution respects the homogeneous product. -/
theorem polySpinAction_mul_polynomial (n m : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ)
    (p : PolySpin n) (q : PolySpin m) :
    polySpinAction (n + m) g (polySpinMulContinuous n m p q) =
      polySpinMulContinuous n m (polySpinAction n g p) (polySpinAction m g q) := by
  apply Subtype.ext
  exact (spinPolynomialAction g).map_mul p.val q.val

/-- The polynomial differential associated to a complex matrix. -/
def polyMatrixDifferential (n : ℕ) (h : Matrix (Fin 2) (Fin 2) ℂ) :
    PolySpin n →ₗ[ℂ] PolySpin n :=
  ∑ i : Fin 2, ∑ j : Fin 2, h i j • polySpinDifferential n i j

/-- Leibniz rule for the homogeneous differential operators. -/
theorem polySpinDifferential_mul (n m : ℕ) (i j : Fin 2)
    (p : PolySpin n) (q : PolySpin m) :
    polySpinDifferential (n + m) i j (polySpinMulContinuous n m p q) =
      polySpinMulContinuous n m (polySpinDifferential n i j p) q +
        polySpinMulContinuous n m p (polySpinDifferential m i j q) := by
  apply Subtype.ext
  change MvPolynomial.X i * MvPolynomial.pderiv j (p.val * q.val) =
    (MvPolynomial.X i * MvPolynomial.pderiv j p.val) * q.val +
      p.val * (MvPolynomial.X i * MvPolynomial.pderiv j q.val)
  rw [MvPolynomial.pderiv_mul]
  ring

/-- Matrix differentials obey the product rule on all homogeneous degrees. -/
theorem polyMatrixDifferential_mul (n m : ℕ) (h : Matrix (Fin 2) (Fin 2) ℂ)
    (p : PolySpin n) (q : PolySpin m) :
    polyMatrixDifferential (n + m) h (polySpinMulContinuous n m p q) =
      polySpinMulContinuous n m (polyMatrixDifferential n h p) q +
        polySpinMulContinuous n m p (polyMatrixDifferential m h q) := by
  simp only [polyMatrixDifferential, LinearMap.sum_apply, LinearMap.smul_apply,
    polySpinDifferential_mul, smul_add, Finset.sum_add_distrib,
    map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]

end Foundations.Spin
