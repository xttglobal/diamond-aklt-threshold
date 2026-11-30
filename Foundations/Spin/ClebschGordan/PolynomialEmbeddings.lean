/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.HighestPolarization

/-! # Constructed equivariant embeddings for every Clebsch–Gordan index

For n=a+r,m=b+r the source has doubled spin a+b.
Normalized polarization followed by bracket multiplication sends
its highest vector to (x₁y₂−y₁x₂)^r x₁^a x₂^b. Equivariance is proved
from substitution and determinant one; irreducibility proves injectivity.
-/

noncomputable section
open Module
namespace Foundations.Spin

/-- The highest physical basis vector is exactly the ordinary highest monomial. -/
theorem polynomialModel_highest (n : ℕ) :
    polynomialModel n (EuclideanSpace.single (0 : Fin (n + 1)) 1) = polySpinMonomialBasis n 0 := by
  rw [polynomialModel_single]
  simp [polySpinNormalizedBasis, Basis.unitsSMul_apply, Units.smul_def, spinNormalization]

/-- The explicit polynomial embedding for an arbitrary bracket power. -/
def cgPolynomialEmbedding (a b r : ℕ) : SpinSpace (a + b) →ₗ[ℂ] BiPolySpin (a + r) (b + r) :=
  (spinBracketMultiply a b r).comp
    ((normalizedSpinPolarization a b).comp (polynomialModel (a + b)).toLinearMap)

/-- Exact highest-vector phase of the constructed embedding. -/
theorem cgPolynomialEmbedding_highest (a b r : ℕ) :
    (cgPolynomialEmbedding a b r (EuclideanSpace.single (0 : Fin (a + b + 1)) 1) :
      MvPolynomial SpinBiVariable ℂ) =
        spinBracket ^ r * (MvPolynomial.X (0, 0) ^ a * MvPolynomial.X (1, 0) ^ b) := by
  change spinBracket ^ r *
    (normalizedSpinPolarization a b (polynomialModel (a + b) (EuclideanSpace.single 0 1)) :
      MvPolynomial SpinBiVariable ℂ) = _
  rw [polynomialModel_highest, normalizedSpinPolarization_highest_coe]

/-- SU(2) equivariance of each constructed polynomial embedding. -/
theorem cgPolynomialEmbedding_intertwines (a b r : ℕ) (g : SU2) (v : SpinSpace (a + b)) :
    cgPolynomialEmbedding a b r (spinRep (a + b) g v) =
      biPolySpinRep (a + r) (b + r) g (cgPolynomialEmbedding a b r v) := by
  change spinBracketMultiply a b r
    (normalizedSpinPolarization a b (polynomialModel (a + b) (spinRep (a + b) g v))) = _
  rw [polynomialModel_intertwines, normalizedSpinPolarization_intertwines,
    spinBracketMultiply_intertwines]
  rfl


/-- The constructed highest vector is nonzero, including all zero degrees. -/
theorem cgPolynomialEmbedding_highest_ne_zero (a b r : ℕ) :
    cgPolynomialEmbedding a b r (EuclideanSpace.single (0 : Fin (a + b + 1)) 1) ≠ 0 := by
  intro hh
  have hc := congrArg Subtype.val hh
  rw [cgPolynomialEmbedding_highest] at hc
  exact (mul_ne_zero (pow_ne_zero r spinBracket_ne_zero)
    (mul_ne_zero (pow_ne_zero a (MvPolynomial.X_ne_zero (0, 0)))
      (pow_ne_zero b (MvPolynomial.X_ne_zero (1, 0))))) hc

/-- Each bracket-power embedding is an intertwiner of the constructed representations. -/
def cgPolynomialIntertwiner (a b r : ℕ) :
    Representation.IntertwiningMap (spinRep (a + b)) (biPolySpinRep (a + r) (b + r)) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap
    (spinRep (a + b)) (biPolySpinRep (a + r) (b + r)) (cgPolynomialEmbedding a b r)
    (cgPolynomialEmbedding_intertwines a b r)

/-- Every constructed CG summand embedding is injective. -/
theorem cgPolynomialEmbedding_injective (a b r : ℕ) : Function.Injective (cgPolynomialEmbedding a b r) := by
  letI := spinRep_irreducible (a + b)
  rcases Representation.IsIrreducible.injective_or_eq_zero (cgPolynomialIntertwiner a b r) with hi | hz
  · exact hi
  · have hh := congrArg (fun f : Representation.IntertwiningMap (spinRep (a + b))
      (biPolySpinRep (a + r) (b + r)) => f (EuclideanSpace.single (0 : Fin (a + b + 1)) 1)) hz
    exact (cgPolynomialEmbedding_highest_ne_zero a b r hh).elim

/-- Exact dimension of every invariant summand image. -/
theorem cgPolynomialEmbedding_finrank_range (a b r : ℕ) :
    Module.finrank ℂ (cgPolynomialEmbedding a b r).range = a + b + 1 := by
  rw [LinearMap.finrank_range_of_inj (cgPolynomialEmbedding_injective a b r), spinSpace_finrank]

end Foundations.Spin
