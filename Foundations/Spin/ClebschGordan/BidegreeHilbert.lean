/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.PolynomialEmbeddings
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! # Bidegree Hilbert coordinates and the two-factor tensor product

Product normalized monomials identify the
bidegree polynomial space isometrically with the Hilbert tensor product
of the two physical spin spaces, including all zero-degree factors.
-/

noncomputable section
open Module WithLp
open scoped TensorProduct
namespace Foundations.Spin

/-- The Hilbert tensor product of two physical spin spaces. -/
abbrev SpinPair (n m : ℕ) := SpinSpace n ⊗[ℂ] SpinSpace m

/-- The physical tensor-product orthonormal basis. -/
def spinPairBasis (n m : ℕ) : OrthonormalBasis (Fin (n + 1) × Fin (m + 1)) ℂ (SpinPair n m) :=
  (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).tensorProduct (EuclideanSpace.basisFun (Fin (m + 1)) ℂ)

@[simp] theorem spinPairBasis_apply (n m : ℕ) (k : Fin (n + 1) × Fin (m + 1)) :
    spinPairBasis n m k = EuclideanSpace.single k.1 1 ⊗ₜ[ℂ] EuclideanSpace.single k.2 1 := by
  simp [spinPairBasis, OrthonormalBasis.tensorProduct_apply', EuclideanSpace.basisFun_apply]

/-- Positive product binomial normalization. -/
def spinBiNormalization (n m : ℕ) (k : Fin (n + 1) × Fin (m + 1)) : ℝ :=
  spinNormalization n k.1 * spinNormalization m k.2

theorem spinBiNormalization_pos (n m : ℕ) (k : Fin (n + 1) × Fin (m + 1)) :
    0 < spinBiNormalization n m k := mul_pos (spinNormalization_pos n k.1) (spinNormalization_pos m k.2)

/-- Product normalized monomial basis in the bidegree submodule. -/
def biPolySpinNormalizedBasis (n m : ℕ) :
    Basis (Fin (n + 1) × Fin (m + 1)) ℂ (BiPolySpin n m) :=
  (biPolySpinMonomialBasis n m).unitsSMul fun k =>
    Units.mk0 (spinBiNormalization n m k : ℂ)
      (Complex.ofReal_ne_zero.mpr (spinBiNormalization_pos n m k).ne')

/-- Normalized Hilbert coordinates on the bidegree submodule. -/
def biPolySpinCoordinates (n m : ℕ) :
    BiPolySpin n m ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (n + 1) × Fin (m + 1)) :=
  (biPolySpinNormalizedBasis n m).equivFun.trans
    (WithLp.linearEquiv 2 ℂ ((Fin (n + 1) × Fin (m + 1)) → ℂ)).symm

instance biPolySpinNormed (n m : ℕ) : NormedAddCommGroup (BiPolySpin n m) :=
  NormedAddCommGroup.induced _ _ (biPolySpinCoordinates n m) (biPolySpinCoordinates n m).injective

instance biPolySpinInner (n m : ℕ) : InnerProductSpace ℂ (BiPolySpin n m) :=
  InnerProductSpace.induced (biPolySpinCoordinates n m)

instance biPolySpinComplete (n m : ℕ) : CompleteSpace (BiPolySpin n m) :=
  FiniteDimensional.complete ℂ _

/-- Hilbert tensor product identified isometrically with bidegree polynomials. -/
def biPolyTensorModel (n m : ℕ) : SpinPair n m ≃ₗᵢ[ℂ] BiPolySpin n m :=
  (spinPairBasis n m).repr.trans
    ({ toLinearEquiv := biPolySpinCoordinates n m, norm_map' := fun _ => rfl } :
      BiPolySpin n m ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1) × Fin (m + 1))).symm

/-- Physical tensor basis vectors are the product normalized monomials. -/
theorem biPolyTensorModel_basis (n m : ℕ) (k : Fin (n + 1) × Fin (m + 1)) :
    biPolyTensorModel n m (spinPairBasis n m k) = biPolySpinNormalizedBasis n m k := by
  apply (biPolySpinCoordinates n m).injective
  change biPolySpinCoordinates n m ((biPolySpinCoordinates n m).symm
    ((spinPairBasis n m).repr (spinPairBasis n m k))) = _
  rw [LinearEquiv.apply_symm_apply, OrthonormalBasis.repr_self]
  ext i
  simp [biPolySpinCoordinates, Finsupp.single_apply, eq_comm]

/-- Each variable-pair inclusion is a polynomial algebra map. -/
def spinBiFactor (s : Fin 2) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial SpinBiVariable ℂ :=
  MvPolynomial.rename fun i => (s, i)

@[simp] theorem spinBiFactor_X (s i : Fin 2) :
    spinBiFactor s (MvPolynomial.X i) = MvPolynomial.X (s, i) := MvPolynomial.rename_X _ _

/-- Ordinary product monomials factor into the two independent polynomial pairs. -/
theorem biPolySpinMonomialBasis_factor (n m : ℕ) (k : Fin (n + 1) × Fin (m + 1)) :
    (biPolySpinMonomialBasis n m k : MvPolynomial SpinBiVariable ℂ) =
      spinBiFactor 0 (polySpinMonomialBasis n k.1) * spinBiFactor 1 (polySpinMonomialBasis m k.2) := by
  rw [biPolySpinMonomialBasis_coe, polySpinMonomialBasis_coe, polySpinMonomialBasis_coe]
  simp [-Finsupp.single_tsub, spinBiFactor, spinBiExponent, spinExponent, MvPolynomial.rename_monomial,
    MvPolynomial.monomial_mul, Finsupp.mapDomain_add, Finsupp.mapDomain_single, add_assoc]

/-- Normalized product monomials factor with exactly the physical binomial weights. -/
theorem biPolySpinNormalizedBasis_factor (n m : ℕ) (k : Fin (n + 1) × Fin (m + 1)) :
    (biPolySpinNormalizedBasis n m k : MvPolynomial SpinBiVariable ℂ) =
      spinBiFactor 0 (polySpinNormalizedBasis n k.1) * spinBiFactor 1 (polySpinNormalizedBasis m k.2) := by
  simp only [biPolySpinNormalizedBasis, polySpinNormalizedBasis, Basis.unitsSMul_apply,
    Units.smul_def, Units.val_mk0, Submodule.coe_smul, map_smul,
    biPolySpinMonomialBasis_factor, spinBiNormalization, Complex.ofReal_mul]
  simp [← Complex.ofReal_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

end Foundations.Spin
