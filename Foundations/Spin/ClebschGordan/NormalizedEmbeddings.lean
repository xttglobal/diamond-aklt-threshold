/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.TensorIntertwining
import Foundations.Spin.Representation.UnitaryIntertwiners

/-! # Constructed isometric Clebsch–Gordan summand embeddings

The invariant Gram operator is scalar by Schur's
lemma. Its scalar is the squared norm of the nonzero highest vector.
Positive division by that norm constructs the isometric embedding and
preserves the specified highest-weight phase.
-/

noncomputable section
namespace Foundations.Spin

/-- Inner-product invariance of the constructed bidegree action. -/
theorem biPolySpinRep_inner (n m : ℕ) (g : SU2) (v w : BiPolySpin n m) :
    inner ℂ (biPolySpinRep n m g v) (biPolySpinRep n m g w) = inner ℂ v w := by
  let f : BiPolySpin n m →ₗᵢ[ℂ] BiPolySpin n m :=
    { toLinearMap := biPolySpinRep n m g,
      norm_map' := (biPolySpinRep_unitary n m g).norm_map_of_map_zero (map_zero _) }
  exact f.inner_map_map v w

/-- Positive norm of the prescribed bracket highest vector. -/
def cgHighestNorm (a b r : ℕ) : ℝ :=
  ‖cgPolynomialEmbedding a b r (EuclideanSpace.single (0 : Fin (a + b + 1)) 1)‖

theorem cgHighestNorm_pos (a b r : ℕ) : 0 < cgHighestNorm a b r :=
  norm_pos_iff.mpr (cgPolynomialEmbedding_highest_ne_zero a b r)

/-- The Gram operator equals the squared highest-vector norm times the identity. -/
theorem cgPolynomialEmbedding_gram (a b r : ℕ) :
    (cgPolynomialEmbedding a b r).adjoint.comp (cgPolynomialEmbedding a b r) =
      ((cgHighestNorm a b r : ℂ) ^ 2) • LinearMap.id := by
  letI := spinRep_irreducible (a + b)
  obtain ⟨c, hc⟩ := unitaryIntertwiner_gram_scalar (spinRep (a + b))
    (biPolySpinRep (a + r) (b + r)) (spinRep_inner (a + b))
    (biPolySpinRep_inner (a + r) (b + r)) (cgPolynomialIntertwiner a b r)
  change (cgPolynomialEmbedding a b r).adjoint.comp (cgPolynomialEmbedding a b r) = c • LinearMap.id at hc
  have hv := congrArg (fun A : SpinSpace (a + b) →ₗ[ℂ] SpinSpace (a + b) =>
    inner ℂ (EuclideanSpace.single (0 : Fin (a + b + 1)) 1)
      (A (EuclideanSpace.single (0 : Fin (a + b + 1)) 1))) hc
  have he : (cgHighestNorm a b r : ℂ) ^ 2 = c := by
    simpa [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_smul_right,
      EuclideanSpace.inner_single_left, inner_self_eq_norm_sq_to_K, cgHighestNorm] using hv
  rw [hc, he]

/-- Exact inner-product scaling of the polynomial embedding. -/
theorem cgPolynomialEmbedding_inner (a b r : ℕ) (v w : SpinSpace (a + b)) :
    inner ℂ (cgPolynomialEmbedding a b r v) (cgPolynomialEmbedding a b r w) =
      ((cgHighestNorm a b r : ℂ) ^ 2) * inner ℂ v w := by
  rw [← LinearMap.adjoint_inner_right]
  change inner ℂ v (((cgPolynomialEmbedding a b r).adjoint.comp (cgPolynomialEmbedding a b r)) w) = _
  rw [cgPolynomialEmbedding_gram]
  simp [inner_smul_right]

/-- The normalized polynomial summand embedding is an isometry. -/
def cgPolynomialIsometry (a b r : ℕ) : SpinSpace (a + b) →ₗᵢ[ℂ] BiPolySpin (a + r) (b + r) :=
  ((((cgHighestNorm a b r : ℂ)⁻¹) • cgPolynomialEmbedding a b r)).isometryOfInner (by
    intro v w
    simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right,
      map_inv₀, Complex.conj_ofReal, cgPolynomialEmbedding_inner]
    have hc : (cgHighestNorm a b r : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (cgHighestNorm_pos a b r).ne'
    field_simp
    <;> ring)

/-- Normalized summands retain group equivariance. -/
theorem cgPolynomialIsometry_intertwines (a b r : ℕ) (g : SU2) (v : SpinSpace (a + b)) :
    cgPolynomialIsometry a b r (spinRep (a + b) g v) =
      biPolySpinRep (a + r) (b + r) g (cgPolynomialIsometry a b r v) := by
  change (cgHighestNorm a b r : ℂ)⁻¹ • cgPolynomialEmbedding a b r (spinRep (a + b) g v) = _
  rw [cgPolynomialEmbedding_intertwines]
  exact (map_smul (biPolySpinRep (a + r) (b + r) g) _ _).symm

/-- The normalized highest vector has exactly the prescribed positive phase. -/
theorem cgPolynomialIsometry_highest (a b r : ℕ) :
    (cgPolynomialIsometry a b r (EuclideanSpace.single (0 : Fin (a + b + 1)) 1) :
      MvPolynomial SpinBiVariable ℂ) =
        (cgHighestNorm a b r : ℂ)⁻¹ •
          (spinBracket ^ r * (MvPolynomial.X (0, 0) ^ a * MvPolynomial.X (1, 0) ^ b)) := by
  change (cgHighestNorm a b r : ℂ)⁻¹ •
    (cgPolynomialEmbedding a b r (EuclideanSpace.single 0 1) : MvPolynomial SpinBiVariable ℂ) = _
  rw [cgPolynomialEmbedding_highest]

/-- The physical tensor summand isometry. -/
def cgTensorIsometry (a b r : ℕ) : SpinSpace (a + b) →ₗᵢ[ℂ] SpinPair (a + r) (b + r) :=
  (biPolyTensorModel (a + r) (b + r)).symm.toLinearIsometry.comp (cgPolynomialIsometry a b r)

/-- Each normalized tensor summand is equivariant for the tensor-product action. -/
theorem cgTensorIsometry_intertwines (a b r : ℕ) (g : SU2) (v : SpinSpace (a + b)) :
    cgTensorIsometry a b r (spinRep (a + b) g v) =
      spinPairRep (a + r) (b + r) g (cgTensorIsometry a b r v) := by
  apply (biPolyTensorModel (a + r) (b + r)).injective
  change biPolyTensorModel (a + r) (b + r)
    ((biPolyTensorModel (a + r) (b + r)).symm (cgPolynomialIsometry a b r (spinRep (a + b) g v))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, biPolyTensorModel_intertwines]
  simpa [cgTensorIsometry] using cgPolynomialIsometry_intertwines a b r g v

end Foundations.Spin
