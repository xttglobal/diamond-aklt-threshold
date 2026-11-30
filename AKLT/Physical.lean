/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.TensorLocalOperators
import Foundations.Spin.ClebschGordan.HighestSpinSpectral
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.InnerProductSpace.Positive

/-! Physical coefficient-one, pure highest-spin Hamiltonians.
`d` is twice the physical spin. No lower-spin projection is included. -/
noncomputable section
set_option maxRecDepth 4000
open Foundations.Spin
open scoped ComplexOrder
namespace AKLT

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Spectator coordinates for an ordered pair of distinct sites. -/
abbrev Spectators (d : ℕ) (i j : V) := {k : V // k ≠ i ∧ k ≠ j} → Fin (d + 1)

/-- Separate the interacting sites from every spectator coordinate. -/
def splitConfiguration (d : ℕ) (i j : V) (hij : i ≠ j) :
    (V → Fin (d + 1)) ≃ ((Fin (d + 1) × Fin (d + 1)) × Spectators d i j) where
  toFun s := ((s i, s j), fun k => s k.val)
  invFun a := fun k => if hi : k = i then a.1.1 else
    if hj : k = j then a.1.2 else a.2 ⟨k, hi, hj⟩
  left_inv s := by
    funext k
    dsimp only
    split_ifs <;> simp_all
  right_inv a := by
    rcases a with ⟨⟨a,b⟩, r⟩
    apply Prod.ext
    · simp [hij.symm]
    · funext k
      simp [k.property.1, k.property.2]

/-- The physical pair projection embedded with identity on all spectators. -/
def edgeMatrix (d : ℕ) (i j : V) : Matrix (V → Fin (d + 1)) (V → Fin (d + 1)) ℂ :=
  spinPairLocalMatrix (fun _ : V => d) i j (highestSpinProjectionMatrix d d)

/-- Exact identification of the local embedding with pair tensor identity. -/
theorem edgeMatrix_eq_kronecker (d : ℕ) (i j : V) (hij : i ≠ j) :
    edgeMatrix d i j =
      (Matrix.kronecker (highestSpinProjectionMatrix d d)
        (1 : Matrix (Spectators d i j) (Spectators d i j) ℂ)).submatrix
        (splitConfiguration d i j hij) (splitConfiguration d i j hij) := by
  ext s t
  have he : (fun k : {k : V // k ≠ i ∧ k ≠ j} => s k.val) =
      (fun k : {k : V // k ≠ i ∧ k ≠ j} => t k.val) ↔
        ∀ k, k ≠ i → k ≠ j → s k = t k := by
    constructor
    · intro h k hi hj
      exact congrFun h ⟨k, hi, hj⟩
    · intro h
      funext k
      exact h k.val k.property.1 k.property.2
  change (if ∀ k, k ≠ i → k ≠ j → s k = t k then
      highestSpinProjectionMatrix d d (s i, s j) (t i, t j) else 0) =
    highestSpinProjectionMatrix d d (s i, s j) (t i, t j) *
      (if (fun k : {k : V // k ≠ i ∧ k ≠ j} => s k.val) =
        (fun k : {k : V // k ≠ i ∧ k ≠ j} => t k.val) then 1 else 0)
  by_cases h : ∀ k, k ≠ i → k ≠ j → s k = t k
  · simp only [if_pos h, if_pos (he.mpr h), mul_one]
  · simp only [if_neg h, if_neg (mt he.mp h), mul_zero]

/-- Pair matrix idempotence comes from the physical spectral projection. -/
theorem pairMatrix_idempotent (d : ℕ) :
    highestSpinProjectionMatrix d d * highestSpinProjectionMatrix d d =
      highestSpinProjectionMatrix d d := by
  have h := (highestSpinProjection_isStarProjection d d).isIdempotentElem.eq
  have hl : (highestSpinProjection d d).toLinearMap.comp
      (highestSpinProjection d d).toLinearMap = (highestSpinProjection d d).toLinearMap := by
    apply LinearMap.ext
    intro v
    exact congrArg (fun f : SpinPair d d →L[ℂ] SpinPair d d => f v) h
  have hm := congrArg (LinearMap.toMatrix (spinPairBasis d d).toBasis
    (spinPairBasis d d).toBasis) hl
  rw [LinearMap.toMatrix_comp (spinPairBasis d d).toBasis
    (spinPairBasis d d).toBasis (spinPairBasis d d).toBasis] at hm
  exact hm

/-- The pair matrix is Hermitian in the physical orthonormal basis. -/
theorem pairMatrix_hermitian (d : ℕ) : (highestSpinProjectionMatrix d d).IsHermitian := by
  exact ((LinearMap.posSemidef_toMatrix_iff (spinPairBasis d d)).mpr
    ((ContinuousLinearMap.IsPositive.of_isStarProjection (highestSpinProjection_isStarProjection d d)).toLinearMap)).isHermitian

/-- Every embedded interaction is an idempotent on the full physical space. -/
theorem edgeMatrix_idempotent (d : ℕ) (i j : V) (hij : i ≠ j) :
    edgeMatrix d i j * edgeMatrix d i j = edgeMatrix d i j := by
  rw [edgeMatrix_eq_kronecker d i j hij]
  unfold Matrix.kronecker
  rw [Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, pairMatrix_idempotent, Matrix.one_mul]

/-- Spectator extension preserves physical self-adjointness. -/
theorem edgeMatrix_hermitian (d : ℕ) (i j : V) (hij : i ≠ j) :
    (edgeMatrix d i j).IsHermitian := by
  rw [edgeMatrix_eq_kronecker d i j hij]
  apply Matrix.IsHermitian.submatrix
  change (Matrix.kronecker (highestSpinProjectionMatrix d d) 1).conjTranspose = _
  unfold Matrix.kronecker
  rw [Matrix.conjTranspose_kronecker, (pairMatrix_hermitian d).eq,
    Matrix.conjTranspose_one]

/-- Each edge matrix is positive semidefinite, as the matrix of a physical projection. -/
theorem edgeMatrix_psd (d : ℕ) (i j : V) (hij : i ≠ j) :
    (edgeMatrix d i j).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (edgeMatrix d i j)
  rwa [(edgeMatrix_hermitian d i j hij).eq, edgeMatrix_idempotent d i j hij] at h

/-- Coefficient-one Hamiltonian on an explicitly enumerated finite edge set. -/
def hamiltonian (d : ℕ) (edges : Finset (V × V)) : SpinMany (fun _ : V => d) →ₗ[ℂ]
    SpinMany (fun _ : V => d) :=
  ∑ e ∈ edges, spinManyLocalOperator (fun _ : V => d) e.1 e.2
    (highestSpinProjection d d).toLinearMap

/-- Its full physical matrix, before any symmetry-sector compression. -/
def hamiltonianMatrix (d : ℕ) (edges : Finset (V × V)) :=
  ∑ e ∈ edges, edgeMatrix d e.1 e.2

/-- The declared matrix is the matrix of the physical tensor Hamiltonian. -/
theorem hamiltonian_toMatrix (d : ℕ) (edges : Finset (V × V)) :
    LinearMap.toMatrix (spinManyBasis (fun _ : V => d)) (spinManyBasis (fun _ : V => d))
      (hamiltonian d edges) = hamiltonianMatrix d edges := by
  unfold hamiltonian hamiltonianMatrix
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e he
  exact spinManyMatrixOperator_toMatrix _ _

/-- Positivity of the full coefficient-one physical Hamiltonian. -/
theorem hamiltonianMatrix_psd (d : ℕ) (edges : Finset (V × V))
    (simple : ∀ e ∈ edges, e.1 ≠ e.2) : (hamiltonianMatrix d edges).PosSemidef := by
  exact Matrix.posSemidef_sum edges fun e he => edgeMatrix_psd d e.1 e.2 (simple e he)

/-- Polynomial-coordinate matrix; its binomial metric is essential. -/
def checkerHamiltonian (d : ℕ) (edges : Finset (V × V)) :=
  ∑ e ∈ edges, spinPairLocalMatrix (fun _ : V => d) e.1 e.2
    (highestSpinRationalCoordinates d d)

/-- Exact full-space similarity. -/
theorem hamiltonian_diagonalSimilarity (d : ℕ) (edges : Finset (V × V))
    (simple : ∀ e ∈ edges, e.1 ≠ e.2) :
    hamiltonianMatrix d edges = spinManyDiagonal (fun _ : V => d) *
      checkerHamiltonian d edges * spinManyDiagonalInverse (fun _ : V => d) := by
  unfold hamiltonianMatrix checkerHamiltonian
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  exact highestSpinProjection_tensorLocal_diagonalSimilarity _ _ _ (simple e he)

end AKLT
