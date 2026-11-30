/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.Summands

/-! # Constructed unitary Clebsch–Gordan decomposition

The normalized bracket-power summands form
an orthonormal basis, by their orthogonality and the exact dimension
identity. This shows that they span the bidegree space and constructs the
unitary equivalence.
-/

noncomputable section
open Module
namespace Foundations.Spin

/-- The finite family of summand weights. -/
abbrev CGWeightIndex (n m : ℕ) := (r : CGIndex n m) × Fin (cgDegree n m r + 1)

/-- Normalized physical weight vector in a constructed summand. -/
def cgWeightVector (n m : ℕ) (i : CGWeightIndex n m) : BiPolySpin n m :=
  cgSummand n m i.1 (EuclideanSpace.single i.2 1)

/-- All constructed summand weights are orthonormal in the Hilbert metric. -/
theorem cgWeightVector_orthonormal (n m : ℕ) : Orthonormal ℂ (cgWeightVector n m) := by
  rw [orthonormal_iff_ite]
  intro ⟨r, k⟩ ⟨s, l⟩
  by_cases h : r = s
  · subst s
    change inner ℂ (cgSummand n m r (EuclideanSpace.single k 1))
      (cgSummand n m r (EuclideanSpace.single l 1)) = _
    rw [(cgSummand n m r).inner_map_map]
    simp [EuclideanSpace.inner_single_left, PiLp.single_apply, eq_comm]
  · rw [cgWeightVector, cgWeightVector, cgSummand_orthogonal n m r s h]
    rw [if_neg (by intro hh; exact h (congrArg Sigma.fst hh))]

/-- The constructed weight vectors have exactly the dimension of the bidegree space. -/
theorem cgWeightIndex_card (n m : ℕ) : Fintype.card (CGWeightIndex n m) = Module.finrank ℂ (BiPolySpin n m) := by
  rw [Fintype.card_sigma, biPolySpin_finrank]
  simpa only [Fintype.card_fin] using cgDimension_sum n m

/-- The summand weight vectors span the physical bidegree space. -/
theorem cgWeightVector_span (n m : ℕ) :
    Submodule.span ℂ (Set.range (cgWeightVector n m)) = ⊤ :=
  (cgWeightVector_orthonormal n m).linearIndependent.span_eq_top_of_card_eq_finrank'
    (cgWeightIndex_card n m)

/-- The Clebsch–Gordan orthonormal basis. -/
def cgWeightBasis (n m : ℕ) : OrthonormalBasis (CGWeightIndex n m) ℂ (BiPolySpin n m) :=
  OrthonormalBasis.mk (cgWeightVector_orthonormal n m) (cgWeightVector_span n m).ge

@[simp] theorem cgWeightBasis_apply (n m : ℕ) (i : CGWeightIndex n m) :
    cgWeightBasis n m i = cgWeightVector n m i := by
  exact congrFun (OrthonormalBasis.coe_mk (cgWeightVector_orthonormal n m) (cgWeightVector_span n m).ge) i

/-- The finite Hilbert direct sum of all admissible physical spins. -/
abbrev CGSpace (n m : ℕ) := PiLp 2 (fun r : CGIndex n m => SpinSpace (cgDegree n m r))

/-- The coordinate orthonormal basis of the finite Hilbert direct sum. -/
def cgDirectSumBasis (n m : ℕ) : OrthonormalBasis (CGWeightIndex n m) ℂ (CGSpace n m) :=
  Pi.orthonormalBasis fun r => EuclideanSpace.basisFun (Fin (cgDegree n m r + 1)) ℂ

/-- The constructed unitary decomposition of bidegree polynomials. -/
def cgPolynomialDecomposition (n m : ℕ) : BiPolySpin n m ≃ₗᵢ[ℂ] CGSpace n m :=
  (cgWeightBasis n m).repr.trans (cgDirectSumBasis n m).repr.symm

/-- The unitary Clebsch–Gordan equivalence for the physical Hilbert tensor product. -/
def clebschGordan (n m : ℕ) : SpinPair n m ≃ₗᵢ[ℂ] CGSpace n m :=
  (biPolyTensorModel n m).trans (cgPolynomialDecomposition n m)

/-- The inverse decomposition sends each direct-sum coordinate to its constructed physical weight. -/
theorem cgPolynomialDecomposition_symm_basis (n m : ℕ) (i : CGWeightIndex n m) :
    (cgPolynomialDecomposition n m).symm (cgDirectSumBasis n m i) = cgWeightVector n m i := by
  change (cgWeightBasis n m).repr.symm
    ((cgDirectSumBasis n m).repr (cgDirectSumBasis n m i)) = _
  rw [OrthonormalBasis.repr_self, OrthonormalBasis.repr_symm_single, cgWeightBasis_apply]

/-- The linear coordinate injection into the finite Hilbert direct sum. -/
def cgDirectSumInjection (n m : ℕ) (r : CGIndex n m) :
    SpinSpace (cgDegree n m r) →ₗ[ℂ] CGSpace n m where
  toFun v := PiLp.single (β := fun s : CGIndex n m => SpinSpace (cgDegree n m s)) 2 r v
  map_add' v w := by
    ext s k
    by_cases h : s = r
    · subst s; simp
    · simp [h]
  map_smul' c v := by
    ext s k
    by_cases h : s = r
    · subst s; simp
    · simp [h]

/-- The decomposition realizes the entire normalized summand, not just its highest vector. -/
theorem cgPolynomialDecomposition_symm_single (n m : ℕ) (r : CGIndex n m)
    (v : SpinSpace (cgDegree n m r)) :
    (cgPolynomialDecomposition n m).symm (PiLp.single 2 r v) = cgSummand n m r v := by
  change (cgPolynomialDecomposition n m).symm (cgDirectSumInjection n m r v) = _
  rw [← (EuclideanSpace.basisFun (Fin (cgDegree n m r + 1)) ℂ).toBasis.sum_repr v]
  simp only [map_sum, map_smul,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  have hh := cgPolynomialDecomposition_symm_basis n m ⟨r, k⟩
  simpa only [cgDirectSumBasis, Pi.orthonormalBasis_apply, EuclideanSpace.basisFun_apply,
    cgWeightVector, cgDirectSumInjection, LinearMap.coe_mk, AddHom.coe_mk] using hh

end Foundations.Spin
