/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.TensorDirectSum

/-! # The two unitary triple-spin decompositions

Both coupling orders are compositions of the
constructed physical CG maps, tensor associativity and unitary
finite-sum distribution. Their change of basis is recoupling.
-/

noncomputable section
open scoped TensorProduct
namespace Foundations.Spin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A unitary CG iteration with the external physical spin on the left. -/
def spinTensorSumClebschGordan (n : ℕ) (m : ι → ℕ) :
    SpinSpace n ⊗[ℂ] (PiLp 2 (fun i => SpinSpace (m i))) ≃ₗᵢ[ℂ]
      PiLp 2 (fun i => CGSpace n (m i)) :=
  (TensorProduct.commIsometry ℂ _ _).trans
    ((spinSumTensorIsometry m n).trans
      (LinearIsometryEquiv.piLpCongrRight 2 (fun i =>
        (TensorProduct.commIsometry ℂ (SpinSpace (m i)) (SpinSpace n)).trans
          (clebschGordan n (m i)))))

/-- The physical triple tensor product with the declared left association. -/
abbrev SpinTriple (n m l : ℕ) := SpinPair n m ⊗[ℂ] SpinSpace l

/-- Full left-coupled Hilbert coordinate space, including all intermediate and final spins. -/
abbrev CGLeftSpace (n m l : ℕ) :=
  PiLp 2 (fun r : CGIndex n m => CGSpace (cgDegree n m r) l)

/-- Full right-coupled Hilbert coordinate space, including all intermediate and final spins. -/
abbrev CGRightSpace (n m l : ℕ) :=
  PiLp 2 (fun r : CGIndex m l => CGSpace n (cgDegree m l r))

/-- The unitary coupling of the first two factors, followed by the third. -/
def cgTripleLeft (n m l : ℕ) : SpinTriple n m l ≃ₗᵢ[ℂ] CGLeftSpace n m l :=
  ((clebschGordan n m).rTensor (SpinSpace l)).trans
    (spinSumClebschGordan (fun r : CGIndex n m => cgDegree n m r) l)

/-- The unitary coupling of the last two factors, followed by the first. -/
def cgTripleRight (n m l : ℕ) : SpinTriple n m l ≃ₗᵢ[ℂ] CGRightSpace n m l :=
  (TensorProduct.assocIsometry ℂ (SpinSpace n) (SpinSpace m) (SpinSpace l)).trans
    (((clebschGordan m l).lTensor (SpinSpace n)).trans
      (spinTensorSumClebschGordan n (fun r : CGIndex m l => cgDegree m l r)))

/-- The recoupling equivalence between the two coupling orders. -/
def spinRecoupling (n m l : ℕ) : CGLeftSpace n m l ≃ₗᵢ[ℂ] CGRightSpace n m l :=
  (cgTripleLeft n m l).symm.trans (cgTripleRight n m l)

/-- Exact agreement of the two coupling compositions. -/
theorem spinRecoupling_cgTripleLeft (n m l : ℕ) (v : SpinTriple n m l) :
    spinRecoupling n m l (cgTripleLeft n m l v) = cgTripleRight n m l v := by
  exact congrArg (cgTripleRight n m l) ((cgTripleLeft n m l).symm_apply_apply v)

/-- Recoupling preserves the physical norm. -/
theorem spinRecoupling_norm (n m l : ℕ) (v : CGLeftSpace n m l) :
    ‖spinRecoupling n m l v‖ = ‖v‖ := (spinRecoupling n m l).norm_map v

/-- The left coupled basis includes every admissible intermediate and final weight. -/
def cgTripleLeftBasis (n m l : ℕ) :
    OrthonormalBasis ((r : CGIndex n m) × CGWeightIndex (cgDegree n m r) l) ℂ (CGLeftSpace n m l) :=
  Pi.orthonormalBasis fun r => cgDirectSumBasis (cgDegree n m r) l

/-- The right coupled basis includes every admissible intermediate and final weight. -/
def cgTripleRightBasis (n m l : ℕ) :
    OrthonormalBasis ((r : CGIndex m l) × CGWeightIndex n (cgDegree m l r)) ℂ (CGRightSpace n m l) :=
  Pi.orthonormalBasis fun r => cgDirectSumBasis n (cgDegree m l r)

/-- Scalar matrix entries of the recoupling equivalence. -/
def spinRecouplingCoefficient (n m l : ℕ)
    (i : (r : CGIndex m l) × CGWeightIndex n (cgDegree m l r))
    (j : (r : CGIndex n m) × CGWeightIndex (cgDegree n m r) l) : ℂ :=
  inner ℂ (cgTripleRightBasis n m l i) (spinRecoupling n m l (cgTripleLeftBasis n m l j))

/-- The recoupling entry is the overlap of the two physical coupled vectors. -/
theorem spinRecouplingCoefficient_physical (n m l : ℕ)
    (i : (r : CGIndex m l) × CGWeightIndex n (cgDegree m l r))
    (j : (r : CGIndex n m) × CGWeightIndex (cgDegree n m r) l) :
    spinRecouplingCoefficient n m l i j =
      inner ℂ ((cgTripleRight n m l).symm (cgTripleRightBasis n m l i))
        ((cgTripleLeft n m l).symm (cgTripleLeftBasis n m l j)) := by
  have h := LinearIsometryEquiv.inner_map_map (𝕜 := ℂ) (cgTripleRight n m l)
    ((cgTripleRight n m l).symm (cgTripleRightBasis n m l i))
    ((cgTripleLeft n m l).symm (cgTripleLeftBasis n m l j))
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h

end Foundations.Spin
