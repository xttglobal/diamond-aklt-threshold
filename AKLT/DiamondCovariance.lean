/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondFrame
import AKLT.DiamondRotation
import AKLT.PhysicalGraphIntertwining

/-! A change of physical spin axes acts orthogonally on measured Bloch
vectors. The induced transformation agrees on every homogeneous
many-body amplitude with the diagonal SU(2) representation. -/
namespace AKLT.DiamondCovariance
open DiamondSpinor DiamondFrame DiamondStars DiamondRotation DiamondPatchLaw Foundations.Spin Matrix
open scoped ComplexConjugate InnerProductSpace
noncomputable section

def turn (g : SU2) (u : Spinor) : Spinor := g.val.transpose *ᵥ u

theorem unitary_mass (g : SU2) (u : Spinor) : mass (turn g u)=mass u := by
  let A := g.val.transpose
  have hu : A.conjTranspose*A=1 := mem_unitaryGroup_iff'.mp (transpose_mem_unitaryGroup_iff.mpr g.property.1)
  have eq (v : Spinor) : (mass v:ℂ) = star v ⬝ᵥ v := by
    simp [mass,dotProduct,Fin.sum_univ_two,Complex.mul_conj,mul_comm, RCLike.star_def]
  apply Complex.ofReal_injective
  rw [eq,eq]
  change star (A *ᵥ u) ⬝ᵥ (A *ᵥ u) = _
  rw [star_mulVec,dotProduct_mulVec,vecMul_vecMul,hu,vecMul_one]

theorem singlet (g : SU2) (u v : Spinor) : DiamondSpinor.det (turn g u) (turn g v) = DiamondSpinor.det u v := by
  have h : g.val 0 0*g.val 1 1-g.val 0 1*g.val 1 0=1 := by
    simpa [Matrix.det_fin_two] using (mem_specialUnitaryGroup_iff.mp g.property).2
  simp only [turn,DiamondSpinor.det,mulVec,dotProduct,Fin.sum_univ_two,transpose_apply]
  linear_combination (u 0*v 1-u 1*v 0)*h

theorem vector_inner (g : SU2) (u v : Spinor) :
    inner ℝ (vector (turn g u)) (vector (turn g v))=inner ℝ (vector u) (vector v) := by
  have h := det_identity (turn g u) (turn g v)
  rw [singlet,unitary_mass,unitary_mass] at h
  linarith [det_identity u v]

private def axis (i : Fin 3) : Spin := ⟨EuclideanSpace.single i 1,
  mem_sphere_zero_iff_norm.mpr (by simp)⟩
private theorem axis_inner (i : Fin 3) (u : Space) : inner ℝ (axis i).val u=u i := by
  simp [axis,EuclideanSpace.inner_single_left]

/-- A single orthogonal transformation works for every spinor, including
arbitrary phase choices at every site. -/
theorem exists_rotation (g : SU2) : ∃ U : Space ≃ₗᵢ[ℝ] Space, ∀ u : Spinor,
    mass u=1 → U (vector u)=vector (turn g u) := by
  let w (i : Fin 3) := vector (turn g (frame (axis i)))
  have frame_vec (s : Spin) : vector (frame s)=s.val := congrArg Subtype.val (frame_dir s)
  have hon : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    simp [w,vector_inner,frame_vec,axis,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,eq_comm]
  let b := basisOfOrthonormalOfCardEqFinrank hon (by simp [Space])
  let B := b.toOrthonormalBasis (by simpa [b] using hon)
  have hB (i : Fin 3) : B i=w i := by simp [B,b]
  refine ⟨B.repr.symm,fun u _ => ?_⟩
  apply B.repr.injective
  rw [B.repr.apply_symm_apply]
  ext i
  rw [B.repr_apply_apply,hB]
  simp [w,vector_inner,frame_vec,axis_inner]

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem evaluated_action (d : V → ℕ) (g : SU2) (v : SpinMany d) (z : V → Spinor) :
    evaluation d (fun p => z p.1 p.2) (spinManyRep d g v) =
    evaluation d (fun p => turn g (z p.1) p.2) v := by
  change MvPolynomial.aeval _ (manyPolynomialModel d (spinManyRep d g v)).val=_
  rw [manyPolynomialModel_intertwines]
  have he : (MvPolynomial.aeval (fun p : V × Fin 2 => z p.1 p.2)).comp
      (manySpinPolynomialAction g.val) = MvPolynomial.aeval (fun p => turn g (z p.1) p.2) := by
    ext1 p
    simp [manySpinPolynomialAction_X,turn,Matrix.mulVec,dotProduct,smul_eq_mul]
  exact congrArg (fun f : MvPolynomial (V × Fin 2) ℂ →ₐ[ℂ] ℂ => f (manyPolynomialModel d v).val) he

theorem row_action (d : V → ℕ) (g : SU2) (z : V → Spinor) :
    row d (fun p => z p.1 p.2) ᵥ* LinearMap.toMatrix (spinManyBasis d) (spinManyBasis d) (spinManyRep d g)
      = row d (fun p => turn g (z p.1) p.2) := by
  funext j
  change _ = evaluation d (fun p => turn g (z p.1) p.2) (spinManyBasis d j)
  rw [← evaluated_action d g (spinManyBasis d j) z]
  have he := congrArg (evaluation d (fun p => z p.1 p.2)) ((spinManyBasis d).sum_repr
    (spinManyRep d g (spinManyBasis d j)))
  simpa only [Matrix.vecMul,dotProduct,LinearMap.toMatrix_apply,DiamondPatchLaw.row,
    map_sum,map_smul,smul_eq_mul,mul_comm] using he

end
end AKLT.DiamondCovariance
