/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondQuantumTomography
import AKLT.DiamondTorusNetwork

/-! A saturated bipartite torus carries an explicit physical VBS vector.
Its normalized-basis coherent diagonal is the product of the spherical
kernels, including all parallel copies of each bond. -/
namespace AKLT.DiamondTorusVector
open DiamondStars DiamondSpinor DiamondFrame DiamondMagnetic DiamondQuantumTomography
open DiamondPatchLaw Foundations.Spin Matrix
open scoped ComplexConjugate ComplexOrder
noncomputable section
variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
abbrev V (C : Type*) := C × Bool
abbrev RingV (C : Type*) := MvPolynomial (V C × Fin 2) ℂ

private theorem products {E : Type*} [DecidableEq E] (s : Finset E)
    (a b : E → V C) : (∏ e ∈ s, graphSpinBracket (a e) (b e)) ∈
    ManySpinPolynomial (∑ e ∈ s, edgeSpinDegree (a e) (b e)) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa [graphBracketProduct,graphSpinDegree] using
      graphBracketProduct_degree (∅ : Finset (V C × V C))
  | @insert e s he ih =>
    rw [Finset.prod_insert he,Finset.sum_insert he]
    exact manySpinPolynomial_mul_mem _ _ _ _ (graphSpinBracket_degree ..) ih

def polynomial (d : Fin n → C ≃ C) : RingV C :=
  ∏ j : Fin n, ∏ p : C, graphSpinBracket (p,false) (d j p,true)

theorem degree (d : Fin n → C ≃ C) : polynomial d ∈ ManySpinPolynomial (fun _ : V C => n) := by
  let a (p : Fin n × C) : V C := (p.2,false)
  let b (p : Fin n × C) : V C := (d p.1 p.2,true)
  have h := products Finset.univ a b
  have eq : (∑ e : Fin n × C, edgeSpinDegree (a e) (b e))=fun _ : V C => n := by
    funext x
    rcases x with ⟨p,z⟩
    simp only [Finset.sum_apply,Fintype.sum_prod_type,edgeSpinDegree,a,b]
    have perm (j : Fin n) : (∑ q : C, if p=d j q then 1 else 0)=(1:ℕ) :=
      ((d j).sum_comp (fun q => if p=q then (1:ℕ) else 0)).trans (by simp)
    cases z <;> simp [perm]
  rw [eq,Fintype.prod_prod_type] at h
  exact h

def vector (d : Fin n → C ≃ C) : BasisIndex (V C) n → ℂ :=
  (spinManyBasis (fun _ : V C => n)).equivFun
    ((manyPolynomialModel (fun _ : V C => n)).symm ⟨polynomial d,degree d⟩)

def density (d : Fin n → C ≃ C) := Matrix.vecMulVec (vector d) (star (vector d))
theorem positive (d : Fin n → C ≃ C) : (density d).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

theorem evaluation_eq (d : Fin n → C ≃ C) (z : V C × Fin 2 → ℂ) :
    (∑ i, row (fun _ : V C => n) z i * vector d i) = MvPolynomial.aeval z (polynomial d) := by
  let deg (_ : V C) := n
  let v := (manyPolynomialModel deg).symm ⟨polynomial d,degree d⟩
  change (∑ i, DiamondPatchLaw.row deg z i * (spinManyBasis deg).equivFun v i)=_
  have he := congrArg (evaluation deg z) ((spinManyBasis deg).sum_equivFun v)
  simp only [map_sum,map_smul,smul_eq_mul] at he
  rw [show MvPolynomial.aeval z (polynomial d)=evaluation deg z v by
    change _=MvPolynomial.aeval z (manyPolynomialModel deg ((manyPolynomialModel deg).symm _)).val
    rw [LinearEquiv.apply_symm_apply]]
  simpa only [DiamondPatchLaw.row,mul_comm] using he

theorem coherent (d : Fin n → C ≃ C) (u : V C → Spinor) (hu : ∀ x, mass (u x)=1) :
    ((density d)*povm n (fun x => direction (u x) (hu x))).trace =
      (n+1:ℂ)^Fintype.card (V C) * ∏ j, ∏ p,
        (kernel (direction (u (p,false)) (hu _)) (antipode (direction (u (d j p,true)) (hu _))) : ℂ) := by
  rw [unit_trace]
  congr 1
  let z (p : V C × Fin 2) := u p.1 p.2
  let r := row (fun _ : V C => n) z
  have gram : quadratic r (density d) =
      ((Complex.normSq (∑ i, r i * vector d i)):ℂ) := by
    rw [←Complex.mul_conj]
    simp only [quadratic,density,Matrix.vecMulVec_apply,Pi.star_apply,RCLike.star_def,
      map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  change quadratic r (density d)=_
  rw [gram,evaluation_eq]
  simp only [polynomial,map_prod,Complex.ofReal_prod,graphSpinBracket,map_sub,map_mul,MvPolynomial.aeval_X]
  change (∏ j, ∏ p, (Complex.normSq (det (u (p,false)) (u (d j p,true))):ℂ))=_
  simp only [squared_bracket _ _ (hu _) (hu _)]

theorem physical (L M : ℕ) (s : DiamondTorusLaw.Site L → Spin) :
    ((density (DiamondTorusNetwork.destinations L M)) * povm (4*M)
      (fun x : DiamondTorusLaw.Site L => if x.2 then antipode (s x) else s x)).trace =
      (4*M+1:ℂ)^Fintype.card (DiamondTorusLaw.Site L)*(DiamondTorusLaw.energy L M 0 s:ℂ) := by
  let t (x : DiamondTorusLaw.Site L) := if x.2 then antipode (s x) else s x
  have ht := coherent (DiamondTorusNetwork.destinations L M) (fun x => frame (t x)) (fun x => frame_unit _)
  simp only [frame_dir] at ht
  rw [ht]
  push_cast
  congr 1
  rw [←(finProdFinEquiv (m := 4) (n := M)).prod_comp,Fintype.prod_prod_type]
  have inv (z : Spin) : antipode (antipode z)=z := Subtype.ext (neg_neg _)
  simp only [t,Bool.false_eq_true,if_false,if_true,inv,DiamondTorusNetwork.destinations,
    Equiv.symm_apply_apply,Equiv.coe_addRight,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    DiamondTorusLaw.energy,DiamondGibbs.bias_zero,Finset.prod_const_one,mul_one,Complex.ofReal_prod,Complex.ofReal_pow]
  rw [Finset.prod_comm]
  simp only [Finset.prod_pow,one_pow,mul_one,Complex.ofReal_pow,Complex.ofReal_prod]

end
end AKLT.DiamondTorusVector
