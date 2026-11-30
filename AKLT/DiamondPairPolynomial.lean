/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondWindowTensor
import AKLT.DiamondQuantumTomography
import AKLT.DiamondBond
import AKLT.PolynomialHomogeneousFactor
import Mathlib.Algebra.MvPolynomial.Funext

/-! A bracket power in the complete physical polynomial forces the
forbidden projector to annihilate every individual spectator column.
Coherent contraction at arbitrary exterior spinors detects all columns. -/
namespace AKLT.DiamondPairPolynomial
open Matrix MvPolynomial Foundations.Spin DiamondQuantumTomography DiamondMagnetic
open DiamondPatchLaw DiamondWindowTensor
noncomputable section
variable {J T : Type*} [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T]
abbrev Pair (n : ℕ) := Fin (n+1) × Fin (n+1)

def cfg (e : Fin 2 ⊕ J ≃ T) (n : ℕ) : Pair n × BasisIndex J n ≃ BasisIndex T n :=
  (((finTwoArrowEquiv (Fin (n+1))).symm).prodCongr (Equiv.refl _)).trans (join e _)

def rows {S : Type*} [Fintype S] [DecidableEq S] (n : ℕ) (z : S × Fin 2 → ℂ) (a : BasisIndex S n) :=
  ∏ x, localRow (fun i => z (x,i)) (a x)
theorem rows_eq {S : Type*} [Fintype S] [DecidableEq S] (n : ℕ) (z : S × Fin 2 → ℂ) (a : BasisIndex S n) :
    rows n z a=row (fun _ : S => n) z a := by
  simp [rows,DiamondSpinor.row_binary,spinConfigurationScale,spinNormalization,localRow,
    DiamondMagnetic.scale,Finset.prod_mul_distrib,mul_assoc]

theorem detect {S : Type*} [Fintype S] [DecidableEq S] (n : ℕ) (v : BasisIndex S n → ℂ)
    (h : ∀ z, ∑ a, rows n z a*v a=0) : v=0 := by
  let d (_ : S) := n
  let w := (spinManyBasis d).equivFun.symm v
  have p : (manyPolynomialModel d w).val=0 := by
    apply MvPolynomial.funext
    intro z
    have e := congrArg (evaluation d z) ((spinManyBasis d).sum_equivFun w)
    simp only [w,LinearEquiv.apply_symm_apply,map_sum,map_smul,smul_eq_mul] at e
    rw [map_zero]
    change evaluation d z w=0
    rw [←e,←h z]
    exact Finset.sum_congr rfl fun a _ => by rw [rows_eq,mul_comm]; rfl
  have hpoly : manyPolynomialModel d w=0 := Subtype.ext p
  have hz : w=0 := (manyPolynomialModel d).injective (hpoly.trans (map_zero _).symm)
  simpa only [w,LinearEquiv.apply_symm_apply,map_zero] using congrArg (spinManyBasis d).equivFun hz

def vars (e : Fin 2 ⊕ J ≃ T) (z : J × Fin 2 → ℂ) (p : T × Fin 2) : MvPolynomial SpinBiVariable ℂ :=
  Sum.elim (fun a => X (a,p.2)) (fun k => C (z (k,p.2))) (e.symm p.1)

def merged (e : Fin 2 ⊕ J ≃ T) (z : J × Fin 2 → ℂ) (u : SpinBiVariable → ℂ) (p : T × Fin 2) :=
  Sum.elim (fun a => u (a,p.2)) (fun k => z (k,p.2)) (e.symm p.1)

private theorem eval_sub (e : Fin 2 ⊕ J ≃ T) (z : J × Fin 2 → ℂ) (u : SpinBiVariable → ℂ)
    (P : MvPolynomial (T × Fin 2) ℂ) : aeval u (aeval (vars e z) P)=aeval (merged e z u) P := by
  have eq : (aeval u).comp (aeval (vars e z))=aeval (merged e z u) := by
    ext p
    obtain ⟨x,j⟩ := p
    obtain ⟨a,rfl⟩ := e.surjective x
    cases a <;> simp [vars,merged]
  exact congrArg (fun F : MvPolynomial (T × Fin 2) ℂ →ₐ[ℂ] ℂ => F P) eq

def pairRow (n : ℕ) (u : SpinBiVariable → ℂ) (a : Pair n) :=
  localRow (fun i => u (0,i)) a.1 * localRow (fun i => u (1,i)) a.2

theorem rows_split (e : Fin 2 ⊕ J ≃ T) (n : ℕ) (z : J × Fin 2 → ℂ) (u : SpinBiVariable → ℂ)
    (a : Pair n) (k : BasisIndex J n) :
    rows n (merged e z u) (cfg e n (a,k))=pairRow n u a*rows n z k := by
  unfold rows
  rw [←e.prod_comp,Fintype.prod_sum_type,Fin.prod_univ_two]
  simp [merged,cfg,join_left,join_right,pairRow,finTwoArrowEquiv]

def pairVec (n : ℕ) (v : Pair n → ℂ) := (spinPairBasis n n).toBasis.equivFun.symm v

private theorem evaluate_pair (n : ℕ) (v : Pair n → ℂ) (u : SpinBiVariable → ℂ) :
    aeval u (biPolyTensorModel n n (pairVec n v)).val=∑ a, pairRow n u a*v a := by
  let E : SpinPair n n →ₗ[ℂ] ℂ := (aeval u).toLinearMap.comp
    ((BiPolySpin n n).subtype.comp (biPolyTensorModel n n).toLinearEquiv.toLinearMap)
  have eq := congrArg E ((spinPairBasis n n).toBasis.sum_equivFun (pairVec n v))
  simp only [pairVec,LinearEquiv.apply_symm_apply,map_sum,map_smul,smul_eq_mul] at eq
  refine eq.symm.trans (Finset.sum_congr rfl fun a _ => ?_)
  change v a*aeval u (biPolyTensorModel n n (spinPairBasis n n a)).val=_
  rw [biPolyTensorModel_basis]
  simp [biPolySpinNormalizedBasis,Module.Basis.unitsSMul_apply,Units.smul_def,biPolySpinMonomialBasis_powers,
    spinBiNormalization,spinNormalization,pairRow,localRow,DiamondMagnetic.scale,mul_comm,mul_left_comm,mul_assoc]

/-- The ring factor and the coherent evaluation of each coefficient are
sufficient, even if the underlying torus has parallel edges. -/
theorem columns (e : Fin 2 ⊕ J ≃ T) (d M : ℕ) (v : BasisIndex T (d+M) → ℂ)
    (P : MvPolynomial (T × Fin 2) ℂ)
    (eval : ∀ z, ∑ a, rows (d+M) z a*v a=aeval z P)
    (factor : graphSpinBracket (e (.inl 0)) (e (.inl 1))^M ∣ P) (k : BasisIndex J (d+M)) :
    let n := d+M
    let B := (spinPairBasis n n).toBasis
    LinearMap.toMatrix B B (DiamondBond.forbidden n M).toLinearMap *ᵥ (fun a => v (cfg e n (a,k)))=0 := by
  let n := d+M
  let B := (spinPairBasis n n).toBasis
  let H := LinearMap.toMatrix B B (DiamondBond.forbidden n M).toLinearMap
  let v₁ (z : J × Fin 2 → ℂ) (a : Pair n) := ∑ l, rows n z l*v (cfg e n (a,l))
  obtain ⟨Q,hQ⟩ := factor
  have base (z : J × Fin 2 → ℂ) : (biPolyTensorModel n n (pairVec n (v₁ z))).val=aeval (vars e z) P := by
    apply MvPolynomial.funext
    intro u
    change aeval u _=aeval u _
    rw [eval_sub,evaluate_pair,←eval,←(cfg e n).sum_comp]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp only [v₁,Finset.mul_sum,rows_split,mul_assoc,n]
  have vanish (z : J × Fin 2 → ℂ) : H *ᵥ v₁ z=0 := by
    let q := aeval (vars e z) Q
    have hf : (biPolyTensorModel n n (pairVec n (v₁ z))).val=spinBracket^M*q := by
      rw [base,hQ,map_mul,map_pow]
      simp [graphSpinBracket,vars,spinBracket,q]
    have degree : IsWeightedHomogeneous spinBiWeight (spinBracket^M*q) ((M,M)+(d,d)) := by
      rw [←hf]
      have mem : IsWeightedHomogeneous spinBiWeight (biPolyTensorModel n n (pairVec n (v₁ z))).val (n,n) :=
        (biPolyTensorModel n n (pairVec n (v₁ z))).property
      simpa only [Prod.mk_add_mk,Nat.add_comm M d,n] using mem
    have hm := weightedHomogeneous_factor_of_mul spinBiWeight _ q (M,M) (d,d)
      (pow_ne_zero M spinBracket_ne_zero) (spinBracket_pow_bidegree M) degree
    have equal : pairVec n (v₁ z)=DiamondBond.bracketMap d M ⟨q,hm⟩ := by
      have hp : biPolyTensorModel n n (pairVec n (v₁ z))=spinBracketMultiply d d M ⟨q,hm⟩ := Subtype.ext hf
      have mapped := congrArg (biPolyTensorModel n n).symm hp
      rw [LinearIsometryEquiv.symm_apply_apply] at mapped
      exact mapped
    have zero := DiamondBond.forbidden_bracket d M ⟨q,hm⟩
    rw [←equal] at zero
    change DiamondBond.forbidden n M (pairVec n (v₁ z))=0 at zero
    have repr := LinearMap.toMatrix_mulVec_repr B B (DiamondBond.forbidden n M).toLinearMap (pairVec n (v₁ z))
    change H *ᵥ (B.equivFun (B.equivFun.symm (v₁ z)))=B.equivFun (DiamondBond.forbidden n M (pairVec n (v₁ z))) at repr
    simpa only [LinearEquiv.apply_symm_apply,zero,map_zero] using repr
  funext a
  let col (l : BasisIndex J n) := (H *ᵥ (fun b => v (cfg e n (b,l)))) a
  have sep : col=0 := by
    apply detect n col
    intro z
    have he := congrFun (vanish z) a
    change (∑ b, H a b*∑ l, rows n z l*v (cfg e n (b,l)))=0 at he
    simp only [Finset.mul_sum] at he
    rw [Finset.sum_comm] at he
    unfold col
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
    simpa only [mul_left_comm (H a _) (rows n z _)] using he
  exact congrFun sep k

end
end AKLT.DiamondPairPolynomial
