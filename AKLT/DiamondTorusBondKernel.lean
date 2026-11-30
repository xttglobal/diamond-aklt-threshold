/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondPairPolynomial
import AKLT.DiamondTorusVector

/-! Every coefficient column on a physical torus bond lies in the kernel
of all forbidden pair-spin sectors, at every bond multiplicity. -/
namespace AKLT.DiamondTorusBondKernel
open Matrix MvPolynomial Foundations.Spin DiamondPairPolynomial DiamondWindowTensor
open DiamondTorusLaw DiamondTorusVector DiamondTorusNetwork DiamondMagnetic
noncomputable section

private def edge (L : ℕ) (p : Cell L) (j : Fin 4) :=
  graphSpinBracket (p,false) (p+modCell L (DiamondWalk.offset j),true)

theorem divides (L M : ℕ) (p : Cell L) (j : Fin 4) :
    edge L p j^M ∣ polynomial (destinations L M) := by
  have eq : polynomial (destinations L M)=∏ h : Fin 4, ∏ x : Cell L, edge L x h^M := by
    unfold polynomial destinations
    rw [←(finProdFinEquiv (m := 4) (n := M)).prod_comp,Fintype.prod_prod_type]
    simp only [Equiv.symm_apply_apply,Equiv.coe_addRight,edge,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,Finset.prod_pow]
  rw [eq]
  exact dvd_trans (Finset.dvd_prod_of_mem (fun x => edge L x j^M) (Finset.mem_univ p))
    (Finset.dvd_prod_of_mem (fun h => ∏ x : Cell L, edge L x h^M) (Finset.mem_univ j))

variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T] [DecidableEq I] [DecidableEq J] [DecidableEq T]

private def tuple (a : Fin 2 ≃ I) (n : ℕ) : BasisIndex I n ≃ Pair n :=
  ((a.symm.arrowCongr (Equiv.refl (Fin (n+1)))).trans (finTwoArrowEquiv _))

private theorem transfer (a : Fin 2 ≃ I) (n : ℕ) (H : Matrix (Pair n) (Pair n) ℂ)
    (w : BasisIndex I n → ℂ) (h : H *ᵥ (w ∘ (tuple a n).symm)=0) :
    spinPairLocalMatrix (fun _ : I => n) (a 0) (a 1) H *ᵥ w=0 := by
  have all (x : I) : x=a 0 ∨ x=a 1 := by
    obtain ⟨b,rfl⟩ := a.surjective x
    fin_cases b <;> simp
  have vac (s t : BasisIndex I n) : ∀ x : I, x≠a 0 → x≠a 1 → s x=t x :=
    fun x l r => ((all x).elim l r).elim
  have eq : spinPairLocalMatrix (fun _ : I => n) (a 0) (a 1) H=H.submatrix (tuple a n) (tuple a n) := by
    ext s t
    unfold spinPairLocalMatrix
    rw [if_pos (vac s t)]
    rfl
  rw [eq,Matrix.submatrix_mulVec_equiv,h]
  rfl

theorem kernel (L M : ℕ) (p : Cell L) (j : Fin 4) (e : I ⊕ J ≃ Site L) (a : Fin 2 ≃ I)
    (left : e (.inl (a 0))=(p,false)) (right : e (.inl (a 1))=(p+modCell L (DiamondWalk.offset j),true))
    (k : BasisIndex J (4*M)) :
    let n := 4*M
    let B := (spinPairBasis n n).toBasis
    spinPairLocalMatrix (fun _ : I => n) (a 0) (a 1) (LinearMap.toMatrix B B (DiamondBond.forbidden n M).toLinearMap) *ᵥ
      (fun x => vector (destinations L M) (join e _ (x,k)))=0 := by
  let E := (a.sumCongr (Equiv.refl J)).trans e
  let n := 4*M
  let ds := destinations L M
  have deg : 3*M+M=n := by dsimp [n]; omega
  have general (l : ℕ) (d : Fin l → Cell L ≃ Cell L) (h : 3*M+M=l)
      (factor : graphSpinBracket (E (.inl 0)) (E (.inl 1))^M ∣ polynomial d)
      (q : BasisIndex J l) :
      let B := (spinPairBasis l l).toBasis
      LinearMap.toMatrix B B (DiamondBond.forbidden l M).toLinearMap *ᵥ
        (fun x => vector d (cfg E l (x,q)))=0 := by
    subst l
    exact columns E (3*M) M (vector d) (polynomial d)
      (fun z => by simp_rw [rows_eq]; exact evaluation_eq d z) factor q
  have h := general n ds deg (by simpa [E,left,right,edge,ds] using divides L M p j) k
  apply transfer a n
  convert h using 2
  funext x
  apply congrArg (vector ds)
  funext t
  obtain ⟨q,rfl⟩ := e.surjective t
  cases q with
  | inl u =>
    obtain ⟨s,rfl⟩ := a.surjective u
    change join e _ _ (e (.inl (a s)))=join E _ _ (E (.inl s))
    rw [join_left,join_left]
    change (finTwoArrowEquiv _).symm x (a.symm (a s))=(finTwoArrowEquiv _).symm x s
    rw [Equiv.symm_apply_apply]
  | inr u =>
    change join e _ _ (e (.inr u))=join E _ _ (E (.inr u))
    rw [join_right,join_right]
    rfl

end
end AKLT.DiamondTorusBondKernel
