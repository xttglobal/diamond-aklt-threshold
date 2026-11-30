/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondAdaptedCover
import AKLT.DiamondTorusLaw

/-! Identification of the integrated A-site potentials with the original
bond integral, in strip coordinates and in ordinary cell coordinates. -/
namespace AKLT.DiamondPartitionCoordinates
open MeasureTheory DiamondStars DiamondSlabTransfer DiamondSeamComparison DiamondAdaptedCover
noncomputable section
variable {I J : Type*} [Fintype I]

private def join (I : Type*) [Fintype I] :
    ((I → Spin) × (I → Spin)) ≃ᵐ (I × Bool → Spin) where
  toFun q p := if p.2 then q.1 p.1 else q.2 p.1
  invFun s := (fun p => s (p,true),fun p => s (p,false))
  left_inv := by intro q; simp
  right_inv := by intro s; funext ⟨p,b⟩; cases b <;> rfl
  measurable_toFun := measurable_pi_lambda _ fun p => by cases h : p.2 <;> simp [h] <;> fun_prop
  measurable_invFun := (measurable_pi_lambda _ fun p => measurable_pi_apply (p,true)).prodMk
    (measurable_pi_lambda _ fun p => measurable_pi_apply (p,false))

private theorem join_preserving (I : Type*) [Fintype I] : MeasurePreserving (join I)
    ((areaI I).prod (areaI I)) (areaI (I × Bool)) := by
  let e := join I
  refine ⟨e.measurable,(Measure.pi_eq (fun s _ => ?_)).symm⟩
  have pre : e ⁻¹' Set.univ.pi s =
      (Set.univ.pi (fun i : I => s (i,true))) ×ˢ (Set.univ.pi (fun i : I => s (i,false))) := by
    ext q
    simp [Set.mem_pi,e,join,Prod.forall,Bool.forall_bool,and_comm,forall_and]
  rw [e.map_apply,pre,Measure.prod_prod,areaI,Measure.pi_pi,Measure.pi_pi,Fintype.prod_prod_type]
  simp [Fintype.prod_bool,Finset.prod_mul_distrib,mul_comm]

def integrand (M : ℕ) (H : J → C(Spin × Spin,ℝ)) (d : I → Fin 4 → I) (c : I → Fin 4 → J)
    (s : I × Bool → Spin) := ∏ x, ∏ j, pairWeight M H (c x j) (s (x,false)) (s (d x j,true))

theorem full (M : ℕ) (H : J → C(Spin × Spin,ℝ)) (d : I → Fin 4 → I) (c : I → Fin 4 → J) :
    (∫ s, integrand M H d c s ∂areaI (I × Bool)) = Z M H d c := by
  rw [←(join_preserving I).integral_comp (join I).measurableEmbedding]
  exact eliminate_A M H d c

private def assoc (n : ℕ) : (Adapted n × Bool) ≃ (DiamondCycleCut.Vertex n × (Cross n × Bool)) :=
  Equiv.prodAssoc _ _ _

theorem slab {n : ℕ} (M : ℕ) (H : J → C(Spin × Spin,ℝ)) (c : DiamondSlabTransfer.Array n J) :
    partition M H c = Z M H adaptedDest (fun p => c p.1 p.2) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Adapted n × Bool => Spin) (assoc n).symm
  let mp := (measurePreserving_piCongrLeft (fun _ : Adapted n × Bool => area) (assoc n).symm).comp
    (flatten (DiamondCycleCut.Vertex n) (Cross n × Bool))
  rw [←full]
  have eq := mp.integral_comp
    (e.measurableEmbedding.comp (MeasurableEquiv.curry _ _ Spin).symm.measurableEmbedding)
    (integrand M H adaptedDest (fun p : Adapted n => c p.1 p.2))
  refine (integral_congr_ae (ae_of_all _ fun s => ?_)).trans eq
  have pull (p : Adapted n × Bool) :
      e ((MeasurableEquiv.curry _ _ Spin).symm s) p=s p.1.1 (p.1.2,p.2) := rfl
  change physical M H c s = integrand M H adaptedDest _ (e _)
  simp only [integrand,Fintype.prod_prod_type,Fin.prod_univ_four,adaptedDest,pull,physical,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,
    wall,Finset.prod_mul_distrib]
  ac_rfl

def ordinaryCell (n : ℕ) : Ordinary n ≃ DiamondTorusLaw.Cell n where
  toFun := fun ⟨l,y,z⟩ => ((ZMod.finEquiv _ l)+y+y,(ZMod.finEquiv _ l)+y,z)
  invFun := fun ⟨a,b,z⟩ => ((ZMod.finEquiv _).symm (b+b-a),a-b,z)
  left_inv := by
    rintro ⟨l,y,z⟩
    apply Prod.ext
    · apply (ZMod.finEquiv _).injective
      simp only [RingEquiv.apply_symm_apply]; abel
    · change (((ZMod.finEquiv _ l)+y+y)-((ZMod.finEquiv _ l)+y),z)=(y,z)
      exact Prod.ext (by abel) rfl
  right_inv := by
    rintro ⟨a,b,z⟩
    simp only [RingEquiv.apply_symm_apply]
    exact Prod.ext (by abel) (Prod.ext (by abel) rfl)

theorem ordinary_edge (n : ℕ) (x : Ordinary n) (j : Fin 4) :
    ordinaryCell n (ordinaryDest x j)=ordinaryCell n x+DiamondTorusLaw.modCell n (DiamondWalk.offset j) := by
  rcases x with ⟨l,y,z⟩
  fin_cases j <;> ext <;> simp [ordinaryCell,ordinaryDest,DiamondTorusLaw.modCell,DiamondWalk.offset,destK] <;> abel

theorem ordinary {n : ℕ} (M : ℕ) (H : J → C(Spin × Spin,ℝ)) (c : DiamondTorusLaw.Cell n → Fin 4 → J) :
    (∫ s, integrand M H (fun p j => p+DiamondTorusLaw.modCell n (DiamondWalk.offset j)) c s
        ∂DiamondTorusLaw.base n)=Z M H ordinaryDest (fun x => c (ordinaryCell n x)) := by
  change (∫ s, integrand M H _ c s ∂areaI (DiamondTorusLaw.Cell n × Bool))=_
  rw [full,relabel (ordinaryCell n)]
  congr 1
  funext x j
  exact (congrArg (ordinaryCell n).symm (ordinary_edge n x j).symm).trans
    ((ordinaryCell n).symm_apply_apply _)

end
end AKLT.DiamondPartitionCoordinates
