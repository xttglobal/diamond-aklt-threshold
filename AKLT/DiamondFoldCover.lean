/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondFiniteFolding
import AKLT.DiamondFoldIncidence
import AKLT.DiamondPermutationAverage

/-! The double cover projects onto the ordinary torus at every bond,
including its seams. Only the operation of selecting a single output
sheet can change which input label is read at an incoming bond. -/
namespace AKLT.DiamondFoldCover
open DiamondSlabTransfer DiamondCycleCut DiamondAdaptedCover DiamondPartitionCoordinates
open DiamondTorusPermutations DiamondRepeatedSlab
noncomputable section
variable {n : ℕ} {J : Type*}

def eps (t : Vertex n) : Ring n := (t.val%2:ℕ)
def high (t : Vertex n) : Ring n := ((t.val+1)/2:ℕ)

private theorem next (t : Vertex n) :
    eps t+eps (successor t)=1 ∧ high (successor t)=high t+eps (successor t) := by
  have lim := t.isLt
  by_cases h : t.val+1<2*(n+1)
  · have e : (successor t).val=t.val+1 := by simp [successor,h]
    have a : t.val%2+(successor t).val%2=1 := by rw [e]; omega
    have b : ((successor t).val+1)/2=(t.val+1)/2+(successor t).val%2 := by rw [e]; omega
    exact ⟨by simpa [eps] using congrArg (fun k : ℕ => (k : Ring n)) a,
      by simpa [high,eps] using congrArg (fun k : ℕ => (k : Ring n)) b⟩
  · have e : (successor t).val=0 := by simp [successor,h]
    have a : t.val%2=1 := by omega
    have b : (t.val+1)/2=n+1 := by omega
    simp only [eps,high,e,a,b,Nat.zero_mod,Nat.zero_add,Nat.reduceDiv,Nat.cast_zero,
      Nat.cast_one,add_zero,ZMod.natCast_self,true_and]

def project (p : Adapted n) : G n :=
  (p.2.1+p.2.1+eps p.1,p.2.1+high p.1,p.2.2)

theorem project_pack (v : Fin 2) (x : Ordinary n) : project (pack n (v,x))=ordinaryCell n x := by
  rcases x with ⟨l,y,z⟩
  let t := level v l
  have nat : t.val=l.val+(n+1)*v.val := rfl
  have vl : (t.val:Ring n)=(ZMod.finEquiv _ l) := by
    rw [nat,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero]
    exact ZMod.natCast_zmod_val (ZMod.finEquiv _ l)
  have a : t.val/2+t.val/2+t.val%2=t.val := by omega
  have b : t.val/2+(t.val+1)/2=t.val := by omega
  have a' := congrArg (fun k : ℕ => (k : Ring n)) a
  have b' := congrArg (fun k : ℕ => (k : Ring n)) b
  simp only [Nat.cast_add,vl] at a' b'
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change (y+(t.val/2:ℕ))+(y+(t.val/2:ℕ))+((t.val%2:ℕ):Ring n)=ZMod.finEquiv _ l+y+y
    linear_combination a'
  · change (y+(t.val/2:ℕ))+(((t.val+1)/2:ℕ):Ring n)=ZMod.finEquiv _ l+y
    linear_combination b'

theorem project_edge (p : Adapted n) (j : Fin 4) :
    project (adaptedDest p j)=project p+delta n j := by
  rcases p with ⟨t,r,z⟩
  obtain ⟨e,h⟩ := next t
  obtain ⟨e',h'⟩ := next (previous t)
  rw [(successor_previous t).1] at e' h'
  have ev (u : Vertex n) : ((u.val%2:ℕ):Ring n)=eps u := rfl
  fin_cases j <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [adaptedDest,project,delta,DiamondTorusLaw.modCell,DiamondWalk.offset,destR,destK,ev] <;>
      first | linear_combination e | linear_combination e' | linear_combination h + e |
        linear_combination -h' | linear_combination h' | abel

private theorem back_after (p : Adapted n) (j : Fin 4) :
    DiamondFoldIncidence.incoming (adaptedDest p j).1 (adaptedDest p j).2 j=p := by
  rcases p with ⟨t,r,z⟩
  fin_cases j <;> simp [adaptedDest,DiamondFoldIncidence.incoming,DiamondFoldIncidence.backR,
    DiamondFoldIncidence.backK,destR,destK,(successor_previous t).1,(successor_previous t).2]

private theorem after_back (t : Vertex n) (p : Cross n) (j : Fin 4) :
    adaptedDest (DiamondFoldIncidence.incoming t p j) j=(t,p) := by
  rcases p with ⟨r,z⟩
  fin_cases j <;> simp [adaptedDest,DiamondFoldIncidence.incoming,DiamondFoldIncidence.backR,
    DiamondFoldIncidence.backK,destR,destK,(successor_previous t).1,(successor_previous t).2]

def lift (c : G n → Labels → J) : DiamondSlabTransfer.Array n J := fun t p => c (project (t,p))
def sheet (g : DiamondSlabTransfer.Array n J) (v : Fin 2) (x : G n) :=
  DiamondFiniteFolding.sheet g v ((ordinaryCell n).symm x)

theorem lift_label (c : G n → Labels → J) :
    lift c=DiamondFiniteFolding.lift (fun x => c (ordinaryCell n x)) := by
  funext t p j
  obtain ⟨⟨v,x⟩,h⟩ := (pack n).surjective (t,p)
  change c (project (t,p)) j=c (ordinaryCell n ((pack n).symm (t,p)).2) j
  rw [←h,project_pack,Equiv.symm_apply_apply]

theorem incident_lift [DecidableEq J] (c : G n → Labels → J)
    (b : Bool) (t : Vertex n) (p : Cross n) (j : Labels) :
    DiamondFoldIncidence.incident (lift c) b t p j=DiamondPermutationAverage.incident c b (project (t,p)) j := by
  cases b
  · rfl
  · have h := project_edge (DiamondFoldIncidence.incoming t p j) j
    rw [after_back] at h
    exact congrArg (fun x => c x j) (eq_sub_iff_add_eq.mpr h.symm)

def point (v : Fin 2) (x : G n) := pack n (v,(ordinaryCell n).symm x)
def risk (v : Fin 2) (x : G n) (j : Labels) : ℝ :=
  if (v,(ordinaryCell n).symm (x-delta n j))∈seam n then 1 else 0

theorem sheet_read [DecidableEq J] (g : DiamondSlabTransfer.Array n J) (v : Fin 2)
    (b : Bool) (x : G n) (j : Labels) (safe : risk v x j=0) :
    DiamondPermutationAverage.incident (sheet g v) b x j=
      DiamondFoldIncidence.incident g b (point v x).1 (point v x).2 j := by
  cases b
  · rfl
  · have good : (v,(ordinaryCell n).symm (x-delta n j))∉seam n := by simpa [risk] using safe
    let a := (ordinaryCell n).symm (x-delta n j)
    have he : ordinaryDest a j=(ordinaryCell n).symm x := by
      apply (ordinaryCell n).injective
      rw [ordinary_edge,Equiv.apply_symm_apply]
      rw [Equiv.apply_symm_apply]
      exact sub_add_cancel x _
    have h := away (v,a) good j
    rw [he] at h
    change adaptedDest (pack n (v,a)) j=point v x at h
    have inv := back_after (pack n (v,a)) j
    rw [h] at inv
    change g (pack n (v,a)).1 (pack n (v,a)).2 j=g _ _ j
    rw [inv]

end
end AKLT.DiamondFoldCover
