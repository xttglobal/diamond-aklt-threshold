/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondTorusLaw
import AKLT.DiamondSeamComparison

/-! All permutations of the four diamond bond directions descend to a
cell bijection on each sublattice of the ordinary finite torus. -/
namespace AKLT.DiamondTorusPermutations
open MeasureTheory DiamondTorusLaw DiamondWalk
noncomputable section
variable {L : ℕ}
abbrev G (L : ℕ) := DiamondTorusLaw.Cell L
abbrev Ring (L : ℕ) := ZMod (L+1)
abbrev Labels := Fin 4
def delta (L : ℕ) (i : Labels) := modCell L (offset i)
def coords (b : Bool) (p : G L) : Labels → Ring L :=
  ![p.2.1,p.1-p.2.1,p.2.2,(if b then 1 else 0)-p.1-p.2.2]
def cell (u : Labels → Ring L) : G L := (u 0+u 1,u 0,u 2)

theorem coords_sum (b : Bool) (p : G L) : ∑ i, coords b p i = if b then 1 else 0 := by
  simp [coords,Fin.sum_univ_four]
theorem cell_coords (b : Bool) (p : G L) : cell (coords b p)=p := by
  rcases p with ⟨a,u,v⟩; simp [cell,coords]
theorem coords_cell (b : Bool) (u : Labels → Ring L) (h : ∑ i, u i=if b then 1 else 0) :
    coords b (cell u)=u := by
  rw [Fin.sum_univ_four] at h
  funext i
  fin_cases i <;> simp [coords,cell,←h] <;> abel

private def perm (σ : Equiv.Perm Labels) (b : Bool) (p : G L) := cell (coords b p ∘ σ.symm)
private theorem coords_perm (σ : Equiv.Perm Labels) (b : Bool) (p : G L) :
    coords b (perm σ b p)=coords b p ∘ σ.symm := by
  apply coords_cell
  exact (σ.symm.sum_comp (coords b p)).trans (coords_sum b p)

def action (σ : Equiv.Perm Labels) (b : Bool) : G L ≃ G L where
  toFun := perm σ b
  invFun := perm σ.symm b
  left_inv p := by
    unfold perm
    rw [show coords b (cell (coords b p ∘ σ.symm))=coords b p ∘ σ.symm from coords_perm σ b p]
    simpa [Function.comp_assoc] using cell_coords b p
  right_inv p := by
    change cell (coords b (perm σ.symm b p) ∘ σ.symm)=p
    rw [coords_perm]; simpa [Function.comp_assoc] using cell_coords b p

theorem step (p : G L) (j : Labels) : coords true (p+delta L j)=coords false p+Pi.single j 1 := by
  funext i
  fin_cases i <;> fin_cases j <;> simp [coords,delta,modCell,offset,Pi.single_apply] <;> abel

theorem perm_edge (σ : Equiv.Perm Labels) (p : G L) (j : Labels) :
    action σ true (p+delta L j)=action σ false p+delta L (σ j) := by
  have eq : coords true (perm σ true (p+delta L j))=coords true (perm σ false p+delta L (σ j)) := by
    rw [coords_perm,step,step,coords_perm]
    funext i
    by_cases h : i=σ j
    · subst i; simp [Pi.single_apply]
    · have ne : σ.symm i≠j := fun e => h ((σ.apply_symm_apply i).symm.trans (congrArg σ e))
      simp [Pi.single_apply,h,Ne.symm h,ne,Ne.symm ne]
  change perm σ true (p+delta L j)=perm σ false p+delta L (σ j)
  simpa only [cell_coords] using congrArg cell eq

def siteAction (σ : Equiv.Perm Labels) (t : G L) (b : Bool) : G L ≃ G L :=
  (action σ b).trans (Equiv.addRight t)
theorem site_edge (σ : Equiv.Perm Labels) (t p : G L) (j : Labels) :
    siteAction σ t true (p+delta L j)=siteAction σ t false p+delta L (σ j) := by
  simp [siteAction,perm_edge,add_right_comm]

variable {J : Type*}
def transformed (σ : Equiv.Perm Labels) (t : G L) (c : G L → Labels → J) (p : G L) (j : Labels) :=
  c (siteAction σ t false p) (σ j)

theorem partition (M : ℕ) (H : J → C(DiamondStars.Spin × DiamondStars.Spin,ℝ))
    (σ : Equiv.Perm Labels) (t : G L) (c : G L → Labels → J) :
    DiamondSeamComparison.Z M H (fun p j => p+delta L j) (transformed σ t c)=
      DiamondSeamComparison.Z M H (fun p j => p+delta L j) c := by
  let A := siteAction σ t false
  let B := siteAction σ t true
  let m := MeasurableEquiv.piCongrLeft (fun _ : G L => DiamondStars.Spin) B
  have law : MeasurePreserving m (DiamondSeamComparison.areaI (G L)) (DiamondSeamComparison.areaI (G L)) := measurePreserving_piCongrLeft (fun _ : G L => DiamondStars.area) B
  have pull (s : G L → DiamondStars.Spin) (x : G L) : m s (B x)=s x :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : G L => DiamondStars.Spin) B s x
  unfold DiamondSeamComparison.Z
  conv_rhs => rw [←law.integral_comp']
  apply MeasureTheory.integral_congr_ae
  apply MeasureTheory.ae_of_all
  intro s
  dsimp only
  rw [←A.prod_comp (fun x => DiamondSeamComparison.effective M H (fun p j => p+delta L j) c x (m s))]
  apply Finset.prod_congr rfl
  intro p _
  apply MeasureTheory.integral_congr_ae
  apply MeasureTheory.ae_of_all
  intro z
  unfold DiamondSeamComparison.localFactor
  conv_rhs => rw [←Equiv.prod_comp σ (fun j => DiamondSlabTransfer.pairWeight M H
    (c (A p) j) z (m s (A p+delta L j)))]
  have he (j : Labels) : A p+delta L (σ j)=B (p+delta L j) := (site_edge σ t p j).symm
  simp only [he,pull,transformed,A]

end
end AKLT.DiamondTorusPermutations
