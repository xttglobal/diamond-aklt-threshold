/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondSiteTensor

/-! Binary trace pair labels and the physical wiring of a regular
bipartite graph. A right endpoint transposes the two indices of each
qubit projector. Each slot sees the correct bond even across a seam. -/
namespace AKLT.DiamondWiring
open DiamondSiteTensor DiamondNetwork
noncomputable section

def position : (k : ℕ) → Fin k → Bool → Fin (2*k)
  | 0,i,_ => i.elim0
  | k+1,i,b => Fin.cases (if b then 1 else 0) (fun j => (position k j b).succ.succ) i

theorem position_bijective (k : ℕ) : Function.Bijective (fun p : Fin k × Bool => position k p.1 p.2) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,by simp [Nat.mul_comm]⟩
  induction k with
  | zero => intro z; exact z.elim0
  | succ k ih =>
    intro z
    refine Fin.cases ⟨(0,false),rfl⟩ (fun v => ?_) z
    refine Fin.cases ⟨(0,true),rfl⟩ (fun i => ?_) v
    obtain ⟨⟨j,b⟩,rfl⟩ := ih i
    exact ⟨(j.succ,b),rfl⟩

theorem repeated_position (k : ℕ) (b : Fin k → Bool) (i : Fin k) (t : Bool) :
    repeated k b (position k i t)=b i := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.cases (by cases t <;> rfl) (fun j => ?_) i
    exact ih (Fin.tail b) j

theorem labeled_network (n : ℕ) {δ r : ℝ} (hr : 1<r) (hd : r<Real.exp δ) :
    ∃ ε : ℝ, 0<ε ∧ ∀ {V D : Type} [Fintype V] [Fintype D] [DecidableEq D] (e : V × Slots n ≃ D × Bool)
    (T : V → (Slots n → Bool) → ℂ), (∀ v, dist (T v) (tensor n δ)<ε) →
    (∑ b : D → Bool, ∏ v, T v (fun j => b (e (v,j)).1)) ≠ 0 := by
  classical
  obtain ⟨ε,hε,good⟩ := uniform_network n hr hd
  refine ⟨ε,hε,?_⟩
  intro V D _ _ _ e T close
  let k := Fintype.card D
  let d := Fintype.equivFin D
  let p := Equiv.ofBijective _ (position_bijective k)
  let g := (p.symm.trans (d.symm.prodCongr (Equiv.refl Bool))).trans e.symm
  let h := d.arrowCongr (Equiv.refl Bool)
  have H := good g T close
  rw [← h.symm.sum_comp]
  convert H using 2
  rename_i b _
  apply Finset.prod_congr rfl
  intro v _
  congr 1
  funext j
  change b (d (e (v,j)).1) = repeated k b (position k (d (e (v,j)).1) (e (v,j)).2)
  exact (repeated_position ..).symm

variable {C : Type*} {n : ℕ}
abbrev BitWire (C : Type*) (n : ℕ) := (C × Fin n) × Bool
def physical (dest : Fin n → C ≃ C) : (C × Bool) × Slots n ≃ BitWire C n × Bool where
  toFun
    | ((x,false),.inl j) => (((x,j),false),false)
    | ((x,false),.inr j) => (((x,j),true),false)
    | ((x,true),.inl j) => ((((dest j).symm x,j),true),true)
    | ((x,true),.inr j) => ((((dest j).symm x,j),false),true)
  invFun
    | (((x,j),false),false) => ((x,false),.inl j)
    | (((x,j),true),false) => ((x,false),.inr j)
    | (((x,j),true),true) => ((dest j x,true),.inl j)
    | (((x,j),false),true) => ((dest j x,true),.inr j)
  left_inv := by rintro ⟨⟨x,b⟩,l⟩; cases b <;> cases l <;> simp
  right_inv := by rintro ⟨⟨⟨x,j⟩,b⟩,t⟩; cases b <;> cases t <;> simp

theorem gather [Fintype C] (dest : Fin n → C ≃ C) (P : C × Bool → Bool → Bool → ℂ)
    (b : BitWire C n → Bool) :
    (∏ v : C × Bool, ∏ j : Fin n, P v (b (physical dest (v,Sum.inl j)).1)
      (b (physical dest (v,Sum.inr j)).1)) =
    ∏ e : C × Fin n, P (e.1,false) (b (e,false)) (b (e,true)) *
      P (dest e.2 e.1,true) (b (e,true)) (b (e,false)) := by
  rw [Fintype.prod_prod_type,Fintype.prod_prod_type]
  simp only [Fintype.prod_bool,physical,Equiv.coe_fn_mk,Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun x j => P (x,true) _ _),
    Finset.prod_comm (f := fun x j => P (dest j x,true) _ _)]
  have H (j : Fin n) := (dest j).prod_comp (fun x => P (x,true)
    (b (((dest j).symm x,j),true)) (b (((dest j).symm x,j),false)))
  simp only [Equiv.symm_apply_apply] at H
  simp_rw [H]
  ring

end
end AKLT.DiamondWiring
