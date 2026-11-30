/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondState
import AKLT.ConstantGraphGround
import Mathlib.Analysis.Matrix.Order

/-! Restrictions of arbitrary spin-two frustration-free density matrices.
The columns of a square-root factor are physical vectors. Every
column contains the full retained bracket product, including when the
outside state is entangled. -/

noncomputable section
set_option maxRecDepth 4000
namespace AKLT.DiamondPatch
open Foundations.Spin DiamondWalk DiamondState Matrix
open scoped ComplexOrder MatrixOrder

def IsBond (x y : Site) : Prop := ∃ i : Fin 4, x.2 = false ∧ y = next x i

private theorem distinct {x y : Site} (h : IsBond x y) : x ≠ y := by
  rintro rfl
  obtain ⟨i,hx,e⟩ := h
  have := congrArg Prod.snd e
  simp [next, hx] at this

private theorem degree_bound {V : Finset Site} (E : Finset (V × V))
    (bonds : ∀ e ∈ E, IsBond e.1.val e.2.val) (x : V) :
    graphSpinDegree E x ≤ 4 := by
  classical
  let incident := E.filter fun e => e.1=x ∨ e.2=x
  have degree : graphSpinDegree E x = incident.card := by
    simp only [graphSpinDegree, Finset.sum_apply]
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro e he
    have hne := distinct (bonds e he)
    have hne' : e.1 ≠ e.2 := fun h => hne (congrArg Subtype.val h)
    by_cases h : e.1 = x
    · have h' : x ≠ e.2 := h ▸ hne'
      simp [edgeSpinDegree, h, h']
    · by_cases h' : e.2 = x
      · simp [edgeSpinDegree, h, Ne.symm h, h']
      · simp [edgeSpinDegree, h, Ne.symm h, h', Ne.symm h']
  rw [degree]
  let dir (e : incident) := (bonds e.val (Finset.mem_filter.mp e.property).1).choose
  have hd (e : incident) : e.val.1.val.2 = false ∧ e.val.2.val = next e.val.1.val (dir e) :=
    (bonds e.val (Finset.mem_filter.mp e.property).1).choose_spec
  have inj : Function.Injective dir := by
    intro a b hab
    have ha := hd a
    have hb := hd b
    have enda := (Finset.mem_filter.mp a.property).2
    have endb := (Finset.mem_filter.mp b.property).2
    have color (e : incident) : e.val.2.val.2 = true := by rw [(hd e).2]; simp [next,(hd e).1]
    have hf : a.val.1 = b.val.1 := by
      rcases enda with ha'|ha' <;> rcases endb with hb'|hb'
      · exact ha'.trans hb'.symm
      · have h := congrArg (fun v : V => v.val.2) (ha'.trans hb'.symm)
        simp [ha.1,color] at h
      · have h := congrArg (fun v : V => v.val.2) (ha'.trans hb'.symm)
        simp [hb.1,color] at h
      · apply Subtype.ext
        rw [← next_involution a.val.1.val (dir a), ← ha.2, hab, ha', ← hb', hb.2, next_involution]
    apply Subtype.ext
    exact Prod.ext hf (Subtype.ext (by rw [ha.2,hb.2,hf,hab]))
  simpa using Fintype.card_le_of_injective dir inj

private theorem forbidden_one (d : ℕ) : DiamondBond.forbidden d 1 = highestSpinProjection d d := by
  classical
  unfold DiamondBond.forbidden
  rw [Finset.sum_eq_single (0 : CGIndex d d)]
  · rfl
  · intro r hr h
    apply (h _).elim
    apply Fin.ext
    have hh := (Finset.mem_filter.mp hr).2
    change r.val = 0
    omega
  · simp

theorem density_ground_columns (ω : State 1) (hω : FrustrationFree ω) (V : Finset Site)
    (E : Finset (V × V)) (bonds : ∀ e ∈ E, IsBond e.1.val e.2.val) :
    ∃ T : Observable 1 V, ω.density V = T*T.conjTranspose ∧
      ∀ k : Config 1 V, ∃ q : ManySpinPolynomial (fun x => 4 - graphSpinDegree E x),
        (manyPolynomialModel (fun _ : V => 4)
          ((spinManyBasis (fun _ : V => 4)).equivFun.symm (fun s => T s k))).val =
          graphBracketProduct E * q.val := by
  classical
  have simple : ∀ e ∈ E, e.1 ≠ e.2 := fun e he h =>
    distinct (bonds e he) (congrArg Subtype.val h)
  have noReverse : ∀ e ∈ E, (e.2,e.1) ∉ E := by
    intro e he hr
    obtain ⟨i,ha,hb⟩ := bonds e he
    have hh := (bonds _ hr).choose_spec.1
    simp [hb,next,ha] at hh
  have degree : graphSpinDegree E + (fun x => 4-graphSpinDegree E x) = fun _ => 4 := by
    funext x
    simp only [Pi.add_apply]
    have := degree_bound E bonds x
    omega
  have hz : (ω.density V * hamiltonianMatrix 4 E).trace = 0 := by
    rw [hamiltonianMatrix, Matrix.mul_sum, Matrix.trace_sum]
    apply Finset.sum_eq_zero
    rintro ⟨⟨⟨p,b⟩,hu⟩,⟨y,hv⟩⟩ he
    obtain ⟨i,ha,hb⟩ := bonds _ he
    change b = false at ha
    subst b
    change y = next (p,false) i at hb
    subst y
    have h := hω p i V hu hv
    have hbond (u v : V) : bond 1 V u v = edgeMatrix 4 u v := by
      unfold bond
      rw [forbidden_one]
      rfl
    rw [expect, hbond] at h
    exact h
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (ω.positive V).nonneg
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hamiltonianMatrix_psd 4 E simple).nonneg
  change ω.density V = A.conjTranspose*A at hA
  change hamiltonianMatrix 4 E = B.conjTranspose*B at hB
  have hBA : B*A.conjTranspose = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm]
    simpa [hA,hB,Matrix.mul_assoc] using hz
  refine ⟨A.conjTranspose, by simpa using hA, fun k => ?_⟩
  apply hamiltonian_ground_has_full_graph_factor 4 (by decide) E _ degree simple noReverse
  let basis := spinManyBasis (fun _ : V => 4)
  let v := basis.equivFun.symm (fun s => A.conjTranspose s k)
  change hamiltonian 4 E v = 0
  apply basis.equivFun.injective
  rw [map_zero]
  funext s
  have hc := congrFun ((hamiltonian 4 E).toMatrix_mulVec_repr basis basis v) s
  rw [hamiltonian_toMatrix] at hc
  have hv (u) : basis.repr v u = A.conjTranspose u k :=
    congrFun (basis.equivFun.apply_symm_apply _) u
  simp only [Matrix.mulVec, dotProduct, hv] at hc
  have hmat : hamiltonianMatrix 4 E * A.conjTranspose = 0 := by rw [hB, Matrix.mul_assoc,hBA,Matrix.mul_zero]
  exact hc.symm.trans (congrFun (congrFun hmat s) k)

end AKLT.DiamondPatch
