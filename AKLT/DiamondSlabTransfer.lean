/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondCycleIntegral
import AKLT.DiamondSlabGeometry
import AKLT.DiamondStars

/-! On an adapted diamond torus, the interlevel factors are oriented
from A to B on both sides of a wall. Splitting each in-level factor
equally between its neighbouring slabs gives a cyclic transfer integral. -/
namespace AKLT.DiamondSlabTransfer
open MeasureTheory DiamondStars DiamondChessboard DiamondCycleCut DiamondCycleIntegral
noncomputable section
variable {J : Type*} {n : ℕ}
abbrev Cross (n : ℕ) := ZMod (n+1) × ZMod (n+1)
abbrev Level (n : ℕ) := Cross n × Bool → Spin
abbrev Array (n : ℕ) (J : Type*) := Vertex n → Cross n → Fin 4 → J
def advance (n : ℕ) : Vertex n ≃ Vertex n := Equiv.ofBijective successor (by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro x y he
  have e := congrArg Fin.val he
  apply Fin.ext
  simp only [successor] at e
  split_ifs at e <;> omega)
def previous (t : Vertex n) : Vertex n := (advance n).symm t
theorem successor_previous (t : Vertex n) : successor (previous t)=t ∧ previous (successor t)=t :=
  ⟨(advance n).apply_symm_apply t,(advance n).symm_apply_apply t⟩
def destR (t : Vertex n) (p : Cross n) : Cross n := (p.1+(t.val%2:ℕ),p.2)
def destK (p : Cross n) : Cross n := (p.1,p.2+1)
def pairWeight (M : ℕ) (H : J → C(Spin × Spin,ℝ)) (j : J) (a b : Spin) :=
  kernel a b ^ M * H j (a,b)

def wall (M : ℕ) (H : J → C(Spin × Spin,ℝ)) (c : Array n J) (t : Vertex n) (s : Level n) :=
  ∏ p, pairWeight M H (c t p 2) (s (p,false)) (s (destK p,true)) *
    pairWeight M H (c t p 3) (s (p,false)) (s (p,true))

def between (M : ℕ) (H : J → C(Spin × Spin,ℝ)) (c : Array n J) (t : Vertex n) (s u : Level n) :=
  ∏ p, pairWeight M H (c t p 0) (s (p,false)) (u (destR t p,true)) *
    pairWeight M H (c (successor t) p 1) (u (p,false)) (s (destR (successor t) p,true))

def physical (M : ℕ) (H : J → C(Spin × Spin,ℝ)) (c : Array n J) (s : Vertex n → Level n) :=
  ∏ t, wall M H c t (s t) * ∏ p,
    pairWeight M H (c t p 0) (s t (p,false)) (s (successor t) (destR t p,true)) *
    pairWeight M H (c t p 1) (s t (p,false)) (s (previous t) (destR t p,true))

private def slab (M : ℕ) (H : J → C(Spin × Spin,ℝ)) (c : Array n J) (t : Vertex n) (s u : Level n) :=
  between M H c t s u * (Real.sqrt (wall M H c t s)*Real.sqrt (wall M H c (successor t) u))

def transfer (M : ℕ) (H : J → C(Spin × Spin,ℝ)) (c : Array n J) (t : Vertex n) :
    C(Level n × Level n,ℝ) where
  toFun q := if t.val%2=0 then slab M H c t q.1 q.2 else slab M H c t q.2 q.1
  continuous_toFun := by
    by_cases h : t.val%2=0 <;> simp only [h,if_true,if_false,slab,wall,between,pairWeight,kernel] <;> fun_prop

private theorem pair_nonneg (M : ℕ) (H : J → C(Spin × Spin,ℝ)) (hn : ∀ j q, 0≤H j q) (j a b) :
    0≤pairWeight M H j a b := mul_nonneg (pow_nonneg (kernel_nonneg ..) _) (hn ..)

private theorem wall_nonneg (M : ℕ) (H : J → C(Spin × Spin,ℝ)) (hn : ∀ j q, 0≤H j q)
    (c : Array n J) (t s) : 0≤wall M H c t s :=
  Finset.prod_nonneg fun p _ => mul_nonneg (pair_nonneg M H hn ..) (pair_nonneg M H hn ..)

theorem physical_integrand (M : ℕ) (H : J → C(Spin × Spin,ℝ)) (hn : ∀ j q, 0≤H j q)
    (c : Array n J) (s : Vertex n → Level n) :
    integrand (transfer M H c) id s = physical M H c s := by
  let w (t : Vertex n) := wall M H c t (s t)
  let a (t : Vertex n) := ∏ p, pairWeight M H (c t p 0)
    (s t (p,false)) (s (successor t) (destR t p,true))
  let b (t : Vertex n) := ∏ p, pairWeight M H (c t p 1)
    (s t (p,false)) (s (previous t) (destR t p,true))
  have edge (t : Vertex n) :
      readEdge (transfer M H c) t t.val (s t) (s (successor t)) =
        (a t*b (successor t))*(Real.sqrt (w t)*Real.sqrt (w (successor t))) := by
    by_cases e : t.val%2=0 <;> simp [readEdge,transfer,e,slab,between,a,b,w,Finset.prod_mul_distrib,
      (successor_previous t).2]
  have perm (f : Vertex n → ℝ) : (∏ t, f (successor t))=∏ t, f t := (advance n).prod_comp f
  have sqrts : (∏ t, Real.sqrt (w t))*(∏ t, Real.sqrt (w t))=∏ t, w t := by
    rw [←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun t _ => Real.mul_self_sqrt (wall_nonneg M H hn c t _)
  simp only [integrand,id_eq,edge,Finset.prod_mul_distrib,perm,sqrts]
  unfold physical
  simp only [Finset.prod_mul_distrib]
  rw [show (∏ t, Real.sqrt (w (successor t))) = ∏ t, Real.sqrt (w t) from
    (advance n).prod_comp (fun t => Real.sqrt (w t)),sqrts]
  change ((∏ t, a t)*(∏ t, b t))*(∏ t, w t) = (∏ t, w t)*((∏ t, a t)*(∏ t, b t))
  exact mul_comm ..

def levelLaw (n : ℕ) := Measure.pi (fun _ : Cross n × Bool => area)
instance (n : ℕ) : IsProbabilityMeasure (levelLaw n) := by unfold levelLaw; infer_instance
instance (n : ℕ) : (levelLaw n).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure _
def partition (M : ℕ) (H : J → C(Spin × Spin,ℝ)) (c : Array n J) :=
  ∫ s, physical M H c s ∂Measure.pi (fun _ : Vertex n => levelLaw n)

theorem dissemination (M : ℕ) (H : J → C(Spin × Spin,ℝ)) (hp : ∀ j q, 0<H j q)
    (c : Array n J) :
    partition M H c ^ (2*(n+1)) ≤ ∏ t : Vertex n,
      Z (levelLaw n) (transfer M H c) (fun _ : Vertex n => t) := by
  let T := transfer M H c
  have hT (a : Vertex n) (q : Level n × Level n) : 0≤T a q := by
    unfold T transfer slab between
    split <;> exact mul_nonneg (Finset.prod_nonneg fun p _ => mul_nonneg
      (pair_nonneg M H (fun j z => (hp j z).le) ..) (pair_nonneg M H (fun j z => (hp j z).le) ..))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have pos (a : Vertex n) : 0<Z (levelLaw n) T (fun _ : Vertex n => a) := by
    let z : Spin := Classical.choice (NormedSpace.sphere_nonempty_rclike (𝕜 := ℝ) (E := Space)
      (by norm_num : (0:ℝ)≤1))
    have hk : kernel z z=1 := by
      simp [kernel,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp z.property]
    let f := integrand T (fun _ : Vertex n => a)
    have hc : Continuous f := by
      apply continuous_finsetProd _
      intro t _
      by_cases e : t.val%2=0 <;> simp only [readEdge,e,if_true,if_false] <;> fun_prop
    let μ := Measure.pi (fun _ : Vertex n => levelLaw n)
    letI : μ.IsOpenPosMeasure := Measure.pi.isOpenPosMeasure _
    apply integral_pos_of_integrable_nonneg_nonzero hc
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    · intro s
      apply Finset.prod_nonneg
      intro t _
      unfold readEdge
      split <;> apply hT
    · change f (fun _ _ => z) ≠ 0
      apply ne_of_gt
      apply Finset.prod_pos
      intro t _
      unfold readEdge T transfer
      split <;> dsimp only [ContinuousMap.coe_mk] <;> split <;>
        simp only [slab,between,wall,pairWeight,hk,one_pow,one_mul] <;>
        repeat' first | apply mul_pos | apply Finset.prod_pos; intro _ _ | apply Real.sqrt_pos.2
      all_goals apply hp
  have h := chessboard (levelLaw n) T hT pos (id : Vertex n → Vertex n)
  simpa only [id_eq,T,Z,physical_integrand M H (fun j z => (hp j z).le),partition] using h

end
end AKLT.DiamondSlabTransfer
