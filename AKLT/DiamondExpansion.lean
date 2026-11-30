/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondSphereMoments
import Mathlib.MeasureTheory.Integral.Pi

/-! Expansion of the spin-two reference integral, allowing a
continuous insertion at every site. A bond is absent or selects one of
three coordinate colours. The result is a finite sum of products of
one-site spherical integrals. -/
namespace AKLT.DiamondExpansion
open MeasureTheory DiamondStars
open scoped InnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

abbrev Color := Option (Fin 3)
def leg : Color → Spin → ℝ
  | none,_ => 1
  | some i,s => s.val i

private theorem leg_continuous (c : Color) : Continuous (leg c) := by
  cases c <;> unfold leg <;> fun_prop

private theorem split_edge (s t : Spin) :
    1 + inner ℝ s.val t.val = ∑ c : Color, leg c s * leg c t := by
  simp [Fintype.sum_option, leg, PiLp.inner_apply, Real.inner_apply, mul_comm]

def atSite (c : Color) (u v : V) (s : Spin) : ℝ := if v = u then leg c s else 1

private theorem gather_leg (c : Color) (u : V) (s : V → Spin) :
    ∏ v, atSite c u v (s v) = leg c (s u) := by
  simp [atSite]

def siteTerm (ends : E → V × V) (marks : V → C(Spin, ℝ)) (c : E → Color)
    (v : V) (t : Spin) : ℝ :=
  marks v t * ∏ e, atSite (c e) (ends e).1 v t * atSite (c e) (ends e).2 v t

private theorem site_continuous (ends : E → V × V) (marks : V → C(Spin, ℝ))
    (c : E → Color) (v : V) : Continuous (siteTerm ends marks c v) := by
  have h (k : Color) (u : V) : Continuous (atSite k u v) := by
    change Continuous (fun t => if v = u then leg k t else 1)
    by_cases hv : v = u
    · simpa [atSite,hv] using leg_continuous k
    · simp [atSite,hv,continuous_const]
  exact (marks v).continuous.mul (continuous_finsetProd _ fun e _ => (h _ _).mul (h _ _))

private theorem gather_sites (ends : E → V × V) (marks : V → C(Spin, ℝ))
    (c : E → Color) (s : V → Spin) :
    ∏ v, siteTerm ends marks c v (s v) =
    (∏ v, marks v (s v)) * ∏ e, leg (c e) (s (ends e).1) * leg (c e) (s (ends e).2) := by
  simp only [siteTerm, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset E)),
      Finset.prod_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset E))]
  simp only [gather_leg]

/-- Exact finite expansion with any incidence map. Every bond label occurs
once in the colour assignment, including when the graph is periodic. -/
theorem reference_integral (ends : E → V × V) (marks : V → C(Spin, ℝ)) :
    (∫ s : V → Spin, (∏ v, marks v (s v)) *
      ∏ e, (1 + inner ℝ (s (ends e).1).val (s (ends e).2).val)
        ∂Measure.pi (fun _ : V => area)) =
    ∑ c : E → Color, ∏ v, ∫ t, siteTerm ends marks c v t ∂area := by
  have he (s : V → Spin) :
      (∏ v, marks v (s v)) * ∏ e, (1 + inner ℝ (s (ends e).1).val (s (ends e).2).val) =
      ∑ c : E → Color, ∏ v, siteTerm ends marks c v (s v) := by
    simp_rw [split_edge, Fintype.prod_sum, Finset.mul_sum, gather_sites]
  simp_rw [he]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun c _ => integral_fintype_prod_eq_prod (siteTerm ends marks c)
  · intro c _
    have hc : Continuous (fun s : V → Spin => ∏ v, siteTerm ends marks c v (s v)) :=
      continuous_finsetProd _ fun v _ => (site_continuous ends marks c v).comp (continuous_apply v)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

open DiamondSphereMoments

/-- A list distinguishes repeated insertions of the same colour. -/
def monomial (l : List (Fin 3)) (s : Spin) : ℝ := (l.map (fun i => s.val i)).prod

theorem monomial_continuous (l : List (Fin 3)) : Continuous (monomial l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih =>
    change Continuous (fun s : Spin => s.val i * monomial l s)
    exact (by fun_prop : Continuous (fun s : Spin => s.val i)).mul ih

private theorem monomial_append (l k : List (Fin 3)) (s : Spin) :
    monomial (l ++ k) s = monomial l s * monomial k s := by simp [monomial]

private def incident (c : Color) (u v : V) : List (Fin 3) := if v=u then c.toList else []

private theorem incident_leg (c : Color) (u v : V) (s : Spin) :
    monomial (incident c u v) s = atSite c u v s := by
  cases c <;> by_cases h : v=u <;> simp [incident, monomial, atSite, leg, h]

def slots (ends : E → V × V) (marks : V → List (Fin 3)) (c : E → Color) (v : V) :
    List (Fin 3) := marks v ++ Finset.univ.toList.flatMap
      (fun e => incident (c e) (ends e).1 v ++ incident (c e) (ends e).2 v)

private theorem eval_slots (ends : E → V × V) (marks : V → List (Fin 3))
    (c : E → Color) (v : V) (s : Spin) :
    monomial (slots ends marks c v) s =
    siteTerm ends (fun v => ⟨monomial (marks v), monomial_continuous _⟩) c v s := by
  let entries (e : E) := incident (c e) (ends e).1 v ++ incident (c e) (ends e).2 v
  have he (L : List E) : monomial (L.flatMap entries) s =
      (L.map (fun e => atSite (c e) (ends e).1 v s * atSite (c e) (ends e).2 v s)).prod := by
    induction L with
    | nil => rfl
    | cons e L ih => simp [List.flatMap_cons, entries, monomial_append, incident_leg, ih, mul_assoc]
  rw [slots, monomial_append]
  change monomial (marks v) s * monomial (Finset.univ.toList.flatMap entries) s = _
  rw [he, Finset.prod_map_toList]
  rfl

/-- Finite colour contractions with the correct spherical denominators. -/
def wick (l : List (Fin 3)) : ℝ :=
  if h : l.length % 2 = 0 then
    let r := l.length / 2
    let c (i : Fin (2*r)) := l.get ⟨i.val, by dsimp [r] at i; omega⟩
    (∑ p : Pairing r, pairingWeight r c p) / ∏ j ∈ Finset.range r, (2*(j:ℝ)+3)
  else 0

theorem integral_monomial (l : List (Fin 3)) :
    ∫ s, monomial l s ∂area = wick l := by
  have prod (s : Spin) : monomial l s = ∏ i : Fin l.length, s.val (l.get i) := by
    rw [← Fin.prod_ofFn]
    simp [monomial, ← List.map_ofFn, Function.comp_def, List.ofFn_getElem_eq_map]
  simp_rw [prod]
  by_cases h : l.length % 2 = 0
  · let r := l.length / 2
    have e : 2*r = l.length := by dsimp [r]; omega
    let bij := finCongr e
    have eq (s : Spin) := bij.prod_comp (fun i : Fin l.length => s.val (l.get i))
    simp_rw [← eq]
    exact (sphere_moment_even r (fun i => l.get (bij i))).trans (by simp [wick,h,r,bij,finCongr])
  · rw [sphere_moment_odd l.get (by exact Nat.odd_iff.mpr (by omega))]
    simp [wick,h]

/-- A monomially marked finite-volume integral evaluated entirely as
finite sums of labelled spherical matchings, one for each site. -/
theorem diagram_expansion (ends : E → V × V) (marks : V → List (Fin 3)) :
    (∫ s : V → Spin, (∏ v, monomial (marks v) (s v)) *
      ∏ e, (1 + inner ℝ (s (ends e).1).val (s (ends e).2).val)
        ∂Measure.pi (fun _ : V => area)) =
    ∑ c : E → Color, ∏ v, wick (slots ends marks c v) := by
  let m (v : V) : C(Spin,ℝ) := ⟨monomial (marks v), monomial_continuous _⟩
  change (∫ s : V → Spin, (∏ v, m v (s v)) * _ ∂_) = _
  rw [reference_integral ends m]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.prod_congr rfl
  intro v _
  exact (integral_congr_ae (Filter.Eventually.of_forall fun s =>
    (eval_slots ends marks c v s).symm)).trans (integral_monomial _)

theorem wick_nonneg (l : List (Fin 3)) : 0 ≤ wick l := by
  unfold wick
  split
  · apply div_nonneg
    · apply Finset.sum_nonneg
      intro p _
      rw [pairingWeight_eq_product]
      apply Finset.prod_nonneg
      intro i _
      split <;> norm_num
    · exact Finset.prod_nonneg fun _ _ => by positivity
  · exact le_rfl

private theorem monomial_abs (l : List (Fin 3)) (s : Spin) : |monomial l s| ≤ 1 := by
  induction l with
  | nil => simp [monomial]
  | cons i l ih =>
    change |s.val i * monomial l s| ≤ 1
    rw [abs_mul]
    have hc := PiLp.norm_apply_le s.val i
    rw [mem_sphere_zero_iff_norm.mp s.property,Real.norm_eq_abs] at hc
    exact mul_le_one₀ hc (abs_nonneg _) ih

def sumDiagrams (ends : E → V × V) (marks : V → List (Fin 3)) :=
  ∑ c : E → Color, ∏ v, wick (slots ends marks c v)

/-- After deleting prescribed strands, the sum of all unrestricted residual
diagrams at fixed retained colours is bounded by the unmarked partition sum. -/
theorem residual_le_partition (ends : E → V × V) (marks : V → List (Fin 3)) :
    0 ≤ sumDiagrams ends marks ∧ sumDiagrams ends marks ≤ sumDiagrams ends (fun _ => []) := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => wick_nonneg _
  unfold sumDiagrams
  rw [← diagram_expansion, ← diagram_expansion]
  let W (s : V → Spin) := ∏ e, (1+inner ℝ (s (ends e).1).val (s (ends e).2).val)
  have wc : Continuous W := by unfold W; fun_prop
  have mc : Continuous (fun s : V → Spin => ∏ v, monomial (marks v) (s v)) :=
    continuous_finsetProd _ fun v _ => (monomial_continuous _).comp (continuous_apply v)
  simp only [show ∀ s, monomial [] s = 1 from fun _ => rfl, Finset.prod_const_one,one_mul]
  apply integral_mono ((mc.mul wc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (wc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro s
  have hw : 0 ≤ W s := Finset.prod_nonneg fun e _ => by
    have := kernel_nonneg (s (ends e).1) (s (ends e).2)
    unfold kernel at this
    linarith
  have hm : |∏ v, monomial (marks v) (s v)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => monomial_abs ..)
  exact mul_le_of_le_one_left hw ((le_abs_self _).trans hm)

end
end AKLT.DiamondExpansion
