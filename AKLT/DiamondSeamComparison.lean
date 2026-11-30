/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondSiteDeletion
import AKLT.DiamondSlabTransfer

/-! Integrating the A spins first gives a uniformly positive local
potential on the B spins. Changing the destinations or labels at a set
of A sites changes the log partition by at most a constant per site. -/
namespace AKLT.DiamondSeamComparison
open MeasureTheory DiamondStars DiamondSlabTransfer
noncomputable section
variable {I J : Type*} [Fintype I]

def areaI (I : Type*) [Fintype I] := Measure.pi (fun _ : I => area)
instance : IsProbabilityMeasure (areaI I) := by unfold areaI; infer_instance

def localFactor (M : ℕ) (H : J → C(Spin × Spin,ℝ))
    (d : I → Fin 4 → I) (c : I → Fin 4 → J) (x : I) (s : I → Spin) (t : Spin) :=
  ∏ j, pairWeight M H (c x j) t (s (d x j))

def effective (M : ℕ) (H : J → C(Spin × Spin,ℝ)) (d : I → Fin 4 → I)
    (c : I → Fin 4 → J) (x : I) (s : I → Spin) := ∫ t, localFactor M H d c x s t ∂area

def Z (M : ℕ) (H : J → C(Spin × Spin,ℝ)) (d : I → Fin 4 → I) (c : I → Fin 4 → J) :=
  ∫ s, ∏ x, effective M H d c x s ∂areaI I

theorem continuous_factor (M : ℕ) (H : J → C(Spin × Spin,ℝ)) (d : I → Fin 4 → I)
    (c : I → Fin 4 → J) (x : I) :
    Continuous (fun q : (I → Spin) × Spin => localFactor M H d c x q.1 q.2) := by
  unfold localFactor pairWeight kernel
  fun_prop

theorem continuous_effective (M : ℕ) (H : J → C(Spin × Spin,ℝ)) (d : I → Fin 4 → I)
    (c : I → Fin 4 → J) (x : I) : Continuous (effective M H d c x) := by
  unfold effective
  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
    (μ := area) (continuous_factor M H d c x) isCompact_univ

set_option maxHeartbeats 1600000 in
theorem eliminate_A (M : ℕ) (H : J → C(Spin × Spin,ℝ)) (d : I → Fin 4 → I)
    (c : I → Fin 4 → J) :
    (∫ q : (I → Spin) × (I → Spin), ∏ x, localFactor M H d c x q.1 (q.2 x)
      ∂(areaI I).prod (areaI I))=Z M H d c := by
  have term (x : I) : Continuous (fun q : (I → Spin) × (I → Spin) => localFactor M H d c x q.1 (q.2 x)) := by
    unfold localFactor pairWeight kernel
    fun_prop
  have cont : Continuous (fun q : (I → Spin) × (I → Spin) => ∏ x, localFactor M H d c x q.1 (q.2 x)) :=
    continuous_finsetProd _ fun x _ => term x
  rw [integral_prod _ (cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply integral_congr_ae
  exact ae_of_all _ fun s => integral_fintype_prod_eq_prod (localFactor M H d c · s)

theorem relabel {K : Type*} [Fintype K] (e : K ≃ I) (M : ℕ) (H : J → C(Spin × Spin,ℝ))
    (d : I → Fin 4 → I) (c : I → Fin 4 → J) :
    Z M H d c=Z M H (fun x j => e.symm (d (e x) j)) (fun x => c (e x)) := by
  let m := MeasurableEquiv.piCongrLeft (fun _ : I => Spin) e
  have pull (s : K → Spin) (y : I) : m s y=s (e.symm y) := by
    obtain ⟨x,rfl⟩ := e.surjective y
    exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I => Spin) e s x).trans (congrArg s (e.symm_apply_apply x).symm)
  have mp : MeasurePreserving m (areaI K) (areaI I) := measurePreserving_piCongrLeft (fun _ : I => area) e
  unfold Z
  rw [←mp.integral_comp']
  apply integral_congr_ae
  apply ae_of_all
  intro s
  dsimp only
  rw [←e.prod_comp (fun x => effective M H d c x (m s))]
  simp only [effective,localFactor,pull]

/-- Flattening independent blocks of site spins preserves normalized product area. -/
theorem flatten (K I : Type*) [Fintype K] [Fintype I] :
    MeasurePreserving (MeasurableEquiv.curry K I Spin).symm
      (Measure.pi (fun _ : K => areaI I)) (areaI (K × I)) := by
  let e := (MeasurableEquiv.curry K I Spin).symm
  refine ⟨e.measurable,(Measure.pi_eq (fun s _ => ?_)).symm⟩
  have pre : e ⁻¹' Set.univ.pi s=Set.univ.pi (fun k : K => Set.univ.pi (fun i : I => s (k,i))) := by
    ext q
    simp [Set.mem_pi,e,Prod.forall,MeasurableEquiv.curry]
  rw [e.map_apply,pre,Measure.pi_pi,Fintype.prod_prod_type]
  simp only [areaI,Measure.pi_pi]

theorem blocks {K : Type*} [Fintype K] (M : ℕ) (H : J → C(Spin × Spin,ℝ))
    (d : K → I → Fin 4 → I) (c : K → I → Fin 4 → J) :
    Z M H (fun p : K × I => fun j => (p.1,d p.1 p.2 j)) (fun p => c p.1 p.2) =
      ∏ k, Z M H (d k) (c k) := by
  unfold Z
  rw [←(flatten K I).integral_comp']
  simp_rw [Fintype.prod_prod_type]
  exact integral_fintype_prod_eq_prod (fun k s => ∏ x, effective M H (d k) (c k) x s)

theorem effective_bounds (M : ℕ) (a b : ℝ) (ha : 0<a) (hb : a≤b) :
    ∃ lo hi : ℝ, 0<lo ∧ 0<hi ∧ ∀ {I : Type*} [Fintype I] (H : J → C(Spin × Spin,ℝ)), (∀ j q, a≤H j q ∧ H j q≤b) →
    ∀ (d : I → Fin 4 → I) (c : I → Fin 4 → J) (x : I) (s : I → Spin),
      lo≤effective M H d c x s ∧ effective M H d c x s≤hi := by
  obtain ⟨lo,hi,hl,hh,h⟩ := DiamondSiteDeletion.uniform_mass M a b ha hb
  refine ⟨lo,hi,hl,hh,?_⟩
  intro I _ H bound d c x s
  let f (j : Fin 4) : C(Spin,ℝ) := ⟨fun t => H (c x j) (t,s (d x j)),
    (H _).continuous.comp (continuous_id.prodMk continuous_const)⟩
  have he (j : Fin 4) (t : Spin) : kernel (s (d x j)) t = kernel t (s (d x j)) := by
    unfold kernel; rw [real_inner_comm]
  simpa only [DiamondSiteDeletion.localMass,effective,localFactor,pairWeight,he,f,ContinuousMap.coe_mk] using
    h 4 le_rfl (fun j => s (d x j)) f (fun j t => bound _ _)

private theorem product_le [DecidableEq I] (D : Finset I) {u v : I → ℝ} {k : ℝ} (hk : 0≤k)
    (hu : ∀ x, 0≤u x) (hv : ∀ x, 0≤v x) (inD : ∀ x∈D, u x≤k*v x)
    (out : ∀ x∉D, u x=v x) : (∏ x, u x) ≤ k^D.card * ∏ x, v x := by
  have h (x : I) : u x ≤ (if x∈D then k else 1)*v x := by
    by_cases hx : x∈D
    · simpa only [hx,if_true] using inD x hx
    · simp [hx,out x hx]
  have p := Finset.prod_le_prod (s := Finset.univ) (fun x _ => hu x) (fun x _ => h x)
  rw [Finset.prod_mul_distrib,Fintype.prod_ite_mem D (fun _ => k)] at p
  simpa only [Finset.prod_const] using p

/-- The estimate allows both the bond array and the torus identifications
to change at the seam, with a common set of B coordinates. -/
theorem log_comparison (M : ℕ) (a b : ℝ) (ha : 0<a) (hb : a≤b) :
    ∃ K : ℝ, 0≤K ∧ ∀ {I : Type*} [Fintype I] (H : J → C(Spin × Spin,ℝ)), (∀ j q, a≤H j q ∧ H j q≤b) →
    ∀ (d d' : I → Fin 4 → I) (c c' : I → Fin 4 → J) (D : Finset I),
    (∀ x∉D, d x=d' x ∧ c x=c' x) →
      |Real.log (Z M H d c)-Real.log (Z M H d' c')| ≤ D.card*K := by
  classical
  obtain ⟨lo,hi,hl,hh,bounds⟩ := effective_bounds (J := J) M a b ha hb
  let k := max 1 (hi/lo)
  have hk : 1≤k := le_max_left ..
  refine ⟨Real.log k,Real.log_nonneg hk,?_⟩
  intro I _ H hH d d' c c' D agree
  have int (g : (I → Spin) → ℝ) (h : Continuous g) : Integrable g (areaI I) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc (e : I → Fin 4 → I) (l : I → Fin 4 → J) :
      Continuous (fun s => ∏ x, effective M H e l x s) :=
    continuous_finsetProd _ fun x _ => continuous_effective ..
  have pos (e : I → Fin 4 → I) (l : I → Fin 4 → J) : 0<Z M H e l := by
    have h := integral_mono (μ := areaI I) (f := fun _ => lo^Fintype.card I)
      (int _ continuous_const) (int _ (hc e l)) (fun s => by
      simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun _ : I => lo)
        (fun _ _ => hl.le) (fun x _ => (bounds H hH e l x s).1))
    exact (pow_pos hl (Fintype.card I)).trans_le (by simpa only [Z,integral_const,probReal_univ,one_smul] using h)
  have one_way (e e' : I → Fin 4 → I) (l l' : I → Fin 4 → J)
      (eq : ∀ x∉D, e x=e' x ∧ l x=l' x) : Real.log (Z M H e l)-Real.log (Z M H e' l')≤D.card*Real.log k := by
    have hn := zero_lt_one.trans_le hk
    have raw : Z M H e l ≤ k^D.card*Z M H e' l' := by
      unfold Z
      rw [←integral_const_mul]
      apply integral_mono (int _ (hc e l)) (int _ (continuous_const.mul (hc e' l')))
      intro s
      apply product_le D hn.le (fun x => hl.le.trans (bounds H hH e l x s).1)
        (fun x => hl.le.trans (bounds H hH e' l' x s).1)
      · intro x _
        refine (bounds H hH e l x s).2.trans ?_
        have he := (div_le_iff₀ hl).mp (le_max_right 1 (hi/lo))
        exact he.trans (mul_le_mul_of_nonneg_left (bounds H hH e' l' x s).1 hn.le)
      · intro x hx
        simp only [effective,localFactor,(eq x hx).1,(eq x hx).2]
    have hlog := Real.log_le_log (pos e l) raw
    rw [Real.log_mul (pow_pos hn _).ne' (pos e' l').ne',Real.log_pow] at hlog
    linarith
  exact abs_le.mpr ⟨by linarith only [one_way d' d c' c (fun x h => ⟨(agree x h).1.symm,(agree x h).2.symm⟩)],
    one_way d d' c c' agree⟩

end
end AKLT.DiamondSeamComparison
