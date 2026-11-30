/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondTorusNetwork
import AKLT.DiamondSource
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! A single complex disk for all bounded source arrays on all ordinary
diamond tori at a fixed strictly positive field. -/
namespace AKLT.DiamondComplexSource
open MeasureTheory DiamondStars DiamondTorusNetwork Filter
open scoped Topology
noncomputable section

abbrev Profile := Fin 4 → Set.Icc (-1:ℝ) 1
abbrev Params := Profile × Spin

def ratio (δ : ℝ) (i : Fin 3) (j : Fin 4) (q : ℂ × Params) : ℂ :=
  let k := Real.tanh δ
  let b := q.1*(q.2.1 j).val
  let s := q.2.2
  1+(Complex.cosh b-1)*(DiamondSource.accel k i s / DiamondSource.base k s : ℝ)+
    Complex.sinh b*(DiamondSource.slope k i s / DiamondSource.base k s : ℝ)

def weight (M : ℕ) (δ : ℝ) (i : Fin 3) (q : ℂ × Params) : ℂ :=
  biased M δ q.2.2 * Complex.exp (-((4*M+2:ℕ):ℂ)/4 * ∑ j, Complex.log (ratio δ i j q))

theorem ratio_zero (δ : ℝ) (i : Fin 3) (j : Fin 4) (p : Params) : ratio δ i j (0,p)=1 := by
  simp [ratio]
theorem weight_zero (M : ℕ) (δ : ℝ) (i : Fin 3) (p : Params) : weight M δ i (0,p)=biased M δ p.2 := by
  simp [weight,ratio_zero]

theorem ratio_continuous (δ : ℝ) (i : Fin 3) (j : Fin 4) : Continuous (ratio δ i j) := by
  have hn (s : Spin) : DiamondSource.base (Real.tanh δ) s≠0 := by
    have hp := (DiamondSource.normalized_denominator δ s) ▸ DiamondGibbs.denominator_pos δ s
    exact (pos_of_mul_pos_right hp (Real.cosh_pos δ).le).ne'
  have hb : Continuous (fun s : Spin => DiamondSource.base (Real.tanh δ) s) := by
    unfold DiamondSource.base; fun_prop
  have hv : Continuous (fun s : Spin => DiamondSource.slope (Real.tanh δ) i s) := by
    unfold DiamondSource.slope; fun_prop
  have ha : Continuous (fun s : Spin => DiamondSource.accel (Real.tanh δ) i s) := by
    unfold DiamondSource.accel; fun_prop
  have h₁ := (ha.div hb hn).comp (continuous_snd.comp continuous_snd : Continuous (fun q : ℂ × Params => q.2.2))
  have h₂ := (hv.div hb hn).comp (continuous_snd.comp continuous_snd : Continuous (fun q : ℂ × Params => q.2.2))
  have arg : Continuous (fun q : ℂ × Params => q.1*((q.2.1 j).val:ℂ)) := by fun_prop
  exact (continuous_const.add (((Complex.continuous_cosh.comp arg).sub continuous_const).mul
    (Complex.continuous_ofReal.comp h₁))).add ((Complex.continuous_sinh.comp arg).mul
    (Complex.continuous_ofReal.comp h₂))

theorem weight_continuousAt (M : ℕ) (δ : ℝ) (i : Fin 3) (q : ℂ × Params)
    (h : ∀ j, ratio δ i j q ∈ Complex.slitPlane) : ContinuousAt (weight M δ i) q := by
  have hj (j : Fin 4) := (ratio_continuous δ i j).continuousAt.clog (h j)
  have hb := (biased M δ).continuous.comp (continuous_snd.comp continuous_snd :
    Continuous (fun p : ℂ × Params => p.2.2))
  unfold weight
  fun_prop

private theorem disk {K : Type*} [TopologicalSpace K] [CompactSpace K] (U : Set (ℂ × K))
    (h : ∀ p, U ∈ 𝓝 ((0:ℂ),p)) : ∃ r : ℝ, 0<r ∧ ∀ z ∈ Metric.ball (0:ℂ) r, ∀ p : K, (z,p)∈U := by
  have inc : ({0} : Set ℂ) ×ˢ (Set.univ : Set K) ⊆ interior U := by
    rintro ⟨z,p⟩ ⟨(rfl : z=0),_⟩
    exact mem_interior_iff_mem_nhds.mpr (h p)
  obtain ⟨a,b,ha,_,h0,hall,hab⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior inc
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (ha.mem_nhds (Set.singleton_subset_iff.mp h0))
  exact ⟨r,hr,fun _ hz p => interior_subset (hab ⟨hr' hz,hall (Set.mem_univ p)⟩)⟩

theorem uniform_disk (M : ℕ) {δ : ℝ} (hδ : 0<δ) (i : Fin 3) :
    ∃ r : ℝ, 0<r ∧ ∀ z ∈ Metric.ball (0:ℂ) r,
      (∀ p : Params, ∀ j, ratio δ i j (z,p)∈Complex.slitPlane) ∧
      ∀ L : ℕ, ∀ a : DiamondTorusLaw.Site L → Profile,
        (∫ s : DiamondTorusLaw.Site L → Spin, (∏ v, weight M δ i (z,a v,s v)) *
          ∏ p : DiamondTorusLaw.Cell L, ∏ j : Fin 4, (kernel (s (p,false))
            (s (p+DiamondTorusLaw.modCell L (DiamondWalk.offset j),true)) : ℂ)^M ∂DiamondTorusLaw.base L) ≠ 0 := by
  obtain ⟨η,hη,hn⟩ := uniform M hδ
  let U := {q : ℂ × Params | (∀ j, ratio δ i j q∈Complex.slitPlane) ∧
    dist (weight M δ i q) (biased M δ q.2.2) < η}
  have hU (p : Params) : U ∈ 𝓝 ((0:ℂ),p) := by
    have rat (j : Fin 4) : ratio δ i j (0,p)∈Complex.slitPlane := by rw [ratio_zero]; exact Complex.one_mem_slitPlane
    have ev := eventually_all.mpr (fun j => (ratio_continuous δ i j).continuousAt
      (Complex.isOpen_slitPlane.mem_nhds (rat j)))
    have con := (weight_continuousAt M δ i (0,p) rat).dist (((biased M δ).continuous.comp
      (continuous_snd.comp continuous_snd : Continuous (fun q : ℂ × Params => q.2.2))).continuousAt)
    exact ev.and (con.eventually_lt continuousAt_const (by simpa only [weight_zero,Function.comp_apply,dist_self] using hη))
  obtain ⟨r,hr,hd⟩ := disk U hU
  refine ⟨r,hr,fun z hz => ⟨fun p => (hd z hz p).1,?_⟩⟩
  intro L a
  have hc (v : DiamondTorusLaw.Site L) : Continuous (fun s : Spin => weight M δ i (z,a v,s)) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have lift : Continuous (fun s : Spin => (z,a v,s)) := by fun_prop
    exact (weight_continuousAt M δ i _ (hd z hz (a v,s)).1).comp (f := fun s : Spin => (z,a v,s)) lift.continuousAt
  exact hn L (fun v => ⟨_,hc v⟩) (fun v => (ContinuousMap.dist_lt_iff hη).mpr fun s => (hd z hz (a v,s)).2)

end
end AKLT.DiamondComplexSource
