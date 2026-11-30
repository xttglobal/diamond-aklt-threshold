/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondMagnetic
import AKLT.DiamondCollarPartition
import AKLT.DiamondRotation
import AKLT.DiamondSurfaceMoment

/-! The coherent outcome probability of a physical density matrix
in staggered sphere coordinates. Its restriction to a collared patch
has a pin factor on precisely the unsaturated sites. -/
namespace AKLT.DiamondOutcome
open MeasureTheory DiamondStars DiamondWalk DiamondState DiamondMagnetic DiamondSpinor DiamondFrame
open DiamondCollarPartition DiamondPhysicalCollar
noncomputable section
variable {V : Finset Site}

def reverse (b : Bool) (s : Spin) := if b then antipode s else s
def stagger (s : V → Spin) (x : V) := reverse x.val.2 (s x)
theorem reverse_continuous (b : Bool) : Continuous (reverse b) := by
  cases b
  · exact continuous_id
  · exact DiamondRotation.act_continuous (LinearIsometryEquiv.neg ℝ)
theorem stagger_continuous : Continuous (stagger (V := V)) :=
  continuous_pi fun x => (reverse_continuous _).comp (continuous_apply x)
theorem stagger_preserving : MeasurePreserving (stagger (V := V)) (areaV V) (areaV V) := by
  apply measurePreserving_pi
  intro x
  cases h : x.val.2
  · exact MeasurePreserving.id _
  · exact DiamondRotation.preserving (LinearIsometryEquiv.neg ℝ)
theorem substitute (F : (V → Spin) → ℝ) (h : Continuous F) :
    (∫ s, F (stagger s) ∂areaV V)=∫ s, F s ∂areaV V := by
  have H := integral_map stagger_preserving.aemeasurable h.aestronglyMeasurable
  simpa only [stagger_preserving.map_eq] using H.symm

def density {M : ℕ} (ω : State M) (V : Finset Site) (s : V → Spin) :=
  (ω.density V * povm (4*M) (stagger s)).trace.re
theorem density_continuous {M : ℕ} (ω : State M) (V : Finset Site) : Continuous (density ω V) := by
  have h (i j : Config M V) := (povm_continuous (4*M) i j).comp (stagger_continuous (V := V))
  unfold density
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,dotProduct]
  fun_prop
theorem density_nn {M : ℕ} (ω : State M) (s : V → Spin) : 0≤density ω V s :=
  DiamondMeasurement.trace_pos _ _ (ω.positive V) (povm_positive _ _)

theorem normalized {M : ℕ} (ω : State M) (V : Finset Site) : (∫ s, density ω V s ∂areaV V)=1 := by
  let f := fun s : V → Spin => (ω.density V * povm (4*M) s).trace
  have h : Continuous f := by
    have h := povm_continuous (V := V) (4*M)
    simp only [f,Matrix.trace,Matrix.diag,Matrix.mul_apply,dotProduct]; fun_prop
  change (∫ s, (f (stagger s)).re ∂areaV V)=1
  have cv : (∫ s, (f s).re ∂areaV V)=(∫ s, f s ∂areaV V).re :=
    integral_re (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [substitute (fun s => (f s).re) (Complex.continuous_re.comp h),cv]
  have first := DiamondMeasurement.first (areaV V) (povm (4*M)) (povm_continuous _)
    (fun _ => 1) continuous_const (ω.density V)
  simpa only [one_mul,product_identity,Matrix.mul_one,ω.normalized,Complex.one_re,f] using congrArg Complex.re first

def law {M : ℕ} (ω : State M) (V : Finset Site) : ProbabilityMeasure (V → Spin) :=
  ⟨(areaV V).withDensity (fun s => ENNReal.ofReal (density ω V s)),⟨by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((density_continuous ω V).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (ae_of_all _ (density_nn ω)),normalized,ENNReal.ofReal_one]⟩⟩
theorem integral_law {M : ℕ} (ω : State M) (F : (V → Spin) → ℝ) :
    (∫ s, F s ∂law ω V)=∫ s, density ω V s*F s ∂areaV V := by
  change (∫ s, F s ∂(areaV V).withDensity _) = _
  rw [integral_withDensity_eq_integral_toReal_smul ((density_continuous ω V).measurable.ennreal_ofReal)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp [ENNReal.toReal_ofReal (density_nn ω _),smul_eq_mul]

def measureSum (L : ℕ) (W : Finset Site) (h : cube L⊆W) (s : W → Spin) :=
  ∑ x : cube L, (s ⟨x.val,h x.property⟩).val 2

theorem aligned_symbol {M L : ℕ} (h : cube L⊆V) (s : V → Spin) :
    cubeSymbol M L h (stagger s)=((2*(L:ℝ)^3)⁻¹*(2*M+1))*measureSum L V h s := by
  rw [cubeSymbol,mul_assoc,measureSum]
  apply congrArg (fun z : ℝ => (2*(L:ℝ)^3)⁻¹*z)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  cases e : x.val.2 <;> simp [stagger,reverse,sign,antipode,e] <;> ring

theorem quantum_cube {M : ℕ} (ω : State M) (L : ℕ) (h : cube L⊆V) :
    (expect ω ((staggeredAverage M L)^2)).re ≤ ((2*(L:ℝ)^3)⁻¹*(2*M+1))^2 *
      ∫ s, measureSum L V h s^2 ∂law ω V := by
  have H := cube_second ω L h
  let F (s : V → Spin) := cubeSymbol M L h s^2*(ω.density V * povm (4*M) s).trace.re
  have hF : Continuous F := by
    have h := povm_continuous (V := V) (4*M)
    simp only [F,cubeSymbol,Matrix.trace,Matrix.diag,Matrix.mul_apply,dotProduct]; fun_prop
  change _ ≤ ∫ s, F s ∂areaV V at H
  rw [←substitute F hF] at H
  rw [integral_law,←integral_const_mul]
  refine H.trans_eq (integral_congr_ae (ae_of_all _ fun s => ?_))
  simp only [F,aligned_symbol,mul_pow,density]
  ring

private theorem trace_one (ω : State 1) (V : Finset Site) (s : V → Spin) :
    density ω V s = ((5:ℂ)^Fintype.card V *
      DiamondPatchLaw.diagonal (ω.density V) (fun p => frame (stagger s p.1) p.2)).re := by
  unfold density
  rw [trace_density]
  norm_num [DiamondPatchLaw.diagonal]

private theorem edge_staggered (L : ℕ) (s : patch L → Spin) (e : patch L × patch L)
    (he : e∈edges L) :
    kernel (direction (frame (stagger s e.1)) (frame_unit _))
      (antipode (direction (frame (stagger s e.2)) (frame_unit _)))=kernel (s e.1) (s e.2) := by
  classical
  obtain ⟨⟨q,i⟩,_,rfl⟩ := Finset.mem_image.mp he
  simp only [frame_dir]
  change kernel (s _) (antipode (antipode (s _)))=kernel (s _) (s _)
  congr 1
  apply Subtype.ext
  exact neg_neg _

private theorem rescale (n : ℕ) (f b : ℝ) :
    ((5:ℂ)^n*((f:ℂ)*(b:ℂ))).re=(5:ℝ)^n*b*f := by
  have h : (5:ℂ)^n * ((f:ℂ)*(b:ℂ)) = (((5:ℝ)^n*(f*b):ℝ):ℂ) := by push_cast; rfl
  rw [h,Complex.ofReal_re]
  ring

theorem factor (ω : State 1) (ff : FrustrationFree ω) (L : ℕ) :
    ∃ B : (pins L → Spin) → ℝ, (∀ p, 0≤B p) ∧ ∀ s : patch L → Spin,
      density ω (patch L) s=B (fun p => s ⟨p.val,pin_patch L p.property⟩) *
        ∏ e ∈ edges L, kernel (s e.1) (s e.2) := by
  classical
  obtain ⟨b,hb,eq⟩ := physical_boundary_weight ω ff (patch L) (edges L) (bonds L)
  let extra (s : pins L → Spin) := b (fun p => frame (reverse p.1.val.val.2
    (s ⟨p.1.val.val,residual_pin L p.1.val p.1.property⟩)) p.2)
  refine ⟨fun p => (5:ℝ)^Fintype.card (patch L)*extra p,fun p => mul_nonneg (by positivity) (hb _),?_⟩
  intro s
  let z (v : patch L) := frame (stagger s v)
  have he := eq z (fun v => frame_unit _)
  let q (p : pins L) := s ⟨p.val,pin_patch L p.property⟩
  let g := ∏ e ∈ edges L, kernel (s e.1) (s e.2)
  have hp := Finset.prod_congr rfl (edge_staggered L s)
  change (∏ e ∈ edges L, kernel (direction (z e.1) _) (antipode (direction (z e.2) _))) = g at hp
  rw [hp] at he
  change DiamondPatchLaw.diagonal (ω.density (patch L)) (fun p => z p.1 p.2) =
    (g:ℂ) * (extra q:ℂ) at he
  rw [trace_one]
  change ((5:ℂ)^Fintype.card (patch L)*DiamondPatchLaw.diagonal (ω.density (patch L))
    (fun p => z p.1 p.2)).re=_
  rw [he]
  exact rescale _ g (extra q)

end
end AKLT.DiamondOutcome
