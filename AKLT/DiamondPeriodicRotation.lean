/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondClassicalSymmetry
import AKLT.DiamondQuantumTomography
import AKLT.DiamondSpinTwoCube
import Foundations.Spin.Representation.FiniteTensorSplit

/-! Orthogonal invariance of the coherent outcome law gives invariance
of the physical expectations for the many-body SU(2) action. -/
namespace AKLT.DiamondPeriodicRotation
open MeasureTheory DiamondStars DiamondMagnetic DiamondState DiamondWalk DiamondAxes DiamondOutcome
open DiamondCovariance DiamondSpinor DiamondQuantumTomography DiamondPatchLaw Foundations.Spin Matrix
open scoped ComplexOrder
noncomputable section

theorem density_invariant {M : ℕ} (ω : State M) (V : Finset Site) (U : Space ≃ₗᵢ[ℝ] Space)
    (pres : MeasurePreserving (rotate (V := ↥V) U) (law ω V) (law ω V)) :
    ∀ s, density ω V (rotate U s)=density ω V s := by
  let μ := areaV V
  letI : μ.IsOpenPosMeasure := Measure.pi.isOpenPosMeasure _
  let d := density ω V
  let r := rotate (V := ↥V) U
  have hd : Continuous d := density_continuous ω V
  have hr : Continuous (d ∘ r) := hd.comp (rotate_continuous U)
  have int {f : (V → Spin) → ℝ} (h : Continuous f) : Integrable f μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mixed := integral_map pres.aemeasurable hd.aestronglyMeasurable
  rw [pres.map_eq,integral_law,integral_law] at mixed
  change (∫ s, d s*d s ∂μ) = ∫ s, d s*d (r s) ∂μ at mixed
  have ar : MeasurePreserving r μ μ := rotate_preserving U
  have diag := integral_map ar.aemeasurable (hd.pow 2).aestronglyMeasurable
  rw [ar.map_eq] at diag
  change (∫ s, d s^2 ∂μ)=∫ s, (d (r s))^2 ∂μ at diag
  let F (s : V → Spin) := (d (r s)-d s)^2
  have hF : Continuous F := (hr.sub hd).pow 2
  have eq (s : V → Spin) : F s=d (r s)^2+d s^2-2*(d s*d (r s)) := by dsimp [F]; ring
  have hz : (∫ s, F s ∂μ)=0 := by
    simp_rw [eq]
    have h₁ : Integrable (fun s => d (r s)^2) μ := int (hr.pow 2)
    have h₂ : Integrable (fun s => d s^2) μ := int (hd.pow 2)
    have h₃ : Integrable (fun s => 2*(d s*d (r s))) μ := int (continuous_const.mul (hd.mul hr))
    rw [integral_sub (f := fun s => d (r s)^2+d s^2) (g := fun s => 2*(d s*d (r s))) (h₁.add h₂) h₃,
      integral_add h₁ h₂,integral_const_mul,←diag,←mixed]
    simp only [←sq]
    ring
  intro s
  by_contra hn
  have hp := integral_pos_of_integrable_nonneg_nonzero hF (int hF) (fun _ => sq_nonneg _)
    (x := s) (pow_ne_zero 2 (sub_ne_zero.mpr hn))
  linarith

private theorem trace_real {I : Type*} [Fintype I] (R P : Matrix I I ℂ)
    (hR : R.IsHermitian) (hP : P.IsHermitian) : ((R*P).trace.re:ℂ)=(R*P).trace := by
  have eq : star (R*P).trace=(R*P).trace := by
    rw [←Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hP.eq,hR.eq,Matrix.trace_mul_comm]
  exact Complex.ext rfl (by
    have im := congrArg Complex.im eq
    simp [RCLike.star_def] at im ⊢
    linarith)

theorem rotation (ω : State 1) (ff : FrustrationFree ω) (H : AddSubgroup Cell) [H.FiniteIndex]
    (periodic : ∀ t∈H, TranslationInvariantAt ω t) : RotationInvariant ω := by
  intro V g A
  let d (_ : V) := 4
  let T := LinearMap.toMatrix (spinManyBasis d) (spinManyBasis d) (spinManyRep d g)
  let R := ω.density V
  obtain ⟨U,hU⟩ := exists_rotation g
  have invariant := density_invariant ω V U (DiamondClassicalSymmetry.preserving ω ff H periodic V U)
  have raw (s : V → Spin) : (R*povm 4 (rotate U s)).trace=(R*povm 4 s).trace := by
    have self (t : V → Spin) : stagger (stagger t)=t := by
      funext x; cases h : x.val.2 <;> simp [stagger,reverse,h,antipode]
    have comm : stagger (rotate U (stagger s))=rotate U s := by
      funext x
      cases hb : x.val.2 <;> apply Subtype.ext <;>
        simp [stagger,rotate,reverse,DiamondRotation.act,antipode,hb]
    have hh := invariant (stagger s)
    unfold density at hh
    rw [comm,self] at hh
    exact (trace_real _ _ (ω.positive V).isHermitian (povm_positive ..).isHermitian).symm.trans
      ((congrArg Complex.ofReal hh).trans (trace_real _ _ (ω.positive V).isHermitian (povm_positive ..).isHermitian))
  have eq : T*R*T.conjTranspose=R := by
    apply separates
    intro u hu
    let z (x : V) := turn g (u x)
    have hz (x : V) : mass (z x)=1 := (unitary_mass g (u x)).trans (hu x)
    have dir : rotate U (fun x => direction (u x) (hu x))=fun x => direction (z x) (hz x) :=
      funext fun x => Subtype.ext (hU (u x) (hu x))
    have tr := raw (fun x => direction (u x) (hu x))
    rw [dir,unit_trace,unit_trace] at tr
    have e := mul_left_cancel₀ (by positivity : (4+1:ℂ)^Fintype.card V ≠ 0) tr
    change quadratic (row d (fun p => u p.1 p.2)) (T*R*T.conjTranspose)=_
    rw [←transformed]
    exact (congrArg (fun v => quadratic v R) (row_action d g u)).trans e
  let b := spinManyOrthonormalBasis d
  let f := spinManyIsometry d g
  let e := LinearIsometryEquiv.ofSurjective f (LinearMap.injective_iff_surjective.mp f.injective)
  have unit : T.conjTranspose*T=1 := by
    have hu := Matrix.mem_unitaryGroup_iff'.mp (e.toMatrix_mem_unitaryGroup b b)
    have he : (e.toLinearEquiv : SpinMany d →ₗ[ℂ] SpinMany d)=spinManyRep d g := by
      ext x; rfl
    simpa only [b,spinManyOrthonormalBasis,Module.Basis.toBasis_toOrthonormalBasis,he,T,Matrix.star_eq_conjTranspose] using hu
  have inv : T.conjTranspose*R*T=R := by
    calc
      _ = T.conjTranspose*(T*R*T.conjTranspose)*T := congrArg (fun Q => T.conjTranspose*Q*T) eq.symm
      _ = (T.conjTranspose*T)*R*(T.conjTranspose*T) := by simp only [Matrix.mul_assoc]
      _ = R := by rw [unit,Matrix.one_mul,Matrix.mul_one]
  change (R*(T*A*T.conjTranspose)).trace=(R*A).trace
  rw [←Matrix.mul_assoc,Matrix.trace_mul_cycle,←Matrix.mul_assoc,inv]

theorem spinTwoDisorder : SpinTwoDisorder :=
  ⟨DiamondSpinTwoCube.physical_cube_bound,fun ω ff H h p => by
    letI := h
    exact rotation ω ff H p⟩

end
end AKLT.DiamondPeriodicRotation
