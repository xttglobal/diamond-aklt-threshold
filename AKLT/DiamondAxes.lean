/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondReflectionMoment
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Reflection comparison with an arbitrary normal in spin space. -/
namespace AKLT.DiamondAxes
open MeasureTheory DiamondStars DiamondRotation DiamondSignSphere
open scoped InnerProductSpace
noncomputable section

def vertical : Space := EuclideanSpace.single (2 : Fin 3) (1:ℝ)
theorem vertical_norm : ‖vertical‖=1 := by simp [vertical]

theorem mirror_plane : mirror = (ℝ ∙ vertical)ᗮ.reflection := by
  ext x i
  rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,vertical_norm]
  fin_cases i <;> simp [mirror,vertical,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply]
  <;> ring

/-- In terms of the orthogonal change of frame U, the reflection acts as
the axial mirror in the original frame. A zero normal gives the identity. -/
theorem conjugate {v : Space} (hv : v≠0) :
    ∃ U : Space ≃ₗᵢ[ℝ] Space, ∀ s : Spin,
      act ((ℝ ∙ v)ᗮ.reflection) (act U s) = act U (reflect s) := by
  let z := (‖v‖⁻¹:ℝ) • v
  have hn : ‖z‖=1 := by simp [z,norm_smul,abs_of_nonneg (norm_nonneg v),hv]
  let U := (ℝ ∙ (vertical-z))ᗮ.reflection
  have hu : U vertical=z := Submodule.reflection_sub (vertical_norm.trans hn.symm)
  have span : (ℝ ∙ vertical).map (U.toLinearEquiv : Space →ₗ[ℝ] Space) = ℝ ∙ v := by
    rw [Submodule.map_span]
    simp only [Set.image_singleton,LinearEquiv.coe_coe]
    change ℝ ∙ U vertical = _
    rw [hu]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hv))) v
  have hyp := Submodule.map_orthogonal_equiv (ℝ ∙ vertical) U
  rw [span] at hyp
  refine ⟨U,fun s => ?_⟩
  apply Subtype.ext
  change (ℝ ∙ v)ᗮ.reflection (U s.val) = U (mirror s.val)
  have hh := Submodule.reflection_map_apply U (ℝ ∙ vertical)ᗮ (U s.val)
  simpa only [hyp,U.symm_apply_apply,mirror_plane] using hh

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def rotate (U : Space ≃ₗᵢ[ℝ] Space) (s : V → Spin) : V → Spin := act U ∘ s
theorem rotate_continuous (U : Space ≃ₗᵢ[ℝ] Space) :
    Continuous (rotate (V := V) U) :=
  continuous_pi fun v => (act_continuous U).comp (continuous_apply v)
theorem rotate_preserving (U : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving (rotate (V := V) U) (law V) (law V) := by
  apply measurePreserving_pi
  exact fun _ => preserving U

theorem weight_rotate (ends : E → V × V) (U : Space ≃ₗᵢ[ℝ] Space) (s : V → Spin) :
    DiamondReflectionMoment.weight ends (rotate U s)=DiamondReflectionMoment.weight ends s := by
  unfold DiamondReflectionMoment.weight
  exact Finset.prod_congr rfl fun e _ => congrArg (1+·) (U.inner_map_map _ _)

theorem moment (ends : E → V × V) (F : (V → Spin) → ℝ) (hF : Continuous F)
    (c : V → ℝ) (hc : ∀ v, 0≤c v)
    (lip : ∀ s t, |F s-F t| ≤ ∑ v, c v*‖(s v).val-(t v).val‖)
    (v : Space) (hv : v≠0)
    (odd : ∀ s, F (rotate ((ℝ ∙ v)ᗮ.reflection) s) = -F s) (k : ℕ) :
    (∫ s, DiamondReflectionMoment.weight ends s * F s^(2*k) ∂law V) ≤
      ∫ s, DiamondReflectionMoment.weight ends s * DiamondReflectionMoment.linear c s^(2*k) ∂law V := by
  obtain ⟨U,hU⟩ := conjugate hv
  let G := F ∘ rotate U
  have hg : ∀ s t, |G s-G t| ≤ ∑ i, c i*‖(s i).val-(t i).val‖ := by
    intro s t
    have eq (i : V) : ‖(rotate U s i).val-(rotate U t i).val‖ = ‖(s i).val-(t i).val‖ := by
      change ‖U _-U _‖=_
      rw [←map_sub,U.norm_map]
    simpa only [G,Function.comp_apply,eq] using lip (rotate U s) (rotate U t)
  have ho (s : V → Spin) : G (fun i => reflect (s i)) = -G s := by
    have eq : rotate U (fun i => reflect (s i)) = rotate ((ℝ ∙ v)ᗮ.reflection) (rotate U s) :=
      funext fun i => (hU (s i)).symm
    exact (congrArg F eq).trans (odd _)
  let K (s : V → Spin) := DiamondReflectionMoment.weight ends s * F s^(2*k)
  have hK : Continuous K := by unfold K DiamondReflectionMoment.weight; fun_prop
  have pres := integral_map (rotate_preserving (V := V) U).aemeasurable hK.aestronglyMeasurable
  rw [(rotate_preserving (V := V) U).map_eq] at pres
  change (∫ s, K s ∂law V) ≤ _
  rw [pres]
  simp only [K,weight_rotate]
  exact DiamondReflectionMoment.graph_moment ends G (hF.comp (rotate_continuous U)) c hc hg ho k

end
end AKLT.DiamondAxes
