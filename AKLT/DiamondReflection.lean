/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondStars
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.QuadraticDiscriminant

/-! Reflection in two opposite walls of a periodic spin system. Both
halves see precisely the same wall spins in the three partition integrals. -/
namespace AKLT.DiamondReflection
open MeasureTheory DiamondStars
noncomputable section
variable {W I : Type*} [Fintype W] [Fintype I]

def law (J : Type*) [Fintype J] := Measure.pi (fun _ : J => area)
instance (J : Type*) [Fintype J] : IsProbabilityMeasure (law J) := by unfold law; infer_instance

abbrev Half (W I : Type*) [Fintype W] [Fintype I] := C((W → Spin) × (I → Spin), ℝ)

def glued (F G : Half W I) : ℝ :=
  ∫ p : (W → Spin) × ((I → Spin) × (I → Spin)), F (p.1,p.2.1) * G (p.1,p.2.2)
    ∂(law W).prod ((law I).prod (law I))

def reduced (F : Half W I) (w : W → Spin) := ∫ x, F (w,x) ∂law I

theorem continuous_reduced (F : Half W I) : Continuous (reduced F) := by
  unfold reduced
  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
    (μ := law I) (f := fun w x => F (w,x)) F.continuous (isCompact_univ (X := I → Spin))

theorem glued_eq (F G : Half W I) :
    glued F G = ∫ w, reduced F w * reduced G w ∂law W := by
  unfold glued
  rw [integral_prod]
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun w => integral_prod_mul (fun x => F (w,x)) (fun y => G (w,y))
  · exact (by fun_prop : Continuous (fun p : (W → Spin) × ((I → Spin) × (I → Spin)) =>
      F (p.1,p.2.1) * G (p.1,p.2.2))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem continuous_cs {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (f g : X → ℝ) (hf : Continuous f) (hg : Continuous g) :
    (∫ x, f x*g x ∂μ)^2 ≤ (∫ x, f x*f x ∂μ)*(∫ x, g x*g x ∂μ) := by
  have int {u : X → ℝ} (hu : Continuous u) : Integrable u μ :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have quad (t : ℝ) : 0 ≤ (∫ w, f w*f w ∂μ)*(t*t) +
      (2*(∫ w, f w*g w ∂μ))*t + (∫ w, g w*g w ∂μ) := by
    have h := integral_nonneg (μ := μ) (f := fun w => (t*f w+g w)^2) (fun w => sq_nonneg _)
    have expand (w : X) : (t*f w+g w)^2 =
        (t*t)*(f w*f w) + (2*t)*(f w*g w) + g w*g w := by ring
    simp only [expand] at h
    rw [integral_add (int (by fun_prop)) (int (by fun_prop)),
      integral_add (int (by fun_prop)) (int (by fun_prop)),integral_const_mul,integral_const_mul] at h
    linarith
  have h := discrim_le_zero quad
  dsimp only [discrim] at h
  linarith

theorem reflected_bound (F G : Half W I) : glued F G ^ 2 ≤ glued F F * glued G G := by
  rw [glued_eq,glued_eq,glued_eq]
  exact continuous_cs _ _ _ (continuous_reduced F) (continuous_reduced G)

end
end AKLT.DiamondReflection
