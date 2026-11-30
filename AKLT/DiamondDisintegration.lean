/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondReflection
import AKLT.DiamondGibbs
import Mathlib.MeasureTheory.Integral.Pi

/-! Integrating exterior spins, independent deleted stars, and finite
Gibbs interiors against the product of spherical area measures. -/
namespace AKLT.DiamondDisintegration
open MeasureTheory DiamondStars DiamondReflection
noncomputable section

theorem split {P X : Type*} [Fintype P] [Fintype X] (F : (P ⊕ X → Spin) → ℝ) :
    (∫ s, F s ∂law (P ⊕ X)) =
      ∫ q : (P → Spin) × (X → Spin), F (Sum.elim q.1 q.2) ∂(law P).prod (law X) := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : P ⊕ X => Spin)
  exact ((measurePreserving_sumPiEquivProdPi_symm (fun _ : P ⊕ X => area)).integral_comp
    e.symm.measurableEmbedding F).symm

theorem relabel {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W) (F : (V → Spin) → ℝ) :
    (∫ s, F s ∂law V) = ∫ s : W → Spin, F (s ∘ e) ∂law W := by
  let f := MeasurableEquiv.piCongrLeft (fun _ : W => Spin) e
  exact ((measurePreserving_piCongrLeft (fun _ : W => area) e).symm.integral_comp
    f.symm.measurableEmbedding F).symm

variable {P X : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P] [SecondCountableTopology P]
  [MeasurableSpace P] [BorelSpace P] [TopologicalSpace X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

def part (ν : Measure X) (F W : C(P × X,ℝ)) (p : P) := ∫ x, F (p,x)*W (p,x) ∂ν

theorem continuous_part (ν : Measure X) [IsFiniteMeasure ν] (F W : C(P × X,ℝ)) :
    Continuous (part ν F W) := by
  unfold part
  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
    (μ := ν) (f := fun p x => F (p,x)*W (p,x)) (F.continuous.mul W.continuous) isCompact_univ

/-- The exterior factors cancel after conditioning, including factors
depending on arbitrarily many exterior coordinates. -/
theorem conditional (μ : Measure P) (ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : C(P,ℝ)) (W F : C(P × X,ℝ)) (pos : ∀ p, 0<part ν 1 W p) :
    (∫ q : P × X, H q.1*(F q*W q) ∂μ.prod ν) =
      ∫ q : P × X, H q.1*((part ν F W q.1 / part ν 1 W q.1)*W q) ∂μ.prod ν := by
  have hi {f : P × X → ℝ} (h : Continuous f) : Integrable f (μ.prod ν) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc := (continuous_part ν F W).div (continuous_part ν 1 W) (fun p => (pos p).ne')
  rw [integral_prod _ (hi (f := fun q => H q.1*(F q*W q)) (by fun_prop)),
    integral_prod _ (hi (f := fun q => H q.1*((part ν F W q.1 / part ν 1 W q.1)*W q)) ((H.continuous.comp continuous_fst).mul ((hc.comp continuous_fst).mul W.continuous)))]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro p
  dsimp only
  simp only [integral_const_mul]
  change H p*part ν F W p=H p*((part ν F W p/part ν 1 W p)*_)
  have normal : (∫ x, W (p,x) ∂ν)=part ν 1 W p := by simp [part]
  rw [normal,div_mul_cancel₀ _ (pos p).ne']

variable {D : Type*} [Fintype D]

/-- Each deleted B site is integrated independently at its four
neighbours. Pins and surviving spins may occur in more than one star. -/
theorem integrate_stars (μ : Measure P) [IsFiniteMeasure μ] (H : C(P,ℝ)) (M : ℕ)
    (pins : D → Fin 4 → P → Spin) (hp : ∀ d j, Continuous (pins d j)) :
    (∫ q : P × (D → Spin), H q.1 * ∏ d, ∏ j, kernel (pins d j q.1) (q.2 d)^M ∂μ.prod (law D)) =
      ∫ p, H p * ∏ d, star 4 M (fun j => pins d j p) ∂μ := by
  rw [integral_prod]
  · apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro p
    dsimp only
    rw [integral_const_mul]
    exact congrArg (H p * ·) (integral_fintype_prod_eq_prod
      (μ := fun _ : D => area) (fun d s => ∏ j, kernel (pins d j p) s^M))
  · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold kernel
    fun_prop

theorem star_product_bounds (M : ℕ) : ∃ lo hi : ℝ, 0<lo ∧ ∀ (pins : D → Fin 4 → Spin),
    lo ^ Fintype.card D ≤ ∏ d, star 4 M (pins d) ∧
    (∏ d, star 4 M (pins d)) ≤ hi ^ Fintype.card D := by
  obtain ⟨lo,hi,hl,h⟩ := uniform_star_bounds 4 M
  refine ⟨lo,hi,hl,fun pins => ⟨?_,?_⟩⟩
  · simpa only [Finset.prod_const,Finset.card_univ] using
      Finset.prod_le_prod (s := Finset.univ) (f := fun _ : D => lo)
        (fun _ _ => hl.le) (fun d _ => (h (pins d)).1)
  · simpa only [Finset.prod_const,Finset.card_univ] using
      Finset.prod_le_prod (s := Finset.univ) (g := fun _ : D => hi)
        (fun d _ => (star_pos 4 M (pins d)).le) (fun d _ => (h (pins d)).2)

end
end AKLT.DiamondDisintegration
