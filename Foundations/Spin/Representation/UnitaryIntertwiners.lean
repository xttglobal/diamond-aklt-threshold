/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.Irreducible
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Adjoint and scalar identities for unitary intertwiners

Unitary group actions make adjoints preserve
intertwining. Schur's lemma then identifies the Gram operator of an
embedding from an irreducible physical spin representation.
-/

noncomputable section
namespace Foundations.Spin

section General
variable {G V W : Type*} [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
  (hρ : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y)
  (hσ : ∀ g x y, inner ℂ (σ g x) (σ g y) = inner ℂ x y)

include hρ in
/-- Move a unitary representation action across an inner product. -/
theorem unitaryRep_inner_move (g : G) (x y : V) :
    inner ℂ (ρ g x) y = inner ℂ x (ρ g⁻¹ y) := by
  have hh := hρ g x (ρ g⁻¹ y)
  simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] using hh

include hρ hσ in
/-- The adjoint of a unitary intertwiner is again an intertwiner. -/
theorem unitaryIntertwiner_adjoint (f : Representation.IntertwiningMap ρ σ) (g : G) (w : W) :
    f.toLinearMap.adjoint (σ g w) = ρ g (f.toLinearMap.adjoint w) := by
  apply ext_inner_right ℂ
  intro v
  have hf : f.toLinearMap (ρ g⁻¹ v) = σ g⁻¹ (f.toLinearMap v) := Representation.IntertwiningMap.isIntertwining ρ σ f (g⁻¹) v
  rw [LinearMap.adjoint_inner_left, unitaryRep_inner_move σ hσ,
    ← hf, ← LinearMap.adjoint_inner_left,
    unitaryRep_inner_move ρ hρ]

/-- The adjoint of a unitary intertwiner, bundled as an intertwiner. -/
def unitaryAdjointIntertwiner (f : Representation.IntertwiningMap ρ σ) :
    Representation.IntertwiningMap σ ρ :=
  LinearMap.intertwiningMap_of_isIntertwiningMap σ ρ f.toLinearMap.adjoint
    (unitaryIntertwiner_adjoint ρ σ hρ hσ f)

include hρ hσ in
/-- Schur's lemma supplies a scalar Gram operator on any complex irreducible source. -/
theorem unitaryIntertwiner_gram_scalar [Representation.IsIrreducible ρ]
    (f : Representation.IntertwiningMap ρ σ) :
    ∃ c : ℂ, f.toLinearMap.adjoint.comp f.toLinearMap = c • LinearMap.id := by
  let A : Representation.IntertwiningMap ρ ρ :=
    (unitaryAdjointIntertwiner ρ σ hρ hσ f).comp f
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).surjective A
  refine ⟨c, ?_⟩
  have hh := congrArg Representation.IntertwiningMap.toLinearMap hc
  exact hh.symm

end General

end Foundations.Spin
