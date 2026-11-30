/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.UnitaryIntertwiners

/-! # Orthogonality of distinct physical spin types

Distinct doubled spins have distinct dimensions.
Irreducibility therefore forces every intertwiner between them to vanish;
unitary adjoints turn this into orthogonality of embedded spin summands.
-/

noncomputable section
namespace Foundations.Spin

/-- Intertwiners between distinct physical spin types vanish. -/
theorem spinIntertwiner_eq_zero {n m : ℕ} (hnm : n ≠ m)
    (f : Representation.IntertwiningMap (spinRep n) (spinRep m)) : f = 0 := by
  letI := spinRep_irreducible n
  letI := spinRep_irreducible m
  rcases Representation.IsIrreducible.bijective_or_eq_zero f with hf | hz
  · have hh := (LinearEquiv.ofBijective f.toLinearMap hf).finrank_eq
    rw [spinSpace_finrank, spinSpace_finrank] at hh
    exact (hnm (by omega)).elim
  · exact hz

/-- Distinct physical spin images inside a unitary representation are orthogonal. -/
theorem spinIntertwiner_inner_eq_zero {n m : ℕ} (hnm : n ≠ m)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ SU2 W)
    (hσ : ∀ g x y, inner ℂ (σ g x) (σ g y) = inner ℂ x y)
    (f : Representation.IntertwiningMap (spinRep n) σ)
    (h : Representation.IntertwiningMap (spinRep m) σ) (v : SpinSpace n) (w : SpinSpace m) :
    inner ℂ (f v) (h w) = 0 := by
  let A := (unitaryAdjointIntertwiner (spinRep n) σ (spinRep_inner n) hσ f).comp h
  have hz : A = 0 := spinIntertwiner_eq_zero hnm.symm A
  have hh := congrArg (fun f : Representation.IntertwiningMap (spinRep m) (spinRep n) => f w) hz
  have he : f.toLinearMap.adjoint (h.toLinearMap w) = 0 := hh
  change inner ℂ (f.toLinearMap v) (h.toLinearMap w) = 0
  rw [← LinearMap.adjoint_inner_right, he, inner_zero_right]

end Foundations.Spin
