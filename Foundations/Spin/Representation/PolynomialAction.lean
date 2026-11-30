/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RepresentationTheory.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! # The covariant polynomial spin action

The degree-n model is the homogeneous submodule of the polynomial ring
in two variables. A matrix acts on generators by its columns; this gives
the covariant multiplication order. The SU(2) action is its restriction.
-/

noncomputable section
namespace Foundations.Spin

/-- The special unitary group of complex two by two matrices. -/
abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- Physical coordinates for doubled spin n, indexed from highest to lowest weight. -/
abbrev SpinSpace (n : ℕ) := EuclideanSpace ℂ (Fin (n + 1))

/-- The homogeneous degree-n polynomial submodule. -/
abbrev PolySpin (n : ℕ) := MvPolynomial.homogeneousSubmodule (Fin 2) ℂ n

/-- Covariant substitution on the two polynomial generators. -/
def spinPolynomialAction (g : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval fun i => ∑ j, g j i • MvPolynomial.X j

theorem spinPolynomialAction_X (g : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    spinPolynomialAction g (MvPolynomial.X i) = ∑ j, g j i • MvPolynomial.X j :=
  MvPolynomial.aeval_X _ _

/-- Column substitution has the same multiplication order as the matrix action. -/
theorem spinPolynomialAction_mul (g h : Matrix (Fin 2) (Fin 2) ℂ) :
    spinPolynomialAction (g * h) = (spinPolynomialAction g).comp (spinPolynomialAction h) := by
  ext1 i
  simp only [AlgHom.comp_apply, spinPolynomialAction_X, map_sum, map_smul,
    Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]

theorem spinPolynomialAction_one : spinPolynomialAction 1 = AlgHom.id ℂ _ := by
  ext1 i
  simp [spinPolynomialAction_X, Matrix.one_apply]

theorem spinPolynomialAction_homogeneous (g : Matrix (Fin 2) (Fin 2) ℂ)
    {n : ℕ} {p : MvPolynomial (Fin 2) ℂ} (hp : p.IsHomogeneous n) :
    (spinPolynomialAction g p).IsHomogeneous n := by
  have hg (i : Fin 2) : (∑ j, g j i • (MvPolynomial.X j : MvPolynomial (Fin 2) ℂ)).IsHomogeneous 1 := by
    apply MvPolynomial.IsHomogeneous.sum
    intro j _
    exact (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ 1).smul_mem _
      (MvPolynomial.isHomogeneous_X ℂ j)
  simpa only [one_mul, spinPolynomialAction] using hp.aeval _ hg

/-- The induced endomorphism of the degree-n polynomial space. -/
def polySpinAction (n : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) : PolySpin n →ₗ[ℂ] PolySpin n where
  toFun p := ⟨spinPolynomialAction g p, spinPolynomialAction_homogeneous g p.property⟩
  map_add' p q := Subtype.ext ((spinPolynomialAction g).map_add p q)
  map_smul' c p := Subtype.ext ((spinPolynomialAction g).toLinearMap.map_smul c p)

theorem polySpinAction_coe (n : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) (p : PolySpin n) :
    (polySpinAction n g p : MvPolynomial (Fin 2) ℂ) = spinPolynomialAction g p := rfl

/-- The constructed SU(2) representation on homogeneous polynomials. -/
def polySpinRep (n : ℕ) : Representation ℂ SU2 (PolySpin n) where
  toFun g := polySpinAction n g.val
  map_one' := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    exact congrArg (fun f : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ => f p.val)
      spinPolynomialAction_one
  map_mul' g h := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    exact congrArg (fun f : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ => f p.val)
      (spinPolynomialAction_mul g.val h.val)

/-- Physical coordinate dimension, including doubled spin zero. -/
theorem spinSpace_finrank (n : ℕ) : Module.finrank ℂ (SpinSpace n) = n + 1 := by
  simp [SpinSpace]

end Foundations.Spin
