/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.EdgeResidualDegree
import AKLT.GraphPhysicalGround

/-! Local bracket-image identification for the specified fixed-spin
highest-spin interaction, with every physical spectator coordinate retained. -/
noncomputable section
set_option maxRecDepth 4000
namespace AKLT
open Foundations.Spin
variable {V : Type*} [Fintype V] [DecidableEq V]

def constantEdgePolynomialMultiply (d : ℕ) (positive : 1 ≤ d) (i j : V)
    (distinct : i ≠ j) : ManySpinPolynomial (edgeResidualDegree d i j) →ₗ[ℂ]
      ManySpinPolynomial (fun _ : V => d) where
  toFun p := ⟨graphSpinBracket i j * p.val, by
    rw [← edgeResidualDegree_add d positive i j distinct]
    exact manySpinPolynomial_mul_mem _ _ _ _ (graphSpinBracket_degree i j) p.property⟩
  map_add' p q := by apply Subtype.ext; exact mul_add _ _ _
  map_smul' c p := by apply Subtype.ext; simp

theorem constantEdgePolynomialMultiply_injective (d : ℕ) (positive : 1 ≤ d) (i j : V)
    (distinct : i ≠ j) : Function.Injective (constantEdgePolynomialMultiply d positive i j distinct) := by
  intro p q equal
  apply Subtype.ext
  exact mul_left_cancel₀ (graphSpinBracket_ne_zero i j distinct) (congrArg Subtype.val equal)

/-- The full physical bracket map into the fixed-spin Hilbert tensor. -/
def constantEdgeGroundMap (d : ℕ) (positive : 1 ≤ d) (i j : V) (distinct : i ≠ j) :
    ManySpinPolynomial (edgeResidualDegree d i j) →ₗ[ℂ] SpinMany (fun _ : V => d) :=
  (manyPolynomialModel (fun _ : V => d)).symm.toLinearMap.comp
    (constantEdgePolynomialMultiply d positive i j distinct)

theorem constantEdgeGroundMap_injective (d : ℕ) (positive : 1 ≤ d) (i j : V)
    (distinct : i ≠ j) : Function.Injective (constantEdgeGroundMap d positive i j distinct) :=
  (manyPolynomialModel (fun _ : V => d)).symm.injective.comp
    (constantEdgePolynomialMultiply_injective d positive i j distinct)

theorem constantEdgeGroundMap_physical_kernel (d : ℕ) (positive : 1 ≤ d) (i j : V)
    (distinct : i ≠ j) (p : ManySpinPolynomial (edgeResidualDegree d i j)) :
    spinManyLocalOperator (fun _ : V => d) i j (highestSpinProjection d d).toLinearMap
      (constantEdgeGroundMap d positive i j distinct p) = 0 := by
  apply highestSpinLocal_kernel_of_bracket_factor (fun _ : V => d)
    (edgeResidualDegree d i j) i j distinct
    (edgeResidualDegree_add d positive i j distinct).symm
    (constantEdgePolynomialMultiply d positive i j distinct p) p
  rfl

theorem constantEdgeGroundMap_range_le_kernel (d : ℕ) (positive : 1 ≤ d) (i j : V)
    (distinct : i ≠ j) :
    (constantEdgeGroundMap d positive i j distinct).range ≤
      LinearMap.ker (spinManyLocalOperator (fun _ : V => d) i j
        (highestSpinProjection d d).toLinearMap) := by
  rintro v ⟨p, rfl⟩
  exact constantEdgeGroundMap_physical_kernel d positive i j distinct p

/-- The bracket image equals the local physical kernel, by inclusion and
exact dimension. -/
theorem constantEdgeGroundMap_range_eq_kernel (d : ℕ) (positive : 1 ≤ d) (i j : V)
    (distinct : i ≠ j) :
    (constantEdgeGroundMap d positive i j distinct).range =
      LinearMap.ker (spinManyLocalOperator (fun _ : V => d) i j
        (highestSpinProjection d d).toLinearMap) := by
  apply Submodule.eq_of_le_of_finrank_eq
    (constantEdgeGroundMap_range_le_kernel d positive i j distinct)
  rw [LinearMap.finrank_range_of_inj (constantEdgeGroundMap_injective d positive i j distinct),
    edgeResidualPolynomial_finrank d positive i j distinct,
    physicalEdge_finrank_kernel d i j distinct]

end AKLT
