/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.PolynomialValence
import AKLT.PhysicalPolynomialCoordinates

/-! The two exact monomials of a graph bracket times a residual
monomial, with full site degrees and physical kernel membership. -/
noncomputable section
set_option maxRecDepth 4000
namespace AKLT
open Matrix Foundations.Spin MvPolynomial
variable {V : Type*} [Fintype V] [DecidableEq V]

def edgeRaisedConfiguration (m : V → ℕ) (i j r : V) (endpoint : r = i ∨ r = j)
    (s : SpinConfiguration m) : SpinConfiguration (edgeSpinDegree i j + m) := fun k =>
  ⟨(s k).val + if k = r then 1 else 0, by
    have bound := (s k).isLt
    change (s k).val + (if k = r then 1 else 0) < edgeSpinDegree i j k + m k + 1
    by_cases equal : k = r
    · subst k
      have degree : 1 ≤ edgeSpinDegree i j r := by
        rcases endpoint with rfl | rfl <;> simp [edgeSpinDegree]
      simp only [ite_true]
      omega
    · simp only [if_neg equal]
      omega⟩

omit [Fintype V] in
theorem edgeRaisedConfiguration_spectators (m : V → ℕ) (i j : V)
    (s : SpinConfiguration m) :
    ∀ k, k ≠ i → k ≠ j →
      edgeRaisedConfiguration m i j j (Or.inr rfl) s k =
        edgeRaisedConfiguration m i j i (Or.inl rfl) s k := by
  intro k ki kj
  apply Fin.ext
  simp only [edgeRaisedConfiguration, if_neg ki, if_neg kj]

omit [Fintype V] in
theorem edgeRaisedConfiguration_pair_charge (m : V → ℕ) (i j : V)
    (distinct : i ≠ j) (s : SpinConfiguration m) :
    (edgeRaisedConfiguration m i j j (Or.inr rfl) s i).val +
      (edgeRaisedConfiguration m i j j (Or.inr rfl) s j).val =
    (edgeRaisedConfiguration m i j i (Or.inl rfl) s i).val +
      (edgeRaisedConfiguration m i j i (Or.inl rfl) s j).val := by
  simp only [edgeRaisedConfiguration, ite_true, if_neg distinct, if_neg distinct.symm]
  omega

/-- Multiplying by x_i y_j raises exactly the j digit. -/
theorem edgeRaisedConfiguration_left_exponent (m : V → ℕ) (i j : V)
    (distinct : i ≠ j) (s : SpinConfiguration m) :
    manySpinExponent (edgeSpinDegree i j + m)
      (edgeRaisedConfiguration m i j j (Or.inr rfl) s) =
    manySpinExponent m s + Finsupp.single (i,0) 1 + Finsupp.single (j,1) 1 := by
  ext ⟨k,a⟩
  have bound := (s k).isLt
  have single (u : V) (a b : Fin 2) :
      (Finsupp.single (u,a) (1 : ℕ)) (k,b) = if u = k ∧ a = b then 1 else 0 := by
    simp only [Finsupp.single_apply, Prod.mk.injEq]
  fin_cases a
  · change manySpinExponent (edgeSpinDegree i j + m)
      (edgeRaisedConfiguration m i j j (Or.inr rfl) s) (k,0) =
      (manySpinExponent m s + Finsupp.single (i,0) 1 + Finsupp.single (j,1) 1 : V × Fin 2 →₀ ℕ) (k,0)
    simp only [Finsupp.add_apply, manySpinExponent_zero, single,
      edgeRaisedConfiguration, Pi.add_apply, edgeSpinDegree,
      Fin.reduceEq, and_true, and_false, if_false]
    by_cases ki : k = i <;> by_cases kj : k = j <;>
      simp_all [eq_comm] <;> omega
  · change manySpinExponent (edgeSpinDegree i j + m)
      (edgeRaisedConfiguration m i j j (Or.inr rfl) s) (k,1) =
      (manySpinExponent m s + Finsupp.single (i,0) 1 + Finsupp.single (j,1) 1 : V × Fin 2 →₀ ℕ) (k,1)
    simp only [Finsupp.add_apply, manySpinExponent_one, single, edgeRaisedConfiguration,
      Fin.reduceEq, and_true, and_false, ite_false, add_zero, eq_comm]

/-- Multiplying by y_i x_j raises exactly the i digit. -/
theorem edgeRaisedConfiguration_right_exponent (m : V → ℕ) (i j : V)
    (distinct : i ≠ j) (s : SpinConfiguration m) :
    manySpinExponent (edgeSpinDegree i j + m)
      (edgeRaisedConfiguration m i j i (Or.inl rfl) s) =
    manySpinExponent m s + Finsupp.single (i,1) 1 + Finsupp.single (j,0) 1 := by
  ext ⟨k,a⟩
  have bound := (s k).isLt
  have single (u : V) (a b : Fin 2) :
      (Finsupp.single (u,a) (1 : ℕ)) (k,b) = if u = k ∧ a = b then 1 else 0 := by
    simp only [Finsupp.single_apply, Prod.mk.injEq]
  fin_cases a
  · change manySpinExponent (edgeSpinDegree i j + m)
      (edgeRaisedConfiguration m i j i (Or.inl rfl) s) (k,0) =
      (manySpinExponent m s + Finsupp.single (i,1) 1 + Finsupp.single (j,0) 1 : V × Fin 2 →₀ ℕ) (k,0)
    simp only [Finsupp.add_apply, manySpinExponent_zero, single,
      edgeRaisedConfiguration, Pi.add_apply, edgeSpinDegree,
      Fin.reduceEq, and_true, and_false, if_false]
    by_cases ki : k = i <;> by_cases kj : k = j <;>
      simp_all [eq_comm] <;> omega
  · change manySpinExponent (edgeSpinDegree i j + m)
      (edgeRaisedConfiguration m i j i (Or.inl rfl) s) (k,1) =
      (manySpinExponent m s + Finsupp.single (i,1) 1 + Finsupp.single (j,0) 1 : V × Fin 2 →₀ ℕ) (k,1)
    simp only [Finsupp.add_apply, manySpinExponent_one, single, edgeRaisedConfiguration,
      Fin.reduceEq, and_true, and_false, ite_false, add_zero, eq_comm]

/-- The ordinary product is exactly the difference of the two admissible monomials. -/
theorem graphSpinBracket_mul_monomial (m : V → ℕ) (i j : V) (distinct : i ≠ j)
    (s : SpinConfiguration m) :
    graphSpinBracket i j * monomial (manySpinExponent m s) (1 : ℂ) =
      monomial (manySpinExponent (edgeSpinDegree i j + m)
        (edgeRaisedConfiguration m i j j (Or.inr rfl) s)) 1 -
      monomial (manySpinExponent (edgeSpinDegree i j + m)
        (edgeRaisedConfiguration m i j i (Or.inl rfl) s)) 1 := by
  rw [edgeRaisedConfiguration_left_exponent m i j distinct s,
    edgeRaisedConfiguration_right_exponent m i j distinct s]
  simp only [graphSpinBracket, sub_mul, X, monomial_mul, one_mul]
  simp only [add_comm, add_assoc]

/-- Edge-bracket multiplication into the full multihomogeneous space. -/
def edgePolynomialMultiply (m : V → ℕ) (i j : V) :
    ManySpinPolynomial m →ₗ[ℂ] ManySpinPolynomial (edgeSpinDegree i j + m) where
  toFun p := ⟨graphSpinBracket i j * p.val,
    manySpinPolynomial_mul_mem _ _ _ _ (graphSpinBracket_degree i j) p.property⟩
  map_add' p q := by apply Subtype.ext; exact mul_add _ _ _
  map_smul' a p := by apply Subtype.ext; simp

/-- Full coordinate identity before the physical inverse realization. -/
theorem edgePolynomialMultiply_monomial (m : V → ℕ) (i j : V) (distinct : i ≠ j)
    (s : SpinConfiguration m) :
    edgePolynomialMultiply m i j (manySpinMonomialBasis m s) =
      manySpinMonomialBasis (edgeSpinDegree i j + m)
        (edgeRaisedConfiguration m i j j (Or.inr rfl) s) -
      manySpinMonomialBasis (edgeSpinDegree i j + m)
        (edgeRaisedConfiguration m i j i (Or.inl rfl) s) := by
  apply Subtype.ext
  change graphSpinBracket i j * (manySpinMonomialBasis m s).val = _
  simp only [Submodule.coe_sub, manySpinMonomialBasis_coe]
  exact graphSpinBracket_mul_monomial m i j distinct s

/-- Every residual polynomial multiplied by the edge bracket lies in
    the full physical highest-spin kernel, with all spectators retained. -/
theorem edgePolynomialMultiply_physical_kernel (m : V → ℕ) (i j : V)
    (distinct : i ≠ j) (p : ManySpinPolynomial m) :
    spinManyMatrixOperator (edgeSpinDegree i j + m)
      (spinPairLocalMatrix (edgeSpinDegree i j + m) i j
        (highestSpinProjectionMatrix ((edgeSpinDegree i j + m) i)
          ((edgeSpinDegree i j + m) j)))
      ((manyPolynomialModel (edgeSpinDegree i j + m)).symm
        (edgePolynomialMultiply m i j p)) = 0 := by
  let A := (spinManyMatrixOperator (edgeSpinDegree i j + m)
      (spinPairLocalMatrix (edgeSpinDegree i j + m) i j
        (highestSpinProjectionMatrix ((edgeSpinDegree i j + m) i)
          ((edgeSpinDegree i j + m) j)))).comp
    ((manyPolynomialModel (edgeSpinDegree i j + m)).symm.toLinearMap.comp
      (edgePolynomialMultiply m i j))
  have zero : A = 0 := by
    apply (manySpinMonomialBasis m).ext
    intro s
    change spinManyMatrixOperator (edgeSpinDegree i j + m) _
      ((manyPolynomialModel (edgeSpinDegree i j + m)).symm
        (edgePolynomialMultiply m i j (manySpinMonomialBasis m s))) = 0
    rw [edgePolynomialMultiply_monomial m i j distinct s]
    exact highestSpinLocal_polynomial_difference_kernel _ i j distinct _ _
      (edgeRaisedConfiguration_spectators m i j s)
      (edgeRaisedConfiguration_pair_charge m i j distinct s)
  exact LinearMap.congr_fun zero p
end AKLT
