/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.PolynomialCalculus

/-! # Differentiation of the homogeneous polynomial action

The derivative of column substitution at the
identity is the matrix-weighted sum of the X_i∂_j operators.
-/

noncomputable section
namespace Foundations.Spin

/-- A variable as a homogeneous degree-one polynomial. -/
def polySpinVariable (i : Fin 2) : PolySpin 1 :=
  ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i⟩

@[simp] theorem polySpinAction_variable (g : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    polySpinAction 1 g (polySpinVariable i) = ∑ j : Fin 2, g j i • polySpinVariable j := by
  apply Subtype.ext
  exact spinPolynomialAction_X g i

@[simp] theorem polySpinDifferential_variable (i j k : Fin 2) :
    polySpinDifferential 1 i j (polySpinVariable k) = if j = k then polySpinVariable i else 0 := by
  apply Subtype.ext
  by_cases hh : j = k <;> simp [polySpinDifferential_coe, polySpinVariable, MvPolynomial.pderiv_X, Pi.single_apply, hh, Ne.symm, eq_comm]

@[simp] theorem polyMatrixDifferential_variable (h : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    polyMatrixDifferential 1 h (polySpinVariable i) = ∑ j : Fin 2, h j i • polySpinVariable j := by
  fin_cases i <;> simp [polyMatrixDifferential, polySpinDifferential_variable]

/-- Differentiation of substitution on each polynomial generator. -/
theorem hasDerivAt_polySpinAction_variable {g : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {h : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (hg : ∀ i j, HasDerivAt (fun s => g s i j) (h i j) t) (i : Fin 2) :
    HasDerivAt (fun s => polySpinAction 1 (g s) (polySpinVariable i))
      (polyMatrixDifferential 1 h (polySpinVariable i)) t := by
  simp only [polySpinAction_variable, polyMatrixDifferential_variable]
  exact HasDerivAt.fun_sum (fun j _ => (hg j i).smul_const (polySpinVariable j))

/-- The matrix action is the identity at the identity matrix. -/
theorem polySpinAction_identity (n : ℕ) (p : PolySpin n) : polySpinAction n 1 p = p := by
  apply Subtype.ext
  exact congrArg (fun f : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ => f p.val)
    spinPolynomialAction_one

/-- Multiplication by x produces the next-degree ordinary monomial. -/
theorem polySpinMonomial_succ_x (n : ℕ) (k : Fin (n + 1)) :
    polySpinMulContinuous n 1 (polySpinMonomialBasis n k) (polySpinVariable 0) =
      polySpinMonomialBasis (n + 1) k.castSucc := by
  apply Subtype.ext
  rw [polySpinMulContinuous_coe, polySpinMonomialBasis_coe]
  change MvPolynomial.monomial (spinExponent n k) 1 * MvPolynomial.X 0 = _
  rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, polySpinMonomialBasis_coe]
  apply congrArg (fun d : Fin 2 →₀ ℕ => MvPolynomial.monomial d (1 : ℂ))
  ext i
  fin_cases i <;> simp [spinExponent]
  have hh := k.isLt
  omega

/-- Multiplication by y produces the bottom monomial in the next degree. -/
theorem polySpinMonomial_succ_y (n : ℕ) :
    polySpinMulContinuous n 1 (polySpinMonomialBasis n (Fin.last n)) (polySpinVariable 1) =
      polySpinMonomialBasis (n + 1) (Fin.last (n + 1)) := by
  apply Subtype.ext
  rw [polySpinMulContinuous_coe, polySpinMonomialBasis_coe]
  change MvPolynomial.monomial (spinExponent n (Fin.last n)) 1 * MvPolynomial.X 1 = _
  rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, polySpinMonomialBasis_coe]
  apply congrArg (fun d : Fin 2 →₀ ℕ => MvPolynomial.monomial d (1 : ℂ))
  ext i
  fin_cases i <;> simp [spinExponent]

/-- The degree-zero action fixes every constant polynomial. -/
theorem polySpinAction_degree_zero (g : Matrix (Fin 2) (Fin 2) ℂ) (p : PolySpin 0) :
    polySpinAction 0 g p = p := by
  apply Subtype.ext
  have hp : p.val.IsHomogeneous 0 := p.property
  rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
    MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp
  change spinPolynomialAction g p.val = p.val
  rw [hp]
  exact MvPolynomial.aeval_C _ _

/-- Every matrix differential vanishes in degree zero. -/
theorem polyMatrixDifferential_degree_zero (h : Matrix (Fin 2) (Fin 2) ℂ) (p : PolySpin 0) :
    polyMatrixDifferential 0 h p = 0 := by
  have hz (i j : Fin 2) : polySpinDifferential 0 i j p = 0 := by
    apply Subtype.ext
    have hp : p.val.IsHomogeneous 0 := p.property
    rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
      MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp
    change MvPolynomial.X i * MvPolynomial.pderiv j p.val = 0
    rw [hp, MvPolynomial.pderiv_C, mul_zero]
  simp [polyMatrixDifferential, hz]

/-- Differentiation on the ordinary monomial basis extends to every state. -/
theorem hasDerivAt_polySpinAction_of_basis (n : ℕ)
    {g : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {h : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (hb : ∀ k, HasDerivAt (fun s => polySpinAction n (g s) (polySpinMonomialBasis n k))
      (polyMatrixDifferential n h (polySpinMonomialBasis n k)) t) (p : PolySpin n) :
    HasDerivAt (fun s => polySpinAction n (g s) p) (polyMatrixDifferential n h p) t := by
  rw [← (polySpinMonomialBasis n).sum_repr p]
  simp only [map_sum, map_smul]
  apply HasDerivAt.fun_sum
  intro k _
  simpa only [Pi.smul_def] using (hb k).const_smul ((polySpinMonomialBasis n).repr p k)

/-- The derivative of the matrix action at the identity in every homogeneous degree. -/
theorem hasDerivAt_polySpinAction (n : ℕ)
    {g : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {h : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (hg : ∀ i j, HasDerivAt (fun s => g s i j) (h i j) t) (hgt : g t = 1) (p : PolySpin n) :
    HasDerivAt (fun s => polySpinAction n (g s) p) (polyMatrixDifferential n h p) t := by
  induction n with
  | zero =>
    simpa only [polySpinAction_degree_zero, polyMatrixDifferential_degree_zero] using
      (hasDerivAt_const t p)
  | succ n ih =>
    apply hasDerivAt_polySpinAction_of_basis
    intro k
    have hprod (q : PolySpin n) (i : Fin 2) :
        HasDerivAt (fun s => polySpinAction (n + 1) (g s)
          (polySpinMulContinuous n 1 q (polySpinVariable i)))
          (polyMatrixDifferential (n + 1) h
            (polySpinMulContinuous n 1 q (polySpinVariable i))) t := by
      have hh := hasDerivAt_polySpinMul (ih q) (hasDerivAt_polySpinAction_variable hg i)
      simpa only [← polySpinAction_mul_polynomial, hgt, polySpinAction_identity,
        polyMatrixDifferential_mul, add_comm] using hh
    by_cases hk : k.val < n + 1
    · let l : Fin (n + 1) := ⟨k.val, hk⟩
      have he : k = l.castSucc := Fin.ext rfl
      rw [he]
      simpa only [polySpinMonomial_succ_x] using hprod (polySpinMonomialBasis n l) 0
    · have he : k = Fin.last (n + 1) := by apply Fin.ext; have hh := k.isLt; simp; omega
      rw [he]
      simpa only [polySpinMonomial_succ_y] using hprod (polySpinMonomialBasis n (Fin.last n)) 1

end Foundations.Spin
