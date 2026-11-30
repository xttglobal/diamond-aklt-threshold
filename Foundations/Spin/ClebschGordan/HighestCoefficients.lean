/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.TensorLocalOperators

/-! # Exact binomial expansion of bracket-power highest vectors

The prescribed bracket highest vector expands
with alternating signs in the ordinary product monomial basis. Positive
Hilbert normalization preserves its leading coefficient phase.
-/

noncomputable section
namespace Foundations.Spin

/-- Ordinary bidegree monomials as products of the four variables. -/
theorem biPolySpinMonomialBasis_powers (n m : ℕ)
    (k : Fin (n + 1) × Fin (m + 1)) :
    (biPolySpinMonomialBasis n m k : MvPolynomial SpinBiVariable ℂ) =
      MvPolynomial.X (0, 0) ^ (n - k.1.val) * MvPolynomial.X (0, 1) ^ k.1.val *
      MvPolynomial.X (1, 0) ^ (m - k.2.val) * MvPolynomial.X (1, 1) ^ k.2.val := by
  rw [biPolySpinMonomialBasis_coe]
  simp only [spinBiExponent, MvPolynomial.monomial_add_single,
    ← MvPolynomial.X_pow_eq_monomial]

/-- Product index of the t-th term of the bracket highest vector. -/
def cgHighestIndex (a b r : ℕ) (t : Fin (r + 1)) :
    Fin (a + r + 1) × Fin (b + r + 1) :=
  (⟨t.val, by omega⟩, ⟨r - t.val, by omega⟩)

/-- Distinct bracket terms occupy distinct product basis coordinates. -/
theorem cgHighestIndex_injective (a b r : ℕ) : Function.Injective (cgHighestIndex a b r) := by
  intro s t h
  exact Fin.ext (congrArg (fun k => k.1.val) h)

/-- Exact binomial expansion of the highest-vector polynomial. -/
theorem spinBracket_highest_expansion (a b r : ℕ) :
    spinBracket ^ r * (MvPolynomial.X (0, 0) ^ a * MvPolynomial.X (1, 0) ^ b) =
      ∑ t : Fin (r + 1), ((-1 : ℂ) ^ t.val * (r.choose t.val : ℂ)) •
        (biPolySpinMonomialBasis (a + r) (b + r) (cgHighestIndex a b r t) :
          MvPolynomial SpinBiVariable ℂ) := by
  have hb : spinBracket =
      -(MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)) +
        MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) := by
    simp only [spinBracket]; ring
  rw [hb, add_pow, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro t _
  rw [biPolySpinMonomialBasis_powers]
  rw [neg_pow]
  simp only [cgHighestIndex, mul_pow]
  have h0 : a + r - t.val = a + (r - t.val) := by omega
  have h1 : b + r - (r - t.val) = b + t.val := by omega
  rw [h0, h1, pow_add, pow_add]
  simp only [Algebra.smul_def, map_mul, map_pow, map_neg, map_one, map_natCast,
    MvPolynomial.algebraMap_eq]
  ring

end Foundations.Spin
