/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.HighestWeights

/-! # Finite coefficient expansion of polarization

The two binomial expansions retain their finite
natural ranges. Bidegree extraction supplies the degree guard.
-/

noncomputable section
namespace Foundations.Spin

/-- Four-variable monomial with the listed natural exponents. -/
def spinBiRawMonomial (u v w z : ℕ) : MvPolynomial SpinBiVariable ℂ :=
  MvPolynomial.X (0, 0) ^ u * MvPolynomial.X (0, 1) ^ v *
    MvPolynomial.X (1, 0) ^ w * MvPolynomial.X (1, 1) ^ z

/-- Its bidegree is the pair of site exponent sums. -/
theorem spinBiRawMonomial_bidegree (u v w z : ℕ) :
    (spinBiRawMonomial u v w z).IsWeightedHomogeneous spinBiWeight (u + v, w + z) := by
  have h00 := (MvPolynomial.isWeightedHomogeneous_X ℂ spinBiWeight (0, 0)).pow u
  have h01 := (MvPolynomial.isWeightedHomogeneous_X ℂ spinBiWeight (0, 1)).pow v
  have h10 := (MvPolynomial.isWeightedHomogeneous_X ℂ spinBiWeight (1, 0)).pow w
  have h11 := (MvPolynomial.isWeightedHomogeneous_X ℂ spinBiWeight (1, 1)).pow z
  simpa [spinBiWeight, spinBiRawMonomial] using ((h00.mul h01).mul h10).mul h11

/-- Exact finite binomial expansion of the normalized source monomial after polarization. -/
theorem spinPolarization_single_expansion (N : ℕ) (k : Fin (N + 1)) :
    spinPolarization (polynomialModel N (EuclideanSpace.single k 1) : MvPolynomial (Fin 2) ℂ) =
      (spinNormalization N k : ℂ) •
        ∑ p : Fin (N - k.val + 1), ∑ q : Fin (k.val + 1),
          (((N - k.val).choose p.val : ℂ) * (k.val.choose q.val : ℂ)) •
            spinBiRawMonomial p.val q.val (N - k.val - p.val) (k.val - q.val) := by
  rw [polynomialModel_single_coe, map_smul, map_mul, map_pow, map_pow,
    spinPolarization_X, spinPolarization_X, add_pow, add_pow,
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, Finset.sum_mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  simp only [spinBiRawMonomial, Algebra.smul_def, map_mul, map_natCast, MvPolynomial.algebraMap_eq]
  ring

/-- Bidegree extraction keeps exactly the guarded binomial terms. -/
theorem polySpinPolarization_single_expansion (a b : ℕ) (k : Fin (a + b + 1)) :
    (polySpinPolarization a b (polynomialModel (a + b) (EuclideanSpace.single k 1)) :
      MvPolynomial SpinBiVariable ℂ) =
      (spinNormalization (a + b) k : ℂ) •
        ∑ p : Fin (a + b - k.val + 1), ∑ q : Fin (k.val + 1),
          if p.val + q.val = a then
            (((a + b - k.val).choose p.val : ℂ) * (k.val.choose q.val : ℂ)) •
              spinBiRawMonomial p.val q.val (a + b - k.val - p.val) (k.val - q.val)
          else 0 := by
  change MvPolynomial.weightedHomogeneousComponent spinBiWeight (a, b)
    (spinPolarization (polynomialModel (a + b) (EuclideanSpace.single k 1) :
      MvPolynomial (Fin 2) ℂ)) = _
  rw [spinPolarization_single_expansion, map_smul]
  congr 1
  simp only [map_sum, map_smul,
    MvPolynomial.weightedHomogeneousComponent_of_mem (spinBiRawMonomial_bidegree _ _ _ _)]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  have he : (p.val + q.val, a + b - k.val - p.val + (k.val - q.val)) = (a, b) ↔
      p.val + q.val = a := by
    constructor
    · exact fun h => congrArg Prod.fst h
    · intro h
      apply Prod.ext h
      have hp := p.isLt
      have hq := q.isLt
      have hk := k.isLt
      omega
  have he' : (a, b) = (p.val + q.val, a + b - k.val - p.val + (k.val - q.val)) ↔
      p.val + q.val = a := eq_comm.trans he
  simp only [he']
  split_ifs <;> simp

end Foundations.Spin
