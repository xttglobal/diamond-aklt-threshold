/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.SummandGenerators

/-! # Coefficients of the constructed physical CG vectors

Coefficients are inner products with the
physical tensor basis. The normalized ladder chain follows from the
differentiated group intertwining.
-/

noncomputable section
open scoped TensorProduct
namespace Foundations.Spin

/-- The CG coefficient in the orthonormal physical product basis. -/
def cgCoefficient (n m : ℕ) (r : CGIndex n m) (k : Fin (cgDegree n m r + 1))
    (a : Fin (n + 1) × Fin (m + 1)) : ℂ :=
  inner ℂ (spinPairBasis n m a) (cgPhysicalSummand n m r (EuclideanSpace.single k 1))

/-- The constructed physical CG chain has the exact positive lowering normalization. -/
theorem cgPhysicalSummand_lowering (n m : ℕ) (r : CGIndex n m)
    (k l : Fin (cgDegree n m r + 1)) (h : k.val + 1 = l.val) :
    pairJminus n m (cgPhysicalSummand n m r (EuclideanSpace.single k 1)) =
      (spinLadderCoefficient (cgDegree n m r) k : ℂ) •
        cgPhysicalSummand n m r (EuclideanSpace.single l 1) := by
  rw [← cgPhysicalSummand_Jminus, Jminus_single k l h, map_smul]

/-- The constructed physical CG chain has the exact positive raising normalization. -/
theorem cgPhysicalSummand_raising (n m : ℕ) (r : CGIndex n m)
    (k l : Fin (cgDegree n m r + 1)) (h : k.val + 1 = l.val) :
    pairJplus n m (cgPhysicalSummand n m r (EuclideanSpace.single l 1)) =
      (spinLadderCoefficient (cgDegree n m r) k : ℂ) •
        cgPhysicalSummand n m r (EuclideanSpace.single k 1) := by
  rw [← cgPhysicalSummand_Jplus, Jplus_single k l h, map_smul]

/-- Raising annihilates the bracket-power highest vector. -/
theorem cgPhysicalSummand_highest (n m : ℕ) (r : CGIndex n m) :
    pairJplus n m (cgPhysicalSummand n m r (EuclideanSpace.single 0 1)) = 0 := by
  rw [← cgPhysicalSummand_Jplus, Jplus_single_zero _ _ rfl, map_zero]

/-- Exact magnetic weight of every constructed physical CG vector. -/
theorem cgPhysicalSummand_weight (n m : ℕ) (r : CGIndex n m)
    (k : Fin (cgDegree n m r + 1)) :
    pairJz n m (cgPhysicalSummand n m r (EuclideanSpace.single k 1)) =
      ((cgDegree n m r : ℂ) / 2 - k.val) •
        cgPhysicalSummand n m r (EuclideanSpace.single k 1) := by
  rw [← cgPhysicalSummand_Jz, Jz_single, map_smul]

/-- Total magnetic operator on the physical product basis. -/
theorem pairJz_basis (n m : ℕ) (a : Fin (n + 1) × Fin (m + 1)) :
    pairJz n m (spinPairBasis n m a) =
      (((n : ℂ) / 2 - a.1.val) + ((m : ℂ) / 2 - a.2.val)) • spinPairBasis n m a := by
  rw [spinPairBasis_apply]
  simp only [pairJz, spinPairLift_tmul, Jz_single,
    TensorProduct.smul_tmul, TensorProduct.tmul_smul, add_smul]

/-- Raising on the physical product basis, with both endpoint conditions explicit. -/
theorem pairJplus_basis (n m : ℕ) (a : Fin (n + 1) × Fin (m + 1)) :
    pairJplus n m (spinPairBasis n m a) =
      (∑ i : Fin (n + 1), if i.val + 1 = a.1.val then
        (spinLadderCoefficient n i : ℂ) • spinPairBasis n m (i, a.2) else 0) +
      (∑ j : Fin (m + 1), if j.val + 1 = a.2.val then
        (spinLadderCoefficient m j : ℂ) • spinPairBasis n m (a.1, j) else 0) := by
  rw [spinPairBasis_apply]
  simp only [pairJplus, spinPairLift_tmul, Jplus_single_sum,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, spinPairBasis_apply]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.zero_tmul]
  · apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp only [TensorProduct.tmul_smul, TensorProduct.tmul_zero]

end Foundations.Spin
