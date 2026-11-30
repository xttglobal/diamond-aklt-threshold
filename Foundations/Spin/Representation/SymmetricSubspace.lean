/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.SymmetricBasis

/-! # Coverage of the permutation-invariant tensor subspace

Permutations act by the algebraic tensor reindexing
map. Equal-weight binary words form one orbit, so an invariant tensor has
constant coefficients on each weight and is a sum of the normalized weight
vectors. This includes zero tensor degree.
-/

noncomputable section
open Module WithLp
open scoped InnerProductSpace
namespace Foundations.Spin

/-- The permutation of tensor factors. -/
def spinTensorPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) : SpinTensor n ≃ₗ[ℂ] SpinTensor n :=
  PiTensorProduct.reindex ℂ (fun _ : Fin n => EuclideanSpace ℂ (Fin 2)) σ

theorem spinTensorPerm_coordinates (n : ℕ) (σ : Equiv.Perm (Fin n))
    (v : SpinTensor n) (s : Fin n → Fin 2) :
    spinTensorCoordinates n (spinTensorPerm n σ v) s = spinTensorCoordinates n v (s ∘ σ) := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [map_smul, spinTensorPerm, PiTensorProduct.reindex_tprod, PiLp.smul_apply,
      spinTensorCoordinates_tprod, smul_eq_mul]
    congr 1
    have hh := Equiv.prod_comp σ (fun i => v (σ.symm i) (s i))
    calc
      _ = ∏ i, v (σ.symm (σ i)) (s (σ i)) := hh.symm
      _ = _ := Finset.prod_congr rfl (fun i _ =>
        congrArg (fun j => v j (s (σ i))) (σ.symm_apply_apply i))
  | add x y hx hy => simp only [map_add, PiLp.add_apply, hx, hy]

/-- The fixed subspace under every permutation of the tensor factors. -/
def symmetricTensors (n : ℕ) : Submodule ℂ (SpinTensor n) where
  carrier := {v | ∀ σ : Equiv.Perm (Fin n), spinTensorPerm n σ v = v}
  zero_mem' := by intro σ; exact map_zero _
  add_mem' := by intro x y hx hy σ; rw [map_add, hx, hy]
  smul_mem' := by intro c x hx σ; rw [map_smul, hx]

theorem symmetricTensor_mem (n : ℕ) (k : Fin (n + 1)) :
    symmetricTensor n k ∈ symmetricTensors n := by
  intro σ
  apply (spinTensorCoordinates n).injective
  ext s
  rw [spinTensorPerm_coordinates, symmetricTensor_coordinates, symmetricTensor_coordinates,
    spinWordWeight_comp_perm]

theorem symmetricTensors_coordinates_equal (n : ℕ) {v : SpinTensor n}
    (hv : v ∈ symmetricTensors n) (s t : Fin n → Fin 2)
    (h : spinWordWeight n s = spinWordWeight n t) :
    spinTensorCoordinates n v s = spinTensorCoordinates n v t := by
  obtain ⟨σ, hσ⟩ := (spinWordWeight_eq_iff_perm n s t).mp h
  have hh := congrArg (fun x => spinTensorCoordinates n x t) (hv σ)
  rw [spinTensorPerm_coordinates, hσ] at hh
  exact hh

theorem exists_spinWordWeight (n : ℕ) (k : Fin (n + 1)) :
    ∃ s : Fin n → Fin 2, spinWordWeight n s = k.val := by
  have hh : 0 < (Finset.univ.filter fun s : Fin n → Fin 2 => spinWordWeight n s = k.val).card := by
    rw [spinWordWeight_card]
    exact Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hh
  exact ⟨s, (Finset.mem_filter.mp hs).2⟩

/-- A representative elementary tensor at each admissible weight. -/
def spinWeightRepresentative (n : ℕ) (k : Fin (n + 1)) : Fin n → Fin 2 :=
  Classical.choose (exists_spinWordWeight n k)

theorem spinWeightRepresentative_weight (n : ℕ) (k : Fin (n + 1)) :
    spinWordWeight n (spinWeightRepresentative n k) = k.val :=
  Classical.choose_spec (exists_spinWordWeight n k)

/-- Every invariant tensor is exactly the sum of its normalized weight components. -/
theorem symmetricTensors_reconstruction (n : ℕ) {v : SpinTensor n} (hv : v ∈ symmetricTensors n) :
    v = ∑ k : Fin (n + 1), ((spinNormalization n k : ℂ) *
      spinTensorCoordinates n v (spinWeightRepresentative n k)) • symmetricTensor n k := by
  classical
  apply (spinTensorCoordinates n).injective
  ext s
  simp only [map_sum, WithLp.ofLp_sum, Finset.sum_apply, map_smul, PiLp.smul_apply, symmetricTensor_coordinates,
    smul_eq_mul]
  let k : Fin (n + 1) := ⟨spinWordWeight n s, Nat.lt_succ_of_le (spinWordWeight_le n s)⟩
  rw [Finset.sum_eq_single k]
  · rw [if_pos (show spinWordWeight n s = k.val from rfl)]
    have hn : (spinNormalization n k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (spinNormalization_pos n k).ne'
    rw [mul_right_comm, mul_inv_cancel₀ hn, one_mul]
    exact symmetricTensors_coordinates_equal n hv s (spinWeightRepresentative n k)
      (spinWeightRepresentative_weight n k).symm
  · intro l _ hl
    rw [if_neg (by intro he; exact hl (Fin.ext he.symm))]
    exact mul_zero _
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- The normalized weight vectors form an orthonormal basis of the fixed subspace. -/
def symmetricWeightBasis (n : ℕ) : OrthonormalBasis (Fin (n + 1)) ℂ (symmetricTensors n) := by
  let b : Fin (n + 1) → symmetricTensors n := fun k => ⟨symmetricTensor n k, symmetricTensor_mem n k⟩
  apply OrthonormalBasis.mk (v := b)
  · exact orthonormal_iff_ite.mpr (symmetricTensor_inner n)
  · intro v _
    have hh : v = ∑ k : Fin (n + 1), ((spinNormalization n k : ℂ) *
        spinTensorCoordinates n v.val (spinWeightRepresentative n k)) • b k := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using symmetricTensors_reconstruction n v.property
    rw [hh]
    apply Submodule.sum_mem
    intro k _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨k, rfl⟩

/-- There is exactly one symmetric tensor basis vector for each magnetic weight. -/
theorem symmetricTensors_finrank (n : ℕ) : Module.finrank ℂ (symmetricTensors n) = n + 1 := by
  simpa using Module.finrank_eq_card_basis (symmetricWeightBasis n).toBasis

end Foundations.Spin
