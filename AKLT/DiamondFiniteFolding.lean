/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondPartitionCoordinates
import AKLT.DiamondRepeatedSlab

/-! The finite ordinary-torus pressure inequality. Each reflected strip
is cut back into its two ordinary sheets. Their labels may differ. -/
namespace AKLT.DiamondFiniteFolding
open DiamondStars DiamondAdaptedCover DiamondPartitionCoordinates DiamondSlabTransfer
open DiamondSeamComparison DiamondRepeatedSlab DiamondCycleCut
noncomputable section
variable {J : Type*}

theorem positive_partition {I : Type*} [Fintype I] (M : ℕ) (a b : ℝ) (ha : 0<a) (hb : a≤b)
    (H : J → C(Spin × Spin,ℝ)) (hH : ∀ j q, a≤H j q ∧ H j q≤b)
    (d : I → Fin 4 → I) (c : I → Fin 4 → J) : 0<Z M H d c := by
  obtain ⟨lo,hi,hlo,_,h⟩ := effective_bounds (J := J) M a b ha hb
  have cont : Continuous (fun s => ∏ x, effective M H d c x s) :=
    continuous_finsetProd _ fun x _ => continuous_effective ..
  have e := MeasureTheory.integral_mono (μ := areaI I) (f := fun _ => lo^Fintype.card I)
    (MeasureTheory.integrable_const _) (cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun s : I → Spin => by
      simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun _ : I => lo)
        (fun _ _ => hlo.le) (fun x _ => (h H hH d c x s).1))
  exact (pow_pos hlo (Fintype.card I)).trans_le (by simpa [Z] using e)

def lift {n : ℕ} (c : Ordinary n → Fin 4 → J) : DiamondSlabTransfer.Array n J :=
  fun t p => c (((pack n).symm (t,p)).2)
def sheet {n : ℕ} (g : DiamondSlabTransfer.Array n J) (v : Fin 2) (x : Ordinary n) :=
  let p := pack n (v,x)
  g p.1 p.2

theorem comparison (M : ℕ) (a b : ℝ) (ha : 0<a) (hb : a≤b) :
    ∃ K : ℝ, 0≤K ∧ ∀ H : J → C(Spin × Spin,ℝ), (∀ j q, a≤H j q ∧ H j q≤b) →
    ∀ n (g : DiamondSlabTransfer.Array n J),
      |Real.log (partition M H g)-∑ v : Fin 2, Real.log (Z M H ordinaryDest (sheet g v))|≤
        (4*(n+1:ℝ)^2)*K := by
  obtain ⟨K,hK,bound⟩ := log_comparison (J := J) M a b ha hb
  refine ⟨K,hK,?_⟩
  intro H hH n g
  let e := pack n
  let d (x : Fin 2 × Ordinary n) (j : Fin 4) := (x.1,ordinaryDest x.2 j)
  let c (x : Fin 2 × Ordinary n) := sheet g x.1 x.2
  have near := bound H hH (fun x j => e.symm (adaptedDest (e x) j)) d c c (seam n)
    (fun x hx => ⟨funext fun j => by rw [away x hx j,e.symm_apply_apply],rfl⟩)
  have split := blocks M H (fun _ : Fin 2 => @ordinaryDest n) (sheet g)
  change Z M H d c=_ at split
  rw [split,Real.log_prod (fun v _ => (positive_partition M a b ha hb H hH ..).ne')] at near
  rw [slab,relabel e]
  refine near.trans (mul_le_mul_of_nonneg_right ?_ hK)
  exact_mod_cast card_seam n

/-- Averaging includes both sheets, so arbitrary periods are allowed at
each iteration, with a surface cost for the cuts. -/
theorem cut_bound (M : ℕ) (a b : ℝ) (ha : 0<a) (hb : a≤b) :
    ∃ K : ℝ, 0≤K ∧ ∀ H : J → C(Spin × Spin,ℝ), (∀ j q, a≤H j q ∧ H j q≤b) →
    ∀ n (c : Ordinary n → Fin 4 → J),
      (2*(2*(n+1)):ℝ)*Real.log (Z M H ordinaryDest c) ≤
        (∑ k : Vertex n, ∑ v : Fin 2, Real.log (Z M H ordinaryDest (sheet (folded (lift c) k) v)))+
          (2*(n+1:ℝ))*(8*(n+1:ℝ)^2*K) := by
  obtain ⟨K,hK,compare⟩ := comparison (J := J) M a b ha hb
  refine ⟨K,hK,?_⟩
  intro H hH n c
  let g := lift c
  let S := 4*(n+1:ℝ)^2*K
  have un (v : Fin 2) : sheet g v=c := by
    funext x; simp [sheet,g,lift]
  have start := abs_le.mp (compare H hH n g)
  simp only [un,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at start
  have pos (u : DiamondSlabTransfer.Array n J) : 0<partition M H u := by
    rw [slab]; apply positive_partition M a b ha hb H hH
  have chess := Real.log_le_log (pow_pos (pos g) _) (physical_dissemination M H (fun j q => ha.trans_le (hH j q).1) g)
  rw [Real.log_pow,Real.log_prod (fun k _ => (pos (folded g k)).ne')] at chess
  have ends := Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
    (sub_le_iff_le_add.mp (abs_le.mp (compare H hH n (folded g k))).2))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ends
  have mult := mul_le_mul_of_nonneg_left start.1 (by positivity : 0≤2*(n+1:ℝ))
  push_cast at chess ends
  dsimp only [g] at *
  linarith only [mult,chess,ends]

end
end AKLT.DiamondFiniteFolding
