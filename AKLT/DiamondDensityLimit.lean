/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondPatch
import Mathlib.Topology.Sequences

/-! Compactness of normalized physical density matrices in their
finite magnetic basis. The subsequence is extracted on square-root
coefficients, preserving positivity at the limit. -/
namespace AKLT.DiamondDensityLimit
open Matrix Filter
open scoped Topology ComplexOrder MatrixOrder ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Mat (I : Type*) := Matrix I I ℂ

private theorem bounded (B : Mat I) (h : (B.conjTranspose*B).trace=1) (j i : I) : ‖B j i‖≤1 := by
  have hs := congrArg Complex.re h
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,RCLike.star_def,
    mul_comm (conj _),Complex.mul_conj,Complex.re_sum,Complex.ofReal_re,Complex.one_re] at hs
  have inner := Finset.single_le_sum (f := fun k : I => Complex.normSq (B k i))
    (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
  have outer := Finset.single_le_sum (f := fun t : I => ∑ k, Complex.normSq (B k t))
    (fun t _ => Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  have hsq := inner.trans (outer.trans_eq hs)
  rw [←Complex.sq_norm] at hsq
  nlinarith [norm_nonneg (B j i)]

theorem subsequence (R : ℕ → Mat I) (hp : ∀ n, (R n).PosSemidef) (hn : ∀ n, (R n).trace=1) :
    ∃ Q : Mat I, Q.PosSemidef ∧ Q.trace=1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i j, Tendsto (fun k => R (φ k) i j) atTop (𝓝 (Q i j)) := by
  choose B hB using fun n => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hp n).nonneg
  change ∀ n, R n=(B n).conjTranspose*(B n) at hB
  let Ball := Metric.closedBall (0:ℂ) 1
  letI : CompactSpace Ball := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let S (n : ℕ) (j i : I) : Ball := ⟨B n j i,by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact bounded _ ((hB n) ▸ hn n) j i⟩
  obtain ⟨q,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq S
  let L : Mat I := fun i j => (q i j).val
  have hl (i j : I) : Tendsto (fun n => B (φ n) i j) atTop (𝓝 (L i j)) :=
    (continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) j)
  have h (i j : I) : Tendsto (fun n => R (φ n) i j) atTop (𝓝 ((L.conjTranspose*L) i j)) := by
    simp only [hB,Matrix.mul_apply,Matrix.conjTranspose_apply,RCLike.star_def]
    exact tendsto_finsetSum _ fun k _ => ((Complex.continuous_conj.tendsto _).comp (hl k i)).mul (hl k j)
  have ht : Tendsto (fun n => (R (φ n)).trace) atTop (𝓝 ((L.conjTranspose*L).trace)) :=
    tendsto_finsetSum _ fun i _ => h i i
  exact ⟨_,Matrix.posSemidef_conjTranspose_mul_self _,tendsto_nhds_unique ht (by simpa [hn] using
    (tendsto_const_nhds (x := (1:ℂ)) : Tendsto (fun _ : ℕ => (1:ℂ)) atTop _)),φ,hφ,h⟩

theorem expect_limit {R : ℕ → Mat I} {Q : Mat I} (h : ∀ i j, Tendsto (fun n => R n i j) atTop (𝓝 (Q i j)))
    (A : Mat I) : Tendsto (fun n => ((R n)*A).trace) atTop (𝓝 ((Q*A).trace)) := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (h i j).mul_const _

end
end AKLT.DiamondDensityLimit
