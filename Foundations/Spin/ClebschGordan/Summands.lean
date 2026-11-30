/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.NormalizedEmbeddings
import Foundations.Spin.Representation.Schur

/-! # Every admissible Clebsch–Gordan summand in a common target

The finite index runs through all r=0,…,min(n,m).
The source degree equals n+m−2r. The explicitly constructed normalized
maps have orthogonal images and their dimensions sum to (n+1)(m+1).
-/

noncomputable section
namespace Foundations.Spin

/-- The full admissible range of Clebsch–Gordan summands. -/
abbrev CGIndex (n m : ℕ) := Fin (min n m + 1)

/-- Doubled spin of an admissible summand. -/
def cgDegree (n m : ℕ) (r : CGIndex n m) : ℕ := (n - r.val) + (m - r.val)

theorem cgIndex_le_left (n m : ℕ) (r : CGIndex n m) : r.val ≤ n :=
  (Nat.le_of_lt_succ r.isLt).trans (Nat.min_le_left n m)

theorem cgIndex_le_right (n m : ℕ) (r : CGIndex n m) : r.val ≤ m :=
  (Nat.le_of_lt_succ r.isLt).trans (Nat.min_le_right n m)

/-- The summand degree has the required physical spin formula. -/
theorem cgDegree_eq (n m : ℕ) (r : CGIndex n m) : cgDegree n m r = n + m - 2 * r.val := by
  have h0 := cgIndex_le_left n m r
  have h1 := cgIndex_le_right n m r
  dsimp [cgDegree]
  omega

/-- Distinct admissible indices give distinct spin types. -/
theorem cgDegree_injective (n m : ℕ) : Function.Injective (cgDegree n m) := by
  intro r s h
  apply Fin.ext
  have hr0 := cgIndex_le_left n m r
  have hr1 := cgIndex_le_right n m r
  have hs0 := cgIndex_le_left n m s
  have hs1 := cgIndex_le_right n m s
  dsimp [cgDegree] at h
  omega

/-- Equality transport between bidegree Hilbert spaces. -/
def biPolyDegreeCast {n m n' m' : ℕ} (hn : n = n') (hm : m = m') :
    BiPolySpin n m ≃ₗᵢ[ℂ] BiPolySpin n' m' := by
  subst n'
  subst m'
  exact LinearIsometryEquiv.refl ℂ _

theorem biPolyDegreeCast_intertwines {n m n' m' : ℕ} (hn : n = n') (hm : m = m')
    (g : SU2) (v : BiPolySpin n m) :
    biPolyDegreeCast hn hm (biPolySpinRep n m g v) =
      biPolySpinRep n' m' g (biPolyDegreeCast hn hm v) := by
  subst n'
  subst m'
  rfl

/-- The constructed isometric summand map for every admissible r. -/
def cgSummand (n m : ℕ) (r : CGIndex n m) : SpinSpace (cgDegree n m r) →ₗᵢ[ℂ] BiPolySpin n m :=
  (biPolyDegreeCast (Nat.sub_add_cancel (cgIndex_le_left n m r))
    (Nat.sub_add_cancel (cgIndex_le_right n m r))).toLinearIsometry.comp
      (cgPolynomialIsometry (n - r.val) (m - r.val) r.val)

/-- Every normalized summand intertwines the SU(2) actions. -/
theorem cgSummand_intertwines (n m : ℕ) (r : CGIndex n m) (g : SU2)
    (v : SpinSpace (cgDegree n m r)) :
    cgSummand n m r (spinRep (cgDegree n m r) g v) =
      biPolySpinRep n m g (cgSummand n m r v) := by
  change biPolyDegreeCast _ _
    (cgPolynomialIsometry (n - r.val) (m - r.val) r.val (spinRep _ g v)) = _
  rw [cgPolynomialIsometry_intertwines, biPolyDegreeCast_intertwines]
  rfl

/-- Each summand bundled as a group intertwiner. -/
def cgSummandIntertwiner (n m : ℕ) (r : CGIndex n m) :
    Representation.IntertwiningMap (spinRep (cgDegree n m r)) (biPolySpinRep n m) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap (spinRep (cgDegree n m r)) (biPolySpinRep n m)
    (cgSummand n m r).toLinearMap (cgSummand_intertwines n m r)

/-- Distinct constructed spin summands are orthogonal in the invariant Hilbert metric. -/
theorem cgSummand_orthogonal (n m : ℕ) (r s : CGIndex n m) (hrs : r ≠ s)
    (v : SpinSpace (cgDegree n m r)) (w : SpinSpace (cgDegree n m s)) :
    inner ℂ (cgSummand n m r v) (cgSummand n m s w) = 0 := by
  exact spinIntertwiner_inner_eq_zero ((cgDegree_injective n m).ne hrs)
    (biPolySpinRep n m) (biPolySpinRep_inner n m)
    (cgSummandIntertwiner n m r) (cgSummandIntertwiner n m s) v w

/-- The arithmetic identity behind the dimension count of the decomposition. -/
theorem cgDimension_sum_range (n m : ℕ) :
    (∑ r ∈ Finset.range (min n m + 1), ((n - r) + (m - r) + 1)) = (n + 1) * (m + 1) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.succ_min_succ, Nat.succ_add, Finset.sum_range_succ']
      simp only [Nat.add_sub_add_right, Nat.sub_zero]
      rw [ih]
      ring

/-- Summand dimensions add to the full physical tensor dimension. -/
theorem cgDimension_sum (n m : ℕ) :
    (∑ r : CGIndex n m, (cgDegree n m r + 1)) = (n + 1) * (m + 1) := by
  change (∑ r : Fin (min n m + 1), (n - r.val + (m - r.val) + 1)) = _
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => n - r + (m - r) + 1)]
  exact cgDimension_sum_range n m

end Foundations.Spin
