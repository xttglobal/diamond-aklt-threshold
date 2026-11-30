/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.BracketKernel

/-! Pair Hamiltonians for arbitrary integral bond multiplicity. All spin
sectors use the normalized Hilbert-space Clebsch–Gordan summands. -/

noncomputable section
namespace AKLT.DiamondBond

open Foundations.Spin
open scoped InnerProductSpace

def sector (n : ℕ) (r : CGIndex n n) :=
  (cgPhysicalSummand n n r).toLinearMap.range.starProjection

theorem sector_summand (n : ℕ) (r s : CGIndex n n) (w : SpinSpace (cgDegree n n s)) :
    sector n r (cgPhysicalSummand n n s w) =
      if s = r then cgPhysicalSummand n n s w else 0 := by
  by_cases h : s = r
  · subst s
    rw [if_pos rfl]
    exact ((cgPhysicalSummand n n _).toLinearMap.range.starProjection_eq_self_iff).mpr ⟨w,rfl⟩
  · rw [if_neg h]
    apply ((cgPhysicalSummand _ _ r).toLinearMap.range.starProjection_apply_eq_zero_iff).mpr
    apply ((cgPhysicalSummand _ _ r).toLinearMap.range.mem_orthogonal' _).mpr
    rintro _ ⟨u,rfl⟩
    exact cgPhysicalSummand_orthogonal n n s r h w u

/-- For physical spin n/2 at each endpoint, the projector on pair spin
n-r enters with coefficient one precisely when r < M. -/
def forbidden (n M : ℕ) : SpinPair n n →L[ℂ] SpinPair n n :=
  ∑ r : CGIndex n n with r.val < M, sector n r

theorem forbidden_summand (n M : ℕ) (s : CGIndex n n) (w : SpinSpace (cgDegree n n s)) :
    forbidden n M (cgPhysicalSummand n n s w) =
      if s.val < M then cgPhysicalSummand n n s w else 0 := by
  simp [forbidden, sector_summand]

/-- In diamond the allowed physical pair spins are exactly J ≤ 3M. -/
theorem diamond_forbidden_iff (M : ℕ) (r : CGIndex (4*M) (4*M)) :
    r.val < M ↔ 3*M < 4*M-r.val ∧ 4*M-r.val ≤ 4*M := by omega

theorem diamond_sector_degree (M : ℕ) (r : CGIndex (4*M) (4*M)) :
    cgDegree (4*M) (4*M) r = 2 * (4*M - r.val) := by simp [cgDegree, two_mul]

def bracketMap (d M : ℕ) : BiPolySpin d d →ₗ[ℂ] SpinPair (d+M) (d+M) :=
  (biPolyTensorModel (d+M) (d+M)).symm.toLinearMap.comp (spinBracketMultiply d d M)

private theorem sector_bracket (d M : ℕ) (r : CGIndex (d+M) (d+M)) (hr : r.val < M)
    (p : BiPolySpin d d) : sector (d+M) r (bracketMap d M p) = 0 := by
  apply ((cgPhysicalSummand _ _ r).toLinearMap.range.starProjection_apply_eq_zero_iff).mpr
  apply ((cgPhysicalSummand _ _ r).toLinearMap.range.mem_orthogonal' _).mpr
  rintro _ ⟨w,rfl⟩
  rw [← (biPolyTensorModel (d+M) (d+M)).inner_map_map]
  change inner ℂ ((biPolyTensorModel (d+M) (d+M)) ((biPolyTensorModel _ _).symm
    (spinBracketMultiply d d M p))) ((biPolyTensorModel _ _) ((biPolyTensorModel _ _).symm
    (cgSummand _ _ r w))) = 0
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  conv_lhs => lhs; rw [← cgSummand_sum d d p, map_sum]
  rw [sum_inner]
  apply Finset.sum_eq_zero
  intro s _
  let L := (spinBracketMultiply d d M).comp (cgSummand d d s).toLinearMap
  let T := LinearMap.intertwiningMap_of_isIntertwiningMap (spinRep (cgDegree d d s))
    (biPolySpinRep (d+M) (d+M)) L (by
      intro g v
      change spinBracketMultiply d d M (cgSummand d d s (spinRep _ g v)) = _
      rw [cgSummand_intertwines, spinBracketMultiply_intertwines]
      rfl)
  have hdeg : cgDegree d d s ≠ cgDegree (d+M) (d+M) r := by
    simp only [cgDegree]
    omega
  exact spinIntertwiner_inner_eq_zero hdeg _ (biPolySpinRep_inner _ _) T
    (cgSummandIntertwiner _ _ r) _ w

theorem forbidden_bracket (d M : ℕ) (p : BiPolySpin d d) :
    forbidden (d+M) M (bracketMap d M p) = 0 := by
  rw [forbidden, sum_apply]
  exact Finset.sum_eq_zero fun r hr => sector_bracket d M r (Finset.mem_filter.mp hr).2 p

private theorem cast_val {a b c d : ℕ} (h : a=c) (h' : b=d) (p : BiPolySpin a b) :
    (biPolyDegreeCast h h' p).val = p.val := by subst c; subst d; rfl

private theorem allowed_in_range (d M : ℕ) (s : CGIndex (d+M) (d+M)) (hs : M ≤ s.val)
    (w : SpinSpace (cgDegree (d+M) (d+M) s)) :
    cgPhysicalSummand _ _ s w ∈ (bracketMap d M).range := by
  let b := d+M-s.val
  have hle := cgIndex_le_left (d+M) (d+M) s
  have hb : b + (s.val-M) = d := by dsimp [b]; omega
  let p := normalizedSpinPolarization b b (polynomialModel (b+b) w)
  let c : ℂ := (cgHighestNorm b b s.val : ℂ)⁻¹
  refine ⟨biPolyDegreeCast hb hb (spinBracketMultiply b b (s.val-M) (c • p)), ?_⟩
  apply (biPolyTensorModel (d+M) (d+M)).injective
  change (biPolyTensorModel _ _) ((biPolyTensorModel _ _).symm _) =
    (biPolyTensorModel _ _) ((biPolyTensorModel _ _).symm _)
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  apply Subtype.ext
  change spinBracket ^ M * (biPolyDegreeCast hb hb _).val = (biPolyDegreeCast _ _ _).val
  rw [cast_val, cast_val]
  change spinBracket ^ M * (spinBracket ^ (s.val-M) * (c • p.val)) =
    c • (spinBracket ^ s.val * p.val)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hs, mul_smul_comm]

theorem kernel_eq_bracket_range (d M : ℕ) :
    (forbidden (d+M) M).ker = (bracketMap d M).range := by
  apply le_antisymm
  · intro v hv
    have hz : ∑ s : CGIndex (d+M) (d+M),
        (if s.val < M then cgPhysicalSummand _ _ s (clebschGordan _ _ v s) else 0) = 0 := by
      change forbidden (d+M) M v = 0 at hv
      conv at hv => lhs; arg 2; rw [← cgPhysicalSummand_sum _ _ v]
      simpa only [map_sum, forbidden_summand] using hv
    have split : v = (∑ s : CGIndex (d+M) (d+M), if s.val < M then
        cgPhysicalSummand _ _ s (clebschGordan _ _ v s) else 0) + ∑ s : CGIndex (d+M) (d+M),
        (if s.val < M then 0 else cgPhysicalSummand _ _ s (clebschGordan _ _ v s)) := by
      refine (cgPhysicalSummand_sum _ _ v).symm.trans ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
    rw [split, hz, zero_add]
    apply Submodule.sum_mem
    intro s _
    split_ifs with h
    · exact Submodule.zero_mem _
    · exact allowed_in_range d M s (by omega) _
  · rintro _ ⟨p,rfl⟩
    exact forbidden_bracket d M p

end AKLT.DiamondBond
