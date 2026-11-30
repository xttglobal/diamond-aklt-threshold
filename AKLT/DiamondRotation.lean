/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondStars

/-! Invariance of the exact surface probability used by the Gibbs model.
The proof transports the radial sector in the definition of surface area
by the ambient orthogonal map. -/
namespace AKLT.DiamondRotation
open MeasureTheory DiamondStars Set
open scoped Pointwise
noncomputable section

def act (U : Space ≃ₗᵢ[ℝ] Space) (s : Spin) : Spin :=
  ⟨U s.val, mem_sphere_zero_iff_norm.mpr (by rw [U.norm_map, mem_sphere_zero_iff_norm.mp s.property])⟩

theorem act_continuous (U : Space ≃ₗᵢ[ℝ] Space) : Continuous (act U) :=
  (U.continuous.comp continuous_subtype_val).subtype_mk _

theorem preserving (U : Space ≃ₗᵢ[ℝ] Space) : MeasurePreserving (act U) area area := by
  have hmeas := (act_continuous U).measurable
  refine ⟨hmeas,?_⟩
  ext A hA
  rw [Measure.map_apply hmeas hA, area, Measure.smul_apply, Measure.smul_apply,
    Measure.toSphere_apply' _ (hmeas hA), Measure.toSphere_apply' _ hA]
  congr 2
  let cone (S : Set Spin) : Set Space := Ioo (0:ℝ) 1 • (Subtype.val '' S)
  have pre : cone ((act U) ⁻¹' A) = U ⁻¹' cone A := by
    ext x
    constructor
    · rintro ⟨t,ht,_,⟨s,hs,rfl⟩,rfl⟩
      exact ⟨t,ht,_,⟨act U s,hs,rfl⟩, (U.map_smul t s.val).symm⟩
    · rintro ⟨t,ht,_,⟨s,hs,rfl⟩,h⟩
      refine ⟨t,ht,_,⟨act U.symm s,?_,rfl⟩,?_⟩
      · have hh : act U (act U.symm s) = s := Subtype.ext (U.apply_symm_apply _)
        change act U (act U.symm s) ∈ A
        rwa [hh]
      · apply U.injective
        simpa [act] using h
  change volume (cone ((act U) ⁻¹' A)) = volume (cone A)
  rw [pre]
  exact U.measurePreserving.measure_preimage_emb U.toHomeomorph.measurableEmbedding _

end
end AKLT.DiamondRotation
