/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.Representation.Unitary

/-! # Joint continuity of the physical spin action

In elementary tensor coordinates the action has
entries ∏_i g[s_i,t_i]. Finite sums and products give joint continuity;
the polynomial intertwining transports it to physical coordinates.
-/

noncomputable section
open Module WithLp
namespace Foundations.Spin

theorem spinTensorAction_basis_coordinates (n : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ)
    (t s : Fin n → Fin 2) :
    spinTensorCoordinates n (spinTensorAction n g (spinTensorBasis n t)) s =
      ∏ i, g (s i) (t i) := by
  simp only [spinTensorBasis, Basis.piTensorProduct_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, spinTensorAction_tprod, spinTensorCoordinates_tprod]
  apply Finset.prod_congr rfl
  intro i _
  simp [Matrix.toLpLin_apply]

/-- The exact finite tensor matrix entries, including the empty product. -/
theorem spinTensorAction_coordinates (n : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ)
    (v : SpinTensor n) (s : Fin n → Fin 2) :
    spinTensorCoordinates n (spinTensorAction n g v) s =
      ∑ t : Fin n → Fin 2, spinTensorCoordinates n v t * ∏ i, g (s i) (t i) := by
  have hh := (spinTensorBasis n).sum_repr v
  conv_lhs => rw [← hh]
  simp only [map_sum, WithLp.ofLp_sum, Finset.sum_apply, map_smul, PiLp.smul_apply,
    spinTensorAction_basis_coordinates, smul_eq_mul]
  rfl

/-- Joint continuity of the finite tensor action in its matrix and vector. -/
theorem spinTensorAction_continuous (n : ℕ) :
    Continuous (fun x : Matrix (Fin 2) (Fin 2) ℂ × SpinTensor n => spinTensorAction n x.1 x.2) := by
  have hc : Continuous (fun x : Matrix (Fin 2) (Fin 2) ℂ × SpinTensor n =>
      spinTensorCoordinates n (spinTensorAction n x.1 x.2)) := by
    have he : (fun x : Matrix (Fin 2) (Fin 2) ℂ × SpinTensor n =>
        spinTensorCoordinates n (spinTensorAction n x.1 x.2)) = fun x => toLp 2 fun s =>
          ∑ t : Fin n → Fin 2, spinTensorCoordinates n x.2 t * ∏ i, x.1 (s i) (t i) := by
      funext x
      ext s
      exact spinTensorAction_coordinates n x.1 x.2 s
    rw [he]
    apply (PiLp.continuous_toLp 2 (fun _ : Fin n → Fin 2 => ℂ)).comp
    apply continuous_pi
    intro s
    apply continuous_finsetSum
    intro t _
    apply Continuous.mul
    · exact (PiLp.continuous_apply 2 (fun _ : Fin n → Fin 2 => ℂ) t).comp
        ((spinTensorCoordinates n).toLinearMap.continuous_of_finiteDimensional.comp continuous_snd)
    · apply continuous_finsetProd
      intro i _
      fun_prop
  have hh : Continuous (fun x : Matrix (Fin 2) (Fin 2) ℂ × SpinTensor n =>
      (spinTensorCoordinates n).symm (spinTensorCoordinates n (spinTensorAction n x.1 x.2))) :=
    (spinTensorCoordinates n).symm.toLinearMap.continuous_of_finiteDimensional.comp hc
  simpa only [LinearEquiv.symm_apply_apply] using hh

/-- Physical vectors identified with their symmetric tensor coordinates. -/
def physicalTensorModel (n : ℕ) : SpinSpace n ≃ₗᵢ[ℂ] symmetricTensors n :=
  (symmetricWeightBasis n).repr.symm

theorem tensorPolynomialMap_physicalTensorModel (n : ℕ) (v : SpinSpace n) :
    tensorPolynomialMap n (physicalTensorModel n v : SpinTensor n) = polynomialModel n v := by
  rw [← tensorPolynomialIsometry_apply]
  change polynomialModel n ((symmetricWeightBasis n).repr ((symmetricWeightBasis n).repr.symm v)) = _
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem spinRep_eq_tensor_action (n : ℕ) (g : SU2) (v : SpinSpace n) :
    spinRep n g v = polySpinCoordinates n
      (tensorPolynomialMap n (spinTensorAction n g.val (physicalTensorModel n v : SpinTensor n))) := by
  rw [tensorPolynomialMap_intertwines, tensorPolynomialMap_physicalTensorModel]
  rfl

/-- Joint continuity of the constructed physical SU(2) representation. -/
theorem spinRep_continuous (n : ℕ) :
    Continuous (fun x : SU2 × SpinSpace n => spinRep n x.1 x.2) := by
  have hp : Continuous (fun x : SU2 × SpinSpace n =>
      (x.1.val, (physicalTensorModel n x.2 : SpinTensor n))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp ((physicalTensorModel n).continuous.comp continuous_snd))
  have ht := (spinTensorAction_continuous n).comp hp
  have hm := (tensorPolynomialMap n).continuous_of_finiteDimensional.comp ht
  have hc := (polySpinCoordinates n).toLinearMap.continuous_of_finiteDimensional.comp hm
  change Continuous (fun x : SU2 × SpinSpace n => polySpinCoordinates n
    (tensorPolynomialMap n (spinTensorAction n x.1.val (physicalTensorModel n x.2 : SpinTensor n)))) at hc
  simpa only [spinRep_eq_tensor_action] using hc

end Foundations.Spin
