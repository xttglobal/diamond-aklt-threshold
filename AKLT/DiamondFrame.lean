/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondSpinor
import AKLT.DiamondHeight

/-! A Borel choice of normalized spinor over every measured direction,
including the south pole. The rank-one matrix entries are continuous. -/
namespace AKLT.DiamondFrame
open MeasureTheory DiamondStars DiamondSpinor
open scoped ComplexConjugate
noncomputable section

def t (s : Spin) : ℝ := (1+s.val 2)/2
def h (s : Spin) : ℂ := (⟨s.val 0,s.val 1⟩ : ℂ)/2
theorem trange (s : Spin) : t s ∈ Set.Icc (0:ℝ) 1 := by
  have hc := PiLp.norm_apply_le s.val (2 : Fin 3)
  rw [mem_sphere_zero_iff_norm.mp s.property, Real.norm_eq_abs, abs_le] at hc
  unfold t
  constructor <;> linarith
theorem cross_norm (s : Spin) : Complex.normSq (h s) = t s * (1-t s) := by
  have he := EuclideanSpace.real_norm_sq_eq s.val
  rw [mem_sphere_zero_iff_norm.mp s.property,Fin.sum_univ_three] at he
  simp [h,t,Complex.normSq_apply,Complex.div_ofNat_re,Complex.div_ofNat_im]
  nlinarith [he]

def frame (s : Spin) : Spinor :=
  ![(Real.sqrt (t s):ℂ), if t s=0 then 1 else h s/(Real.sqrt (t s):ℂ)]

theorem frame_entries (s : Spin) :
    Complex.normSq (frame s 0)=t s ∧ Complex.normSq (frame s 1)=1-t s ∧
    conj (frame s 0)*frame s 1=h s := by
  have hn := Real.sq_sqrt (trange s).1
  have hc := cross_norm s
  simp only [frame,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
    Complex.conj_ofReal,Complex.normSq_ofReal,← sq]
  refine ⟨hn,?_⟩
  by_cases hz : t s=0
  · have hh : h s=0 := Complex.normSq_eq_zero.mp (by rw [hc,hz]; ring)
    simp [hz,hh]
  · have hr : (Real.sqrt (t s):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (lt_of_le_of_ne (trange s).1 (Ne.symm hz))).ne'
    simp only [if_neg hz, map_div₀,Complex.normSq_ofReal,←sq,hn,hc]
    exact ⟨by field_simp,by field_simp⟩

theorem frame_unit (s : Spin) : mass (frame s)=1 := by
  rw [mass,(frame_entries s).1,(frame_entries s).2.1]; ring

theorem frame_dir (s : Spin) : direction (frame s) (frame_unit s)=s := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [direction,vector,(frame_entries s).1,(frame_entries s).2.1,
    (frame_entries s).2.2,t,h,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring

theorem t_continuous : Continuous t := by unfold t; fun_prop
theorem h_continuous : Continuous h := by
  have H := Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous (fun s : Spin => (s.val 0,s.val 1)) by fun_prop)
  exact H.div_const _

theorem frame_measurable : Measurable frame := by
  apply measurable_pi_lambda
  intro i
  fin_cases i
  · exact Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.comp t_continuous).measurable
  · apply Measurable.ite (measurableSet_eq_fun t_continuous.measurable measurable_const)
      measurable_const
    exact h_continuous.measurable.div (Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp t_continuous)).measurable

theorem uniform (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ s, f (t s) ∂area) = ∫ x : ℝ in 0..1, f x := by
  have H := DiamondHeight.uniform_height 2 (fun z => f ((1+z)/2)) (by fun_prop)
  have h' := intervalIntegral.integral_comp_mul_add (a := (-1:ℝ)) (b := 1) f
    (c := (1/2:ℝ)) (by norm_num) (1/2:ℝ)
  change (∫ s, f (t s) ∂area) = _ at H
  rw [H]
  have e (z : ℝ) : (1+z)/2 = 1/2*z+1/2 := by ring
  simp_rw [e]
  rw [h']
  norm_num <;> ring

end
end AKLT.DiamondFrame
