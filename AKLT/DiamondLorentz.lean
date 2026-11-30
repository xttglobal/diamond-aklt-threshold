/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondSource
import AKLT.DiamondBoost

/-! The real sphere maps used for constant bond sources on a bipartite torus. -/
namespace AKLT.DiamondLorentz
open DiamondStars Real
open scoped InnerProductSpace
noncomputable section

def D (i : Fin 3) (b : ℝ) (s : Spin) := cosh b+s.val i*sinh b
def component (i : Fin 3) (b : ℝ) (s : Spin) (j : Fin 3) :=
  if j=i then s.val i*cosh b+sinh b else s.val j

theorem Dpos (i : Fin 3) (b : ℝ) (s : Spin) : 0<D i b s := by
  have h := abs_le.mp (DiamondSource.coord_bound s i)
  have he := Real.cosh_add_sinh b
  have hf := Real.cosh_sub_sinh b
  by_cases hx : s.val i = -1
  · simp only [D,hx,neg_one_mul,←sub_eq_add_neg,hf]; exact Real.exp_pos _
  have hx' := lt_of_le_of_ne h.1 (Ne.symm hx)
  have hp := mul_pos (by linarith only [hx'] : 0<1+s.val i) (Real.exp_pos b)
  have hq := mul_nonneg (by linarith : 0≤1-s.val i) (Real.exp_pos (-b)).le
  rw [←he] at hp
  rw [←hf] at hq
  unfold D
  linarith

theorem component_sq (i : Fin 3) (b : ℝ) (s : Spin) :
    (∑ j, component i b s j ^ 2) = D i b s ^ 2 := by
  have hs := EuclideanSpace.real_norm_sq_eq s.val
  rw [mem_sphere_zero_iff_norm.mp s.property,Fin.sum_univ_three] at hs
  have h (x : ℝ) : (x*cosh b+sinh b)^2-(cosh b+x*sinh b)^2=x^2-1 := by
    linear_combination (x^2-1)*Real.cosh_sq_sub_sinh_sq b
  fin_cases i <;> simp [Fin.sum_univ_three,component,D] <;> linarith [h (s.val 0),h (s.val 1),h (s.val 2)]

def boost (i : Fin 3) (b : ℝ) (s : Spin) : Spin :=
  ⟨WithLp.toLp 2 (fun j => component i b s j / D i b s), by
    apply mem_sphere_zero_iff_norm.mpr
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [WithLp.ofLp_toLp,div_pow,←Finset.sum_div,component_sq]
    field_simp [(Dpos i b s).ne']⟩

theorem boost_apply (i : Fin 3) (b : ℝ) (s : Spin) (j : Fin 3) :
    (boost i b s).val j=component i b s j / D i b s := rfl

theorem continuous_D (i : Fin 3) (b : ℝ) : Continuous (D i b) := by unfold D; fun_prop

theorem continuous_boost (i : Fin 3) (b : ℝ) : Continuous (boost i b) := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro j
  apply Continuous.div₀ _ (continuous_D i b) (fun s => (Dpos i b s).ne')
  by_cases h : j=i <;> simp only [component,h,if_true,if_false] <;> fun_prop

theorem kernel_transform (i : Fin 3) (b : ℝ) (s t : Spin) :
    D i b s * D i (-b) t * kernel (boost i b s) (boost i (-b) t) = kernel s t := by
  have h (x y : ℝ) : (cosh b+x*sinh b)*(cosh b-y*sinh b)+
      (x*cosh b+sinh b)*(y*cosh b-sinh b)=1+x*y := by
    linear_combination (1+x*y)*Real.cosh_sq_sub_sinh_sq b
  have hd := (Dpos i b s).ne'
  have he := (Dpos i (-b) t).ne'
  simp only [kernel,PiLp.inner_apply,Real.inner_apply,boost_apply,Fin.sum_univ_three]
  field_simp [hd,he]
  fin_cases i <;> simp [component,D,Real.cosh_neg,Real.sinh_neg] <;>
    first | linear_combination h (s.val 0) (t.val 0) |
      linear_combination h (s.val 1) (t.val 1) | linear_combination h (s.val 2) (t.val 2)

theorem source_transform (δ : ℝ) (i : Fin 3) (b : ℝ) (s : Spin) :
    D i b s * DiamondGibbs.denominator δ (boost i b s) =
      cosh δ * DiamondSource.denominator (tanh δ) i s b := by
  rw [DiamondSource.normalized_denominator]
  unfold DiamondSource.denominator DiamondSource.base DiamondSource.accel DiamondSource.slope
  rw [boost_apply]
  field_simp [(Dpos i b s).ne']
  fin_cases i <;> simp [component,D,DiamondSource.axial] <;> ring

end
end AKLT.DiamondLorentz
