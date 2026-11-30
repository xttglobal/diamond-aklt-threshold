/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondGibbs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Real derivatives of the biased boost source in all three spin
directions. The sum of site curvatures has an explicit uniform upper
bound as the common field is removed. -/
namespace AKLT.DiamondSource
open DiamondStars Real
noncomputable section
def axial (i : Fin 3) : ℝ := if i=2 then 1 else 0
def base (k : ℝ) (s : Spin) := 1-k*s.val 2
def slope (k : ℝ) (i : Fin 3) (s : Spin) := s.val i-k*axial i
def accel (k : ℝ) (i : Fin 3) (s : Spin) := 1-k*axial i*s.val i
def denominator (k : ℝ) (i : Fin 3) (s : Spin) (b : ℝ) :=
  base k s + (cosh b-1)*accel k i s + sinh b*slope k i s
def velocity (k : ℝ) (i : Fin 3) (s : Spin) (b : ℝ) :=
  sinh b*accel k i s + cosh b*slope k i s
def Y (k : ℝ) (i : Fin 3) (s : Spin) := slope k i s/base k s
def J (a k : ℝ) (i : Fin 3) (s : Spin) := a*(accel k i s/base k s-(Y k i s)^2)

theorem coord_bound (s : Spin) (i : Fin 3) : |s.val i|≤1 := by
  simpa only [Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp s.property] using PiLp.norm_apply_le s.val i
theorem base_lower {k : ℝ} (hk : 0≤k) (s : Spin) : 1-k≤base k s := by
  unfold base
  exact sub_le_sub_left (mul_le_of_le_one_right hk ((abs_le.mp (coord_bound s 2)).2)) _

theorem normalized_denominator (δ : ℝ) (s : Spin) :
    DiamondGibbs.denominator δ s=cosh δ*base (tanh δ) s := by
  simp only [DiamondGibbs.denominator,base,tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos δ).ne']
  simp [Real.cosh_eq,Real.sinh_eq]
  <;> ring

theorem dden (k : ℝ) (i : Fin 3) (s : Spin) (b : ℝ) :
    HasDerivAt (denominator k i s) (velocity k i s b) b := by
  unfold velocity
  rw [←zero_add (sinh b * accel k i s)]
  exact
    (((hasDerivAt_const b (base k s)).add (((Real.hasDerivAt_cosh b).sub_const 1).mul_const
      (accel k i s))).add ((Real.hasDerivAt_sinh b).mul_const (slope k i s)))

theorem dvel (k : ℝ) (i : Fin 3) (s : Spin) (b : ℝ) :
    HasDerivAt (velocity k i s) (cosh b*accel k i s+sinh b*slope k i s) b :=
  ((Real.hasDerivAt_sinh b).mul_const _).add ((Real.hasDerivAt_cosh b).mul_const _)

def logSource (a k : ℝ) (i : Fin 3) (s : Spin) (b : ℝ) := -a*log (denominator k i s b)
def logVelocity (a k : ℝ) (i : Fin 3) (s : Spin) (b : ℝ) :=
  -a*(velocity k i s b/denominator k i s b)

theorem first_at {k : ℝ} (a : ℝ) (i : Fin 3) (s : Spin) (b : ℝ) (h : denominator k i s b≠0) :
    HasDerivAt (logSource a k i s) (logVelocity a k i s b) b :=
  ((dden k i s b).log h).const_mul _

theorem at_zero {k : ℝ} (hk : 0≤k) (hk' : k<1) (a : ℝ) (i : Fin 3) (s : Spin) :
    HasDerivAt (logSource a k i s) (-a*Y k i s) 0 ∧
    HasDerivAt (logVelocity a k i s) (-J a k i s) 0 := by
  have hd := (sub_pos.mpr hk').trans_le (base_lower hk s)
  have hn : denominator k i s 0≠0 := by simpa [denominator] using hd.ne'
  refine ⟨by simpa [logVelocity,denominator,velocity,Y] using first_at a i s 0 hn,?_⟩
  have H := (((dvel k i s 0).div (dden k i s 0) hn).const_mul (-a))
  apply H.congr_deriv
  simp only [Real.cosh_zero,Real.sinh_zero,one_mul,zero_mul,add_zero,zero_add,denominator,
    velocity,sub_self,J,Y]
  field_simp [hd.ne']
  <;> ring

theorem corrected_height {k : ℝ} (hk : 0≤k) (hk' : k<1) (i : Fin 3) (s : Spin) :
    |Y k i s-s.val i| ≤ 2*k/(1-k) := by
  have d := (sub_pos.mpr hk').trans_le (base_lower hk s)
  have he : Y k i s-s.val i = k*(s.val i*s.val 2-axial i)/base k s := by
    unfold Y slope
    field_simp [d.ne']
    unfold base
    ring
  have hax : |axial i|≤1 := by unfold axial; split <;> norm_num
  have hprod : |s.val i*s.val 2|≤1 := by
    rw [abs_mul]; simpa using mul_le_mul (coord_bound s i) (coord_bound s 2) (abs_nonneg _) zero_le_one
  have hdiff : |s.val i*s.val 2-axial i|≤2 :=
    (abs_sub _ _).trans (by linarith)
  rw [he,abs_div,abs_mul,abs_of_nonneg hk,abs_of_pos d]
  exact div_le_div₀ (by positivity) (by linarith [mul_le_mul_of_nonneg_left hdiff hk])
    (sub_pos.mpr hk') (base_lower hk s)

theorem sum_curvatures {k a : ℝ} (hk : 0≤k) (hk' : k<1) (ha : 0≤a) (s : Spin) :
    (∑ i : Fin 3, J a k i s) ≤ 2*a/(1-k) := by
  have h := EuclideanSpace.real_norm_sq_eq s.val
  rw [mem_sphere_zero_iff_norm.mp s.property,Fin.sum_univ_three] at h
  have d := (sub_pos.mpr hk').trans_le (base_lower hk s)
  have e : (∑ i : Fin 3, J a k i s) =
      2*a/base k s-a*k^2*(1-(s.val 2)^2)/(base k s)^2 := by
    simp [Fin.sum_univ_three,J,Y,slope,accel,axial]
    field_simp [d.ne']
    unfold base
    linear_combination a * h
  have hz := abs_le.mp (coord_bound s 2)
  have hnn : 0≤1-(s.val 2)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (by linarith : 0≤1+s.val 2)]
  rw [e]
  exact (sub_le_self _ (by positivity)).trans (div_le_div_of_nonneg_left (by positivity)
    (sub_pos.mpr hk') (base_lower hk s))

end
end AKLT.DiamondSource
