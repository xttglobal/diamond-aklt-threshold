/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondLorentz
import AKLT.DiamondAzimuth
import AKLT.DiamondFrame
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Order.ProjIcc

/-! The Jacobian of a boost on normalized spherical area for an arbitrary
continuous observable, including observables depending on the azimuth. -/
namespace AKLT.DiamondBoostArea
open MeasureTheory DiamondStars DiamondLorentz DiamondRotation
noncomputable section

local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩
private def haar : Measure Circle := Measure.haarMeasure ⊤
private instance : haar.IsHaarMeasure := by unfold haar; infer_instance
private instance : IsProbabilityMeasure haar := ⟨Measure.haarMeasure_self⟩
private def turn (u : Circle) := act (DiamondAzimuth.rotate u u.norm_coe)

private theorem turn_eq (u : Circle) (s : Spin) : (turn u s).val =
    WithLp.toLp 2 ![(u:ℂ).re*s.val 0-(u:ℂ).im*s.val 1,
      (u:ℂ).im*s.val 0+(u:ℂ).re*s.val 1,s.val 2] := rfl

private theorem turn_cont : Continuous (fun q : Circle × Spin => turn q.1 q.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun q : Circle × Spin => WithLp.toLp 2 ![_,_,_])
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro j
  fin_cases j <;> simp <;> fun_prop

private theorem turn_mul (u v : Circle) (s : Spin) : turn u (turn v s)=turn (u*v) s := by
  apply Subtype.ext
  ext j
  fin_cases j <;> simp [turn_eq,Complex.mul_re,Complex.mul_im] <;> ring

private def orbit (f : C(Spin,ℝ)) (s : Spin) := ∫ u, f (turn u s) ∂haar

private theorem orbit_cont (f : C(Spin,ℝ)) : Continuous (orbit f) := by
  have swap : Continuous (Prod.swap : Spin × Circle → Circle × Spin) := continuous_swap
  have joint := (f.continuous.comp turn_cont).comp swap
  let F (s : Spin) (u : Circle) := f (turn u s)
  have hF : Continuous F.uncurry := joint
  have h := continuous_parametric_integral_of_continuous (μ := haar) hF (isCompact_univ (X := Circle))
  change Continuous (fun s : Spin => ∫ u : Circle, f (turn u s) ∂haar)
  simpa only [F,Measure.restrict_univ] using h

private theorem orbit_invariant (f : C(Spin,ℝ)) (u : Circle) (s : Spin) :
    orbit f (turn u s)=orbit f s := by
  simp only [orbit,turn_mul]
  exact integral_mul_right_eq_self (μ := haar) (fun v => f (turn v s)) u

private theorem orbit_integral (f : C(Spin,ℝ)) : (∫ s, orbit f s ∂area)=∫ s, f s ∂area := by
  have hc := f.continuous.comp (turn_cont.comp continuous_swap)
  unfold orbit
  rw [integral_integral_swap (μ := area) (ν := haar) (f := fun s u => f (turn u s))
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have he (u : Circle) : (∫ s, f (turn u s) ∂area)=∫ s, f s ∂area := by
    let mp := preserving (DiamondAzimuth.rotate u u.norm_coe)
    exact (integral_map mp.measurable.aemeasurable f.continuous.aestronglyMeasurable).symm.trans
      (by rw [mp.map_eq])
  simp only [he,integral_const,probReal_univ,one_smul]

private abbrev UnitI := Set.Icc (0:ℝ) 1
private def clamp := Set.projIcc (0:ℝ) 1 zero_le_one
private def meridian (p : UnitI) : Spin :=
  ⟨WithLp.toLp 2 ![Real.sqrt (1-(2*p.val-1)^2),0,2*p.val-1], by
    apply mem_sphere_zero_iff_norm.mpr
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    have h := mul_nonneg p.property.1 (sub_nonneg.mpr p.property.2)
    simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,Real.sq_sqrt (by nlinarith : 0≤1-(2*p.val-1)^2)]⟩

private theorem meridian_cont : Continuous meridian := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro j
  fin_cases j <;> simp <;> fun_prop

private def axisAverage (f : C(Spin,ℝ)) (t : ℝ) := orbit f (meridian (clamp t))
private theorem axis_cont (f : C(Spin,ℝ)) : Continuous (axisAverage f) :=
  (orbit_cont f).comp (meridian_cont.comp continuous_projIcc)

private theorem orbit_height (f : C(Spin,ℝ)) (s : Spin) :
    orbit f s=axisAverage f (DiamondFrame.t s) := by
  let z : ℂ := ⟨s.val 0,s.val 1⟩
  let u := Circle.exp z.arg
  let p : UnitI := ⟨DiamondFrame.t s,DiamondFrame.trange s⟩
  have ht : 2*p.val-1=s.val 2 := by unfold p DiamondFrame.t; ring
  have hs := EuclideanSpace.real_norm_sq_eq s.val
  rw [mem_sphere_zero_iff_norm.mp s.property,Fin.sum_univ_three] at hs
  have hr : ‖z‖=Real.sqrt (1-(2*p.val-1)^2) := by
    rw [ht,←Real.sqrt_sq (norm_nonneg z)]
    congr 1
    rw [Complex.sq_norm]
    simp only [z,Complex.normSq_apply]
    nlinarith
  have eq := Complex.norm_mul_exp_arg_mul_I z
  have er := congrArg Complex.re eq
  have ei := congrArg Complex.im eq
  change ((‖z‖:ℂ)*(u:ℂ)).re=s.val 0 at er
  change ((‖z‖:ℂ)*(u:ℂ)).im=s.val 1 at ei
  simp only [Complex.re_ofReal_mul,Complex.im_ofReal_mul,hr] at er ei
  have hu : turn u (meridian p)=s := by
    apply Subtype.ext
    ext j
    fin_cases j
    · simpa [turn_eq,meridian,mul_comm] using er
    · simpa [turn_eq,meridian,mul_comm] using ei
    · exact ht
  unfold axisAverage clamp
  rw [Set.projIcc_of_mem _ (DiamondFrame.trange s)]
  change orbit f s=orbit f (meridian p)
  exact (congrArg (orbit f) hu.symm).trans (orbit_invariant f u (meridian p))

private theorem turn_boost (u : Circle) (b : ℝ) (s : Spin) :
    boost 2 b (turn u s)=turn u (boost 2 b s) := by
  apply Subtype.ext
  ext j
  fin_cases j <;> simp [turn_eq,boost_apply,component,D] <;> ring

private theorem height_after (b : ℝ) (s : Spin) :
    D 2 b s = DiamondBoost.D (Real.exp b) (Real.exp (-b)) (DiamondFrame.t s) ∧
    DiamondFrame.t (boost 2 b s) =
      DiamondBoost.project (Real.exp b) (Real.exp (-b)) (DiamondFrame.t s) := by
  have hd : D 2 b s = DiamondBoost.D (Real.exp b) (Real.exp (-b)) (DiamondFrame.t s) := by
    simp only [DiamondBoost.D,DiamondFrame.t,D,←Real.cosh_add_sinh b,←Real.cosh_sub_sinh b]; ring
  refine ⟨hd,?_⟩
  unfold DiamondBoost.project
  rw [←hd]
  simp only [DiamondFrame.t,boost_apply,component,if_true]
  field_simp [(Dpos 2 b s).ne']
  simp only [D,←Real.cosh_add_sinh]
  ring

private theorem axial_substitution (b : ℝ) (f : C(Spin,ℝ)) :
    (∫ s, (D 2 b s^2)⁻¹ * f (boost 2 b s) ∂area)=∫ s, f s ∂area := by
  let g : C(Spin,ℝ) := ⟨_,((continuous_D 2 b).pow 2 |>.inv₀ (fun s => pow_ne_zero _ (Dpos 2 b s).ne')).mul
    (f.continuous.comp (continuous_boost 2 b))⟩
  let G (t : ℝ) := (D 2 b (meridian (clamp t))^2)⁻¹ * axisAverage f
    (DiamondFrame.t (boost 2 b (meridian (clamp t))))
  have hc : Continuous G := (((continuous_D 2 b).comp (meridian_cont.comp continuous_projIcc)).pow 2
    |>.inv₀ (fun s => pow_ne_zero _ (Dpos 2 b _).ne')).mul
    ((axis_cont f).comp (DiamondFrame.t_continuous.comp ((continuous_boost 2 b).comp
      (meridian_cont.comp continuous_projIcc))))
  have eq (p : UnitI) : DiamondFrame.t (meridian p)=p.val := by simp [DiamondFrame.t,meridian] <;> ring
  have hG (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : G t =
      (DiamondBoost.D (Real.exp b) (Real.exp (-b)) t ^ 2)⁻¹ *
        axisAverage f (DiamondBoost.project (Real.exp b) (Real.exp (-b)) t) := by
    simp only [G,(height_after ..).1,(height_after ..).2,eq,clamp,Set.projIcc_of_mem _ ht]
  have ha (s : Spin) : orbit g s=G (DiamondFrame.t s) := by
    change (∫ u, (D 2 b (turn u s)^2)⁻¹ * f (boost 2 b (turn u s)) ∂haar)=_
    have ed (u : Circle) : D 2 b (turn u s)=D 2 b s := rfl
    simp only [ed,turn_boost,integral_const_mul]
    change _ * orbit f (boost 2 b s)=_
    rw [orbit_height,hG _ (DiamondFrame.trange s),(height_after b s).1,(height_after b s).2]
  change (∫ s, g s ∂area)=_
  rw [←orbit_integral g,←orbit_integral f]
  simp_rw [ha,orbit_height f]
  rw [DiamondFrame.uniform _ hc,DiamondFrame.uniform _ (axis_cont f)]
  refine (intervalIntegral.integral_congr (fun t ht => hG t (by simpa using ht))).trans ?_
  exact DiamondBoost.height_substitution (Real.exp_pos b) (Real.exp_pos (-b))
    (by rw [←Real.exp_add]; simp) _ (axis_cont f)

private def swap (i : Fin 3) := act (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i 2))
private theorem swap_apply (i j : Fin 3) (s : Spin) : (swap i s).val j=s.val (Equiv.swap i 2 j) := rfl

theorem substitution (i : Fin 3) (b : ℝ) (f : C(Spin,ℝ)) :
    (∫ s, (D i b s^2)⁻¹ * f (boost i b s) ∂area)=∫ s, f s ∂area := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i 2)
  have mp : MeasurePreserving (swap i) area area := preserving U
  have pull (g : C(Spin,ℝ)) : (∫ s, g (swap i s) ∂area)=∫ s, g s ∂area :=
    (integral_map mp.measurable.aemeasurable g.continuous.aestronglyMeasurable).symm.trans
      (by rw [mp.map_eq])
  have sd (s : Spin) : D i b (swap i s)=D 2 b s := by simp [D,swap_apply]
  have sb (s : Spin) : boost i b (swap i s)=swap i (boost 2 b s) := by
    apply Subtype.ext
    ext j
    simp only [boost_apply,swap_apply,component,sd]
    by_cases e : j=i
    · simp [e,Equiv.swap_apply_left]
    · have en : Equiv.swap i 2 j≠2 := fun hj => e ((Equiv.swap i 2).injective
          (hj.trans (Equiv.swap_apply_left i 2).symm))
      simp [e,en]
  let F : C(Spin,ℝ) := ⟨_,((continuous_D i b).pow 2 |>.inv₀ (fun s => pow_ne_zero _ (Dpos i b s).ne')).mul
    (f.continuous.comp (continuous_boost i b))⟩
  change (∫ s, F s ∂area)=_
  rw [←pull F,←pull f]
  change (∫ s, (D i b (swap i s)^2)⁻¹ * f (boost i b (swap i s)) ∂area)=_
  simp_rw [sd,sb]
  exact axial_substitution b (⟨fun s => f (swap i s),f.continuous.comp (act_continuous U)⟩ : C(Spin,ℝ))

end
end AKLT.DiamondBoostArea
