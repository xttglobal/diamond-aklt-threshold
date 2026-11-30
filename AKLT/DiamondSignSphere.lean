/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondRotation
import Mathlib.MeasureTheory.Integral.Pi

/-! Reflection of the third coordinate and the exact ferromagnetic
decomposition of the spherical bond at fixed transverse coordinates. -/
namespace AKLT.DiamondSignSphere
open MeasureTheory DiamondStars DiamondRotation
open scoped InnerProductSpace
noncomputable section

def mirror : Space ≃ₗᵢ[ℝ] Space := by
  let f : Space →ₗᵢ[ℝ] Space := {
    toFun := fun x => WithLp.toLp 2 ![x 0,x 1,-x 2]
    map_add' := by intro x y; ext i; fin_cases i <;> simp [add_comm]
    map_smul' := by intro a x; ext i; fin_cases i <;> simp
    norm_map' := by
      intro x
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] }
  exact LinearIsometryEquiv.ofSurjective f (LinearMap.injective_iff_surjective.mp f.injective)

def reflect := act mirror
theorem reflect_twice (s : Spin) : reflect (reflect s)=s := by
  apply Subtype.ext
  ext i; fin_cases i <;> simp [reflect,act,mirror]

def orient (b : Bool) (s : Spin) := if b then s else reflect s
def north (s : Spin) := orient (decide (0≤s.val 2)) s
def sample (s : Spin) (b : Bool) := orient b (north s)

theorem complement (s : Spin) (b : Bool) : sample s (!b)=reflect (sample s b) := by
  cases b <;> simp [sample,orient,reflect_twice]

theorem north_height (s : Spin) : (north s).val 2=|s.val 2| := by
  by_cases h : 0≤s.val 2
  · simp [north,orient,h,abs_of_nonneg h]
  · simp [north,orient,h,reflect,act,mirror,abs_of_neg (lt_of_not_ge h)]

theorem height (s : Spin) (b : Bool) : (sample s b).val 2=if b then |s.val 2| else -|s.val 2| := by
  cases b <;> simp [sample,orient,reflect,act,mirror,north_height]

theorem distance (s : Spin) (b d : Bool) :
    ‖(sample s b).val-(sample s d).val‖ = if b=d then 0 else 2*|s.val 2| := by
  have h (u : Spin) : ‖u.val-(reflect u).val‖ = 2*|u.val 2| := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,reflect,act,mirror, mul_pow]
    ring
  cases b <;> cases d <;> simp [sample,orient,h,norm_sub_rev (reflect (north s)).val,north_height]

def low (s t : Spin) := 1+inner ℝ (north s).val (reflect (north t)).val
def increment (s t : Spin) := 2 * |s.val 2| * |t.val 2|
theorem low_nonneg (s t : Spin) : 0≤low s t := by
  have h := kernel_nonneg (north s) (reflect (north t))
  unfold low kernel at *
  linarith

theorem bond (s t : Spin) (b d : Bool) :
    1+inner ℝ (sample s b).val (sample t d).val =
      (if b=d then increment s t else 0) + low s t := by
  cases b <;> cases d <;>
    simp [sample,orient,low,increment,reflect,act,mirror,PiLp.inner_apply,Fin.sum_univ_three,
      Real.inner_apply,north_height] <;> ring

variable {V : Type*} [Fintype V] [DecidableEq V]
def law (V : Type*) [Fintype V] := Measure.pi (fun _ : V => area)
instance (V : Type*) [Fintype V] : IsProbabilityMeasure (law V) := by unfold law; infer_instance

private theorem oriented_preserving (b : V → Bool) :
    MeasurePreserving (fun s : V → Spin => fun v => orient (b v) (s v)) (law V) (law V) := by
  apply measurePreserving_pi
  intro v
  cases h : b v
  · exact preserving mirror
  · exact MeasurePreserving.id _

theorem oriented_continuous (b : V → Bool) : Continuous (fun s : V → Spin => fun v => orient (b v) (s v)) := by
  apply continuous_pi
  intro v; cases h : b v
  · exact (act_continuous mirror).comp (continuous_apply v)
  · exact continuous_apply _

theorem sum_orient (s : V → Spin) (F : (V → Spin) → ℝ) :
    (∑ b : V → Bool, F (fun v => sample (s v) (b v))) =
      ∑ b : V → Bool, F (fun v => orient (b v) (s v)) := by
  let changeSign (b : V → Bool) (i : V) := if 0≤(s i).val 2 then b i else !(b i)
  have inv : Function.Involutive changeSign := by
    intro b; funext i
    by_cases h : 0≤(s i).val 2 <;> simp [changeSign,h]
  have h (b : V → Bool) : (fun v => sample (s v) (b v))=fun v => orient (changeSign b v) (s v) := by
    funext v
    by_cases ht : 0≤(s v).val 2 <;> cases hb : b v <;>
      simp [changeSign,ht,hb,sample,north,orient,reflect_twice]
  simp_rw [h]
  exact Equiv.sum_comp (inv.toPerm _) (fun b => F (fun v => orient (b v) (s v)))

theorem integral_orient (F : (V → Spin) → ℝ) (hc : Continuous F) :
    (∫ s : V → Spin, ∑ b : V → Bool, F (fun v => orient (b v) (s v)) ∂law V) =
      (2:ℝ)^Fintype.card V * ∫ s, F s ∂law V := by
  rw [integral_finsetSum]
  · have h (b : V → Bool) : (∫ s, F (fun v => orient (b v) (s v)) ∂law V)=∫ s, F s ∂law V := by
      have H := integral_map (oriented_preserving b).aemeasurable hc.aestronglyMeasurable
      simpa only [(oriented_preserving b).map_eq] using H.symm
    simp [h,Fintype.card_fun]
  · intro b _
    exact (hc.comp (oriented_continuous b)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end
end AKLT.DiamondSignSphere
