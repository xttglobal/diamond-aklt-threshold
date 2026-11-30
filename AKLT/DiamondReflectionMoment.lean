/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondSignSphere
import AKLT.DiamondEmbeddedIsing

/-! On the spherical reference law, every reflection-odd
Lipschitz statistic is dominated in all even moments by a linear spin
statistic on the same weighted support. -/
namespace AKLT.DiamondReflectionMoment
open MeasureTheory DiamondStars DiamondSignSphere DiamondEmbeddedIsing
open scoped InnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def weight (ends : E → V × V) (s : V → Spin) :=
  ∏ e, (1+inner ℝ (s (ends e).1).val (s (ends e).2).val)
def linear (c : V → ℝ) (s : V → Spin) := ∑ v, c v*(s v).val 2

theorem graph_moment (ends : E → V × V) (F : (V → Spin) → ℝ) (hcont : Continuous F)
    (c : V → ℝ) (hc : ∀ v, 0≤c v)
    (lip : ∀ s t, |F s-F t| ≤ ∑ v, c v*‖(s v).val-(t v).val‖)
    (odd : ∀ s, F (fun v => reflect (s v)) = -F s) (k : ℕ) :
    (∫ s, weight ends s * F s^(2*k) ∂law V) ≤
      ∫ s, weight ends s * linear c s^(2*k) ∂law V := by
  classical
  let A (s : V → Spin) := weight ends s * F s^(2*k)
  let B (s : V → Spin) := weight ends s * linear c s^(2*k)
  have hA : Continuous A := by unfold A weight; fun_prop
  have hB : Continuous B := by unfold B linear weight; fun_prop
  have point (s : V → Spin) :
      (∑ b : V → Bool, A (fun v => sample (s v) (b v))) ≤
        ∑ b : V → Bool, B (fun v => sample (s v) (b v)) := by
    let t (b : V → Bool) (v : V) := sample (s v) (b v)
    let w (v : V) := c v*|(s v).val 2|
    let lo (e : E) := low (s (ends e).1) (s (ends e).2)
    let inc (e : E) := increment (s (ends e).1) (s (ends e).2)
    have wt (b : V → Bool) : weight ends (t b)=factors ends lo inc b :=
      Finset.prod_congr rfl fun e _ => bond ..
    have obs (b : V → Bool) : linear c (t b) = signSum w b := by
      apply Finset.sum_congr rfl
      intro v _
      dsimp only [t,w]
      rw [height]
      cases b v <;> simp
    have flip (b d : V → Bool) : |F (t b)-F (t d)| ≤ 2*radius w b d := by
      refine (lip (t b) (t d)).trans_eq ?_
      rw [radius,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      dsimp only [t,w]
      rw [distance]
      by_cases h : b v=d v <;> simp [h] <;> ring
    have ho (b : V → Bool) : F (t (fun v => !b v)) = -F (t b) := by
      simpa only [t,complement] using odd (t b)
    change (∑ b, weight ends (t b)*F (t b)^(2*k)) ≤ ∑ b, weight ends (t b)*linear c (t b)^(2*k)
    simp only [wt,obs]
    exact comparison ends lo inc (fun e => low_nonneg ..)
      (fun e => by unfold inc increment; positivity) (fun b => F (t b)) w
      (fun v => mul_nonneg (hc _) (abs_nonneg _)) flip ho k
  have h (s : V → Spin) := point s
  simp_rw [sum_orient] at h
  have int (G : (V → Spin) → ℝ) (hg : Continuous G) :
      Integrable (fun s : V → Spin => ∑ b : V → Bool, G (fun v => orient (b v) (s v))) (law V) :=
    (continuous_finsetSum _ fun b _ => hg.comp (oriented_continuous b)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have H := integral_mono (int A hA) (int B hB) h
  rw [integral_orient _ hA,integral_orient _ hB] at H
  exact le_of_mul_le_mul_left H (by positivity)

end
end AKLT.DiamondReflectionMoment
