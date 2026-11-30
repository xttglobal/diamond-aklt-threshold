/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondRotation
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Angular selection on the spherical probability measure. -/
namespace AKLT.DiamondAzimuth
open MeasureTheory DiamondStars DiamondRotation
open scoped ComplexConjugate
noncomputable section

def rotate (u : ℂ) (hu : ‖u‖=1) : Space ≃ₗᵢ[ℝ] Space := by
  let f : Space →ₗᵢ[ℝ] Space := {
    toFun := fun x => WithLp.toLp 2 ![u.re*x 0-u.im*x 1,u.im*x 0+u.re*x 1,x 2]
    map_add' := by
      intro x y
      ext i
      fin_cases i <;> simp <;> ring
    map_smul' := by
      intro r x
      ext i
      fin_cases i <;> simp <;> ring
    norm_map' := by
      intro x
      have h : u.re^2+u.im^2=1 := by
        simpa [hu,Complex.normSq_apply,sq] using (Complex.sq_norm u).symm
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      linear_combination (x 0^2+x 1^2)*h }
  exact LinearIsometryEquiv.ofSurjective f (LinearMap.injective_iff_surjective.mp
    (show Function.Injective f.toLinearMap from f.injective))

theorem angular_selection (p q : ℕ) (hpq : p≠q) (F : Spin → ℂ)
    (equivariant : ∀ u : ℂ, ∀ hu : ‖u‖=1, ∀ s : Spin,
      u^q * F (act (rotate u hu) s) = u^p * F s) : (∫ s, F s ∂area)=0 := by
  let n := p+q+1
  have hn : n≠0 := by dsimp [n]; omega
  let u := Complex.exp (2*Real.pi*Complex.I/n)
  have hr : IsPrimitiveRoot u n := Complex.isPrimitiveRoot_exp _ hn
  have hu := hr.norm'_eq_one hn
  have hne : u^p ≠ u^q := fun he => hpq (hr.pow_inj (by dsimp [n]; omega)
    (by dsimp [n]; omega) he)
  let U := rotate u hu
  have emb := (act_continuous U).isClosedEmbedding
    (fun x y he => Subtype.ext (U.injective (congrArg (fun t : Spin => t.val) he)) :
      Function.Injective (act U))
  have H := (preserving U).integral_comp emb.measurableEmbedding F
  have eq := congrArg (fun g : Spin → ℂ => ∫ s, g s ∂area) (funext (equivariant u hu))
  change (∫ s, u^q * F (act U s) ∂area) = ∫ s, u^p * F s ∂area at eq
  rw [integral_const_mul, integral_const_mul,H] at eq
  exact (mul_eq_mul_right_iff.mp eq).resolve_left hne.symm

def projector (s : Spin) : Bool → Bool → ℂ
  | false,false => ((1+s.val 2)/2:ℝ)
  | true,true => ((1-s.val 2)/2:ℝ)
  | true,false => (⟨s.val 0,s.val 1⟩ : ℂ)/2
  | false,true => (⟨s.val 0,-s.val 1⟩ : ℂ)/2

private theorem entry_rotate (u : ℂ) (hu : ‖u‖=1) (s : Spin) (a b : Bool) :
    u^b.toNat * projector (act (rotate u hu) s) a b = u^a.toNat * projector s a b := by
  have hn := Complex.sq_norm u
  rw [hu] at hn
  have hn' : u.re^2+u.im^2=1 := by simpa [Complex.normSq_apply, sq] using hn.symm
  cases a <;> cases b <;> apply Complex.ext <;>
    simp [projector,act,rotate, Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,
      Complex.div_ofNat_im] <;> first | ring1 | linear_combination (s.val 0/2)*hn' |
      linear_combination (-s.val 1/2)*hn'

/-- Every weighted product of spin-half projector entries is zero when
the two binary strings have different weights and the site bias is axial. -/
theorem projector_off_diagonal {n : ℕ} (a b : Fin n → Bool)
    (h : (∑ i, (a i).toNat) ≠ ∑ i, (b i).toNat) (w : ℝ → ℂ) :
    (∫ s : Spin, w (s.val 2) * ∏ i, projector s (a i) (b i) ∂area) = 0 := by
  apply angular_selection _ _ h
  intro u hu s
  have he := Finset.prod_congr (s₁ := Finset.univ) rfl (fun i _ => entry_rotate u hu s (a i) (b i))
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at he
  change u ^ _ * (w (s.val 2) * _) = u ^ _ * (w (s.val 2) * _)
  linear_combination w (s.val 2)*he

end
end AKLT.DiamondAzimuth
