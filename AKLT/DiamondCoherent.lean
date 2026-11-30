/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic

/-! The spin coherent measurement in equal-area coordinates
t=(1+u_z)/2 and angular phase in turns. The integral is taken entry by
entry, first in phase against normalized circle Haar and then in t. -/

namespace AKLT.DiamondCoherent

noncomputable section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
abbrev Phase := AddCircle (1 : ℝ)

def radial (n : ℕ) (k : Fin (n+1)) (t : ℝ) : ℝ :=
  Real.sqrt (n.choose k.val * t^(n-k.val) * (1-t)^k.val)

def ket (n : ℕ) (t : ℝ) (θ : Phase) (k : Fin (n+1)) : ℂ :=
  radial n k t * fourier (k.val : ℤ) θ

/-- Upper-symbol integral against the normalized product-spinor POVM,
for a symbol depending only on the polar coordinate. -/
def quantize (n : ℕ) (f : ℝ → ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  fun i j => (n+1 : ℂ) * ∫ t : ℝ in 0..1,
    f t * ∫ θ : Phase, ket n t θ i * conj (ket n t θ j) ∂AddCircle.haarAddCircle

private lemma phase_integral (i j : ℤ) :
    (∫ θ : Phase, fourier i θ * conj (fourier j θ) ∂AddCircle.haarAddCircle) =
      if j=i then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_fourier (T := (1:ℝ)))) j i
  rw [ContinuousMap.inner_toLp] at h
  exact h

private lemma phase_average (n : ℕ) (t : ℝ) (i j : Fin (n+1)) :
    (∫ θ : Phase, ket n t θ i * conj (ket n t θ j) ∂AddCircle.haarAddCircle) =
      if i=j then (radial n i t : ℂ)^2 else 0 := by
  simp only [ket, map_mul, Complex.conj_ofReal]
  simp_rw [show ∀ a b c d : ℂ, a*b*(c*d)=(a*c)*(b*d) by intros; ring]
  rw [MeasureTheory.integral_const_mul, phase_integral]
  by_cases h : i=j
  · subst j; simp [sq]
  · have hj : (j.val:ℤ) ≠ i.val := by exact_mod_cast (fun e : j.val = i.val => h (Fin.ext e.symm))
    simp [h,hj]

private lemma beta_moment (p q : ℕ) :
    (∫ t : ℝ in 0..1, (t:ℂ)^p * (1-t:ℂ)^q) =
      (p.factorial : ℂ)*q.factorial/(p+q+1).factorial := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := (p:ℂ)+1) (t := (q:ℂ)+1) (by simp; positivity) (by simp; positivity)
  rw [show (p:ℂ)+1+(q+1) = ((p+q+1:ℕ):ℂ)+1 by push_cast; ring] at h
  simp only [Complex.Gamma_nat_eq_factorial, Complex.betaIntegral, add_sub_cancel_right,
    Complex.cpow_natCast] at h
  apply (eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero (p+q+1))).mpr
  rw [mul_comm]
  exact h.symm

private def bern (n k : ℕ) (t : ℝ) : ℂ :=
  (n.choose k : ℂ)*(t:ℂ)^(n-k)*(1-t:ℂ)^k

private theorem diagonal_integral (n : ℕ) (k : Fin (n+1)) (f : ℝ → ℂ) :
    quantize n f k k = (n+1:ℂ) * ∫ t : ℝ in 0..1, f t * bern n k.val t := by
  simp only [quantize, phase_average]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := by simpa using ht
  have h : 0 ≤ (n.choose k.val : ℝ)*t^(n-k.val)*(1-t)^k.val :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht'.1 _))
      (pow_nonneg (sub_nonneg.mpr ht'.2) _)
  apply congrArg (f t * ·)
  simpa [bern,radial] using congrArg Complex.ofReal (Real.sq_sqrt h)

private lemma bern_integral (n k : ℕ) (hk : k ≤ n) :
    (n+1:ℂ) * (∫ t : ℝ in 0..1, bern n k t) = 1 := by
  simp only [bern, mul_assoc, intervalIntegral.integral_const_mul, beta_moment,
    Nat.sub_add_cancel hk, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  have h : (n.choose k : ℂ)*k.factorial*(n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h1 : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hn, h1]
  linear_combination h

private lemma weighted_bern (n k : ℕ) (hk : k ≤ n) :
    (n+1:ℂ) * (∫ t : ℝ in 0..1, (t:ℂ)*bern n k t) = ((n-k:ℕ)+1:ℂ)/(n+2) := by
  have e (t : ℝ) : (t:ℂ)*bern n k t =
      (n.choose k:ℂ) * ((t:ℂ)^((n-k)+1)*(1-t:ℂ)^k) := by simp [bern,pow_succ]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, beta_moment,
    show n-k+1+k+1 = n+1+1 by omega, Nat.factorial_succ (n-k), Nat.factorial_succ (n+1),
    Nat.factorial_succ n]
  push_cast
  have h : (n.choose k : ℂ)*k.factorial*(n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have h1 : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2 : (n:ℂ)+1+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2' : (n:ℂ)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  field_simp [hn, h1, h2, h2']
  ring_nf at h ⊢
  grind

/-- Resolution of the identity on all n+1 magnetic basis vectors. -/
theorem resolution (n : ℕ) : quantize n (fun _ => 1) = 1 := by
  ext i j
  by_cases h : i=j
  · subst j
    simpa [diagonal_integral] using bern_integral n i.val (by omega)
  · simp [quantize, phase_average, h]

/-- The measured polar coordinate has first moment J_z/(S+1),
entry by entry, for every physical spin S=n/2. -/
theorem first_moment (n : ℕ) :
    quantize n (fun t => 2*(t:ℂ)-1) =
      Matrix.diagonal (fun k : Fin (n+1) => ((n:ℂ)-2*k.val)/(n+2)) := by
  ext i j
  by_cases h : i=j
  · subst j
    rw [diagonal_integral, Matrix.diagonal_apply_eq]
    have e (t : ℝ) : (2*(t:ℂ)-1)*bern n i.val t = 2*((t:ℂ)*bern n i.val t)-bern n i.val t := by ring
    simp_rw [e]
    have hc : Continuous (bern n i.val) := by unfold bern; fun_prop
    rw [intervalIntegral.integral_sub (by exact (continuous_const.mul (Complex.continuous_ofReal.mul hc)).intervalIntegrable ..)
      (hc.intervalIntegrable ..), intervalIntegral.integral_const_mul, mul_sub,
      mul_left_comm (n+1:ℂ) 2, weighted_bern n i.val (by omega),
      bern_integral n _ (by omega), Nat.cast_sub (by omega : i.val ≤ n)]
    have hd : (n:ℂ)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
    field_simp
    ring
  · simp [quantize, phase_average, h]

/-- Every real axial weight acts diagonally in the magnetic basis. The
remaining entry is a real beta integral, including its normalization. -/
theorem axial_entry (n : ℕ) (f : ℝ → ℝ) (i j : Fin (n+1)) :
    quantize n (fun t => (f t : ℂ)) i j = if i=j then
      ((n+1:ℝ) * n.choose i.val *
        (∫ t : ℝ in 0..1, f t * t^(n-i.val) * (1-t)^i.val) : ℝ) else 0 := by
  by_cases h : i=j
  · subst j
    rw [if_pos rfl, diagonal_integral]
    simp only [bern, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_natCast, ← intervalIntegral.integral_ofReal]
    push_cast
    rw [mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    push_cast
    ring
  · simp [quantize, phase_average, h]

end
end AKLT.DiamondCoherent
