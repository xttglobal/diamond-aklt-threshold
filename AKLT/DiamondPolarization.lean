/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondCoherent
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! Disk polarization by separating one repeated letter. Exterior roots
give points in a common closed disk after the logarithmic derivative is
translated and rescaled. A candidate zero at an interior new letter lies
strictly outside that disk. -/

noncomputable section
namespace AKLT.DiamondPolarization
open Polynomial
open scoped ComplexConjugate Polynomial

private theorem disk_difference (z r : ℂ) :
    Complex.normSq (z-r) - Complex.normSq (1-conj z*r) =
      (1-Complex.normSq z)*(Complex.normSq r-1) := by
  simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  ring

private def centered (z r : ℂ) := (1-z*conj z)*(1/(z-r)) + conj z

private theorem centered_eq {z r : ℂ} (hne : z ≠ r) :
    centered z r = (1-conj z*r)/(z-r) := by
  unfold centered
  field_simp [sub_ne_zero.mpr hne]
  ring

private theorem centered_le {z r : ℂ} (hz : ‖z‖ < 1) (hr : 1 ≤ ‖r‖) :
    ‖centered z r‖ ≤ 1 := by
  have hne : z ≠ r := fun h => (hz.not_ge (h ▸ hr))
  rw [centered_eq hne, norm_div, div_le_one (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
  have h := disk_difference z r
  simp only [Complex.normSq_eq_norm_sq] at h
  have hprod := mul_nonneg (show 0 ≤ 1-‖z‖^2 by nlinarith [norm_nonneg z])
    (show 0 ≤ ‖r‖^2-1 by nlinarith)
  nlinarith [norm_nonneg (z-r), norm_nonneg (1-conj z*r)]

private theorem centered_gt {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (hne : z ≠ w) :
    1 < ‖centered z w‖ := by
  rw [centered_eq hne, norm_div, one_lt_div (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
  have h := disk_difference z w
  simp only [Complex.normSq_eq_norm_sq] at h
  have hprod := mul_neg_of_pos_of_neg (show 0 < 1-‖z‖^2 by nlinarith [norm_nonneg z])
    (show ‖w‖^2-1 < 0 by nlinarith [norm_nonneg w])
  nlinarith [norm_nonneg (z-w), norm_nonneg (1-conj z*w)]

private theorem roots_bound (z : ℂ) (hz : ‖z‖ < 1) (rs : Multiset ℂ)
    (hr : ∀ r ∈ rs, 1 ≤ ‖r‖) :
    ‖(1-z*conj z)*(rs.map (fun r => 1/(z-r))).sum + (rs.card:ℂ)*conj z‖ ≤ rs.card := by
  induction rs using Multiset.induction_on with
  | empty => simp
  | cons r rs ih =>
    have h := centered_le hz (hr r (by simp))
    have h' := ih fun u hu => hr u (by simp [hu])
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add_one]
    calc
      _ = ‖centered z r + ((1-z*conj z)*(rs.map (fun r => 1/(z-r))).sum +
          (rs.card:ℂ)*conj z)‖ := by unfold centered; congr 1; ring
      _ ≤ _ := (norm_add_le ..).trans (by linarith only [h,h'])

def DiskFree (p : ℂ[X]) := ∀ z : ℂ, ‖z‖ < 1 → p.eval z ≠ 0

/-- One Grace–Walsh–Szegő polarization step for the open disk. The
polynomial may have fewer than n roots, including the constant case. -/
theorem separate_letter {n : ℕ} (hn : 0<n) {p : ℂ[X]} (hd : p.natDegree ≤ n)
    (hf : DiskFree p) {z w : ℂ} (hz : ‖z‖<1) (hw : ‖w‖<1) :
    (n:ℂ)*p.eval z + (w-z)*p.derivative.eval z ≠ 0 := by
  let L := (p.roots.map (fun r => 1/(z-r))).sum
  have hL : p.derivative.eval z = p.eval z * L :=
    (IsAlgClosed.splits p).eval_derivative_eq_eval_mul_sum (hf z hz)
  have hroot : ∀ r ∈ p.roots, 1 ≤ ‖r‖ := by
    intro r hr
    by_contra! small
    exact hf r small (Polynomial.mem_roots'.mp hr).2
  have hcard := p.card_roots'.trans hd
  have hN : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  intro hzero
  rw [hL, show (n:ℂ)*p.eval z + (w-z)*(p.eval z*L) = (n+(w-z)*L)*p.eval z by ring] at hzero
  have he := (mul_eq_zero.mp hzero).resolve_right (hf z hz)
  have hne : z≠w := by rintro rfl; simp [hN] at he
  have hval : L = n/(z-w) := (eq_div_iff (sub_ne_zero.mpr hne)).2 (by linear_combination -he)
  have hb := roots_bound z hz p.roots hroot
  have hdiff : ‖(((n-p.roots.card:ℕ):ℂ)*conj z)‖ ≤ (n-p.roots.card:ℕ) := by
    rw [norm_mul, Complex.norm_conj, Complex.norm_natCast]
    simpa using mul_le_mul_of_nonneg_left hz.le (Nat.cast_nonneg (α := ℝ) (n-p.roots.card))
  have bound : ‖(n:ℂ)*centered z w‖ ≤ (n:ℝ) := by
    calc
      _ = ‖((1-z*conj z)*L + (p.roots.card:ℂ)*conj z) +
            ((n-p.roots.card:ℕ):ℂ)*conj z‖ := by
        rw [hval, Nat.cast_sub hcard]; unfold centered; congr 1; ring
      _ ≤ _ := (norm_add_le ..).trans ((add_le_add hb hdiff).trans_eq (by
        rw [Nat.cast_sub hcard]; ring))
  rw [norm_mul, Complex.norm_natCast] at bound
  have := mul_lt_mul_of_pos_left (centered_gt hz hw hne) (Nat.cast_pos.mpr hn : 0 < (n:ℝ))
  linarith

/-- Diagonal restriction of a symmetric multiaffine polynomial. Here c(k)
is the common coefficient of each square-free monomial of size k. -/
def diagonal (m : ℕ) (c : ℕ → ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.range (m+1), monomial k ((m.choose k : ℂ) * c k)

private theorem coeff_diagonal (m : ℕ) (c : ℕ → ℂ) (k : ℕ) :
    (diagonal m c).coeff k = m.choose k * c k := by
  by_cases hk : k ≤ m
  · simp [diagonal, coeff_monomial, hk]
  · simp [diagonal, coeff_monomial, hk, Nat.choose_eq_zero_of_lt (by omega : m<k)]

private theorem degree_diagonal (m : ℕ) (c : ℕ → ℂ) : (diagonal m c).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  simp [coeff_diagonal, Nat.choose_eq_zero_of_lt hk]

private theorem coeff_X_derivative (p : ℂ[X]) (k : ℕ) :
    (X*p.derivative).coeff k = k*p.coeff k := by
  cases k <;> simp [coeff_derivative,mul_comm]

private theorem separation_identity (m : ℕ) (w : ℂ) (c : ℕ → ℂ) :
    C (m+1:ℂ) * diagonal m (fun k => c k + w*c (k+1)) =
    C (m+1:ℂ) * diagonal (m+1) c + (C w-X)*(diagonal (m+1) c).derivative := by
  ext k
  rw [sub_mul]
  simp only [coeff_C_mul, coeff_add, coeff_sub, coeff_X_derivative, coeff_derivative, coeff_diagonal]
  have h1 : ((m:ℂ)+1)*m.choose k = ((m+1).choose (k+1):ℂ)*((k:ℂ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m k
  have h2 : ((m:ℂ)+1)*m.choose k = ((m+1).choose k:ℂ)*((m:ℂ)+1-k) := by
    by_cases hk : k ≤ m+1
    · have h := Nat.choose_succ_right_eq (m+1) k
      have hh : ((m+1).choose (k+1):ℂ)*((k:ℂ)+1) =
          ((m+1).choose k:ℂ)*(((m+1-k:ℕ):ℂ)) := by exact_mod_cast h
      rwa [Nat.cast_sub hk, Nat.cast_add_one, ← h1] at hh
    · simp [Nat.choose_eq_zero_of_lt (by omega : m+1<k), Nat.choose_eq_zero_of_lt (by omega : m<k)]
  linear_combination c k * h2 + w*c (k+1)*h1

/-- Evaluation at all separate letters, by fixing the first bit at each
step and collecting the two resulting symmetric coefficient arrays. -/
def polar : (m : ℕ) → (ℕ → ℂ) → (Fin m → ℂ) → ℂ
  | 0,c,_ => c 0
  | m+1,c,z => polar m (fun k => c k + z 0*c (k+1)) (Fin.tail z)

/-- Disk coincidence in its zero-free form for any symmetric multiaffine
coefficient array. -/
theorem polar_ne_zero (m : ℕ) (c : ℕ → ℂ) (h : DiskFree (diagonal m c))
    (z : Fin m → ℂ) (hz : ∀ i, ‖z i‖ < 1) : polar m c z ≠ 0 := by
  induction m generalizing c with
  | zero => simpa [polar,diagonal] using h 0 (by simp)
  | succ m ih =>
    apply ih
    · intro u hu he
      have eq := congrArg (eval u) (separation_identity m (z 0) c)
      simp only [eval_mul,eval_C,eval_add,eval_sub,eval_X,he,mul_zero] at eq
      exact separate_letter (Nat.succ_pos m) (degree_diagonal _ _) h hu (hz 0) (by
        simpa only [Nat.cast_add_one] using eq.symm)
    · exact fun i => hz i.succ

private theorem polar_congr (m : ℕ) {c d : ℕ → ℂ} (h : ∀ k ≤ m, c k = d k) (z : Fin m → ℂ) :
    polar m c z = polar m d z := by
  induction m generalizing c d with
  | zero => exact h 0 le_rfl
  | succ m ih =>
    apply ih
    intro k hk
    simp only [h k (by omega), h (k+1) (by omega)]

private theorem polar_scale (m : ℕ) (a : ℂ) (c : ℕ → ℂ) (z : Fin m → ℂ) :
    polar m (fun k => a*c k) z = a*polar m c z := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih =>
    simp only [polar]
    rw [← ih]
    apply polar_congr
    intros
    ring

private theorem polar_sum {ι : Type*} (m : ℕ) (S : Finset ι) (c : ι → ℕ → ℂ) (z : Fin m → ℂ) :
    polar m (fun k => ∑ j ∈ S, c j k) z = ∑ j ∈ S, polar m (c j) z := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih =>
    simp only [polar]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact ih ..

private theorem polar_powers (m : ℕ) (v : ℂ) (z : Fin m → ℂ) :
    polar m (fun k => v^k) z = ∏ i, (1+z i*v) := by
  induction m with
  | zero => simp [polar]
  | succ m ih =>
    rw [polar, Fin.prod_univ_succ]
    have he : (fun k : ℕ => v^k + z 0 * v^(k+1)) = fun k => (1+z 0*v)*v^k := by
      funext k; rw [pow_succ]; ring
    rw [he, polar_scale, ih]
    rfl

/-- Coefficients of (n+1)Q(1) on unsymmetrized binary slots. A string
of weight k overlaps the normalized symmetric basis vector by 1/√(n choose k). -/
def symmetricEntry (n i j : ℕ) : ℂ := if i=j then (n.choose i : ℂ)⁻¹ else 0

def sitePoly (n : ℕ) (z y : Fin n → ℂ) : ℂ :=
  polar n (fun j => polar n (fun i => symmetricEntry n i j) z) y

theorem sitePoly_ne_zero (n : ℕ) (z y : Fin n → ℂ) (hz : ∀ i, ‖z i‖ < 1)
    (hy : ∀ i, ‖y i‖ < 1) : sitePoly n z y ≠ 0 := by
  apply polar_ne_zero n _ _ y hy
  intro v hv
  simp only [diagonal, eval_finsetSum, eval_monomial]
  have he : (∑ k ∈ Finset.range (n+1), (n.choose k : ℂ) *
      polar n (fun i => symmetricEntry n i k) z * v^k) =
      polar n (fun i => ∑ k ∈ Finset.range (n+1), ((n.choose k:ℂ)*v^k) * symmetricEntry n i k) z := by
    rw [polar_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [polar_scale]; ring
  rw [he]
  rw [polar_congr n (d := fun i => v^i) (by
    intro i hi
    have hn : (n.choose i:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
    simp [symmetricEntry, mul_ite, hi, hn, mul_left_comm, mul_comm]), polar_powers]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hsmall : ‖z i * v‖ < 1 := by
    rw [norm_mul]
    calc
      _ ≤ ‖z i‖ * 1 := mul_le_mul_of_nonneg_left hv.le (norm_nonneg _)
      _ < 1 := by simpa using hz i
  intro h
  have h' : z i*v = -1 := by linear_combination h
  simp [h'] at hsmall

/-- The symmetric coefficient used above is the coherent resolution in the
magnetic basis, pulled back to individual binary strings at either end. -/
theorem entry_of_resolution (n : ℕ) (i j : Fin (n+1)) :
    (DiamondCoherent.quantize n (fun _ => 1) i j) /
      ((Real.sqrt (n.choose i.val) : ℂ) * (Real.sqrt (n.choose j.val) : ℂ)) =
      symmetricEntry n i j := by
  rw [DiamondCoherent.resolution]
  by_cases h : i = j
  · subst j
    simp only [Matrix.one_apply_eq, symmetricEntry, if_pos rfl, one_div]
    congr 1
    norm_cast
    exact Real.mul_self_sqrt (Nat.cast_nonneg _)
  · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp [Matrix.one_apply, h, symmetricEntry, h']

/-- The diagonal bias conjugates each spinor slot. The scaled local tensor
has a zero-free closed polydisk at every radius below exp δ. -/
def boosted (n : ℕ) (δ : ℝ) (z y : Fin n → ℂ) : ℂ :=
  (Real.exp (n*δ) : ℂ) * sitePoly n (fun i => (Real.exp (-δ) : ℂ)*z i)
    (fun i => (Real.exp (-δ) : ℂ)*y i)

theorem boosted_ne_zero (n : ℕ) {δ r : ℝ} (hr : r < Real.exp δ)
    (z y : Fin n → ℂ) (hz : ∀ i, ‖z i‖ ≤ r) (hy : ∀ i, ‖y i‖ ≤ r) :
    boosted n δ z y ≠ 0 := by
  have h (u : ℂ) (hu : ‖u‖ ≤ r) : ‖(Real.exp (-δ) : ℂ)*u‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_neg]
    simpa [ne_of_gt (Real.exp_pos δ)] using
      mul_lt_mul_of_pos_left (hu.trans_lt hr) (inv_pos.mpr (Real.exp_pos δ))
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    (sitePoly_ne_zero n _ _ (fun i => h _ (hz i)) (fun i => h _ (hy i)))

end AKLT.DiamondPolarization
