/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic

/-! Convex comparison on independent unoriented cluster signs. Revealing
one sign changes the two conditional means by at most its flip bound.
The comparison uses the same cluster weights at every moment order. -/
namespace AKLT.DiamondSignComparison
noncomputable section

abbrev Signs (n : ℕ) := Fin n → Bool
def avg {n : ℕ} (F : Signs n → ℝ) := (∑ b, F b)/(2:ℝ)^n
def linear {n : ℕ} (c : Fin n → ℝ) (b : Signs n) := ∑ i, if b i then c i else -c i
def flipBound {n : ℕ} (F : Signs n → ℝ) (c : Fin n → ℝ) : Prop :=
  ∀ i b d, (∀ j, j≠i → b j=d j) → |F b-F d| ≤ 2*c i

theorem avg_succ (n : ℕ) (F : Signs (n+1) → ℝ) :
    avg F = (avg (fun b => F (Fin.cons false b)) + avg (fun b => F (Fin.cons true b)))/2 := by
  unfold avg
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp,Fintype.sum_prod_type,Fintype.sum_bool]
  simp [Fin.consEquiv,pow_succ,div_eq_mul_inv,add_mul,mul_assoc,add_comm] <;> ring

theorem avg_mono {n : ℕ} {F G : Signs n → ℝ} (h : ∀ b, F b≤G b) : avg F≤avg G :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun b _ => h b) (by positivity)

theorem avg_const (n : ℕ) (c : ℝ) : avg (fun _ : Signs n => c)=c := by
  simp [avg,Fintype.card_fun]

theorem avg_add {n : ℕ} (F G : Signs n → ℝ) :
    avg (fun b => F b+G b)=avg F+avg G := by simp [avg,Finset.sum_add_distrib,add_div]

theorem avg_odd {n : ℕ} (F : Signs n → ℝ) (h : ∀ b, F (fun i => !b i) = -F b) : avg F=0 := by
  let e : Signs n ≃ Signs n := {
    toFun := fun b i => !b i
    invFun := fun b i => !b i
    left_inv := by intro b; funext i; simp
    right_inv := by intro b; funext i; simp }
  have he := e.sum_comp F
  change (∑ b : Signs n, F (fun i => !b i))=∑ b, F b at he
  rw [show (∑ b : Signs n, F (fun i => !b i)) = -(∑ b, F b) by simp only [h,Finset.sum_neg_distrib]] at he
  unfold avg
  rw [show (∑ b, F b) = 0 by linarith,zero_div]

private theorem spread {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (x y s d : ℝ)
    (hd : 0≤d) (h : |x-y|≤2*d) :
    φ (x+s)+φ (y+s) ≤ φ ((x+y)/2+s-d)+φ ((x+y)/2+s+d) := by
  rcases hd.eq_or_lt with e | hd
  · have eq : x=y := by rw [← e,mul_zero,abs_nonpos_iff,sub_eq_zero] at h; exact h
    subst y; rw [← e]; simp [add_div]
  let t := (y-x+2*d)/(4*d)
  have ht : 0≤t := div_nonneg (by linarith [(abs_le.mp h).2]) (by positivity)
  have ht1 : t≤1 := (div_le_one (by positivity)).mpr (by linarith [(abs_le.mp h).1])
  let l := (x+y)/2+s-d
  let r := (x+y)/2+s+d
  have h1 := hφ.2 (Set.mem_univ l) (Set.mem_univ r) ht (sub_nonneg.mpr ht1) (by ring : t+(1-t)=1)
  have h2 := hφ.2 (Set.mem_univ r) (Set.mem_univ l) ht (sub_nonneg.mpr ht1) (by ring : t+(1-t)=1)
  simp only [smul_eq_mul] at h1 h2
  have eq1 : t*l+(1-t)*r=x+s := by dsimp [t,l,r]; field_simp; ring
  have eq2 : t*r+(1-t)*l=y+s := by dsimp [t,l,r]; field_simp; ring
  rw [eq1] at h1
  rw [eq2] at h2
  change _ ≤ φ l + φ r
  linarith

private theorem linear_cons {n : ℕ} (c : Fin (n+1) → ℝ) (a : Bool) (b : Signs n) :
    linear c (Fin.cons a b) = (if a then c 0 else -c 0)+linear (Fin.tail c) b := by
  simp [linear,Fin.sum_univ_succ,Fin.tail]

/-- For every convex test, a bounded-difference function of fair binary
signs is dominated by its mean plus the signed sum of its flip radii. -/
theorem convex_comparison {n : ℕ} (F : Signs n → ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0≤c i)
    (hF : flipBound F c) (φ : ℝ → ℝ) (hφ : ConvexOn ℝ Set.univ φ) :
    avg (fun b => φ (F b)) ≤ avg (fun b => φ (avg F+linear c b)) := by
  induction n with
  | zero => simp [avg,linear]
  | succ n ih =>
    let f (a : Bool) (b : Signs n) := F (Fin.cons a b)
    have sub (a : Bool) : flipBound (f a) (Fin.tail c) := by
      intro i b d h
      apply hF i.succ
      intro j
      refine Fin.cases (by simp) (fun k hk => ?_) j
      simpa using h k (fun he => hk (congrArg Fin.succ he))
    have hi (a : Bool) := ih (f a) (Fin.tail c) (fun i => hc i.succ) (sub a)
    have point (b : Signs n) : |f false b-f true b|≤2*c 0 := by
      apply hF 0
      intro j
      exact Fin.cases (by simp) (fun i => by simp) j
    have gap : |avg (f false)-avg (f true)|≤2*c 0 := by
      have hi₁ := avg_mono (fun b => (abs_le.mp (point b)).1)
      have hi₂ := avg_mono (fun b => (abs_le.mp (point b)).2)
      have he : avg (fun b => f false b-f true b)=avg (f false)-avg (f true) := by
        simp [avg,Finset.sum_sub_distrib,sub_div]
      rw [avg_const,he] at hi₁
      rw [avg_const,he] at hi₂
      exact abs_le.mpr ⟨hi₁,hi₂⟩
    rw [avg_succ,avg_succ n (fun b => φ (avg F+linear c b))]
    refine div_le_div_of_nonneg_right ((add_le_add (hi false) (hi true)).trans ?_) (by norm_num)
    rw [←avg_add,←avg_add]
    apply avg_mono
    intro b
    have h := spread hφ (avg (f false)) (avg (f true)) (linear (Fin.tail c) b) (c 0) (hc _) gap
    simp only [linear_cons,Bool.false_eq_true,if_false,if_true,avg_succ n F]
    convert h using 2 <;> congr 1 <;> dsimp [f] <;> ring

theorem even_moment {n : ℕ} (F : Signs n → ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0≤c i)
    (hF : flipBound F c) (odd : ∀ b, F (fun i => !b i) = -F b) (k : ℕ) :
    avg (fun b => F b^(2*k)) ≤ avg (fun b => linear c b^(2*k)) := by
  simpa only [avg_odd F odd,zero_add] using convex_comparison F c hc hF
    (fun x => x^(2*k)) (Even.convexOn_pow (show Even (2*k) from ⟨k,by omega⟩))

end
end AKLT.DiamondSignComparison
