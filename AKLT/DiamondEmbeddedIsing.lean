/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondSignComparison
import Mathlib.Data.Fintype.Quotient

/-! The finite ferromagnetic sign expansion at fixed transverse spins.
Occupied edges require equal endpoint signs. Every legal assignment is
counted exactly once by assigning independent signs to the quotient by
those equalities. -/
namespace AKLT.DiamondEmbeddedIsing
open Finset DiamondSignComparison
noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def signSum (c : V → ℝ) (b : V → Bool) := ∑ v, if b v then c v else -c v
def radius (c : V → ℝ) (b d : V → Bool) := ∑ v, if b v=d v then 0 else c v

private theorem constant_clusters {n : ℕ} (q : V → Fin n) (F : (V → Bool) → ℝ)
    (c : V → ℝ) (hc : ∀ v, 0≤c v)
    (hF : ∀ b d, |F b-F d|≤2*radius c b d) (odd : ∀ b, F (fun v => !b v) = -F b) (k : ℕ) :
    (∑ b : Signs n, F (b ∘ q)^(2*k)) ≤ ∑ b : Signs n, signSum c (b ∘ q)^(2*k) := by
  classical
  let w (i : Fin n) := ∑ v, if q v=i then c v else 0
  have hw (i : Fin n) : 0≤w i := sum_nonneg fun v _ => by split <;> first | exact hc _ | exact le_rfl
  have flip : flipBound (fun b => F (b ∘ q)) w := by
    intro i b d h
    refine (hF _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    apply sum_le_sum
    intro v _
    by_cases e : q v=i
    · simp [Function.comp_def,e]; split <;> simp [hc]
    · simp [Function.comp_def,e,h _ e]
  have lin (b : Signs n) : linear w b=signSum c (b ∘ q) := by
    unfold linear signSum
    have eq (i : Fin n) : (if b i then w i else -w i) =
        ∑ v, if q v=i then (if b (q v) then c v else -c v) else 0 := by
      cases h : b i <;> simp only [if_true,if_false,w,←sum_neg_distrib] <;>
        apply sum_congr rfl <;> intro v _ <;> by_cases e : q v=i <;> simp [e,h]
    simp_rw [eq]
    rw [sum_comm]
    simp [Function.comp_def] <;> apply sum_congr rfl <;> intro v _ <;> by_cases h : b (q v)=true <;> simp only [h,if_true,if_false]
  have H := even_moment (fun b => F (b ∘ q)) w hw flip (fun b => odd (b ∘ q)) k
  unfold avg at H
  simp only [lin] at H
  exact (div_le_div_iff_of_pos_right (by positivity)).mp H

def agree (ends : E → V × V) (S : Finset E) (b : V → Bool) :=
  ∀ e ∈ S, b (ends e).1=b (ends e).2

private noncomputable instance (ends : E → V × V) (S : Finset E) :
    DecidablePred (agree ends S) := fun _ => Classical.propDecidable _

private theorem occupied (ends : E → V × V) (S : Finset E) (F : (V → Bool) → ℝ)
    (c : V → ℝ) (hc : ∀ v, 0≤c v) (hF : ∀ b d, |F b-F d|≤2*radius c b d)
    (odd : ∀ b, F (fun v => !b v) = -F b) (k : ℕ) :
    (∑ b ∈ univ.filter (agree ends S), F b ^ (2*k)) ≤
      ∑ b ∈ univ.filter (agree ends S), signSum c b ^ (2*k) := by
  classical
  let R (u v : V) := ∃ e∈S, ends e=(u,v)
  let Q := Quot R
  let π : V → Q := Quot.mk R
  have hs : Function.Surjective π := fun z => Quot.inductionOn z (fun v => ⟨v,rfl⟩)
  letI : Finite Q := Finite.of_surjective π hs
  letI : Fintype Q := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  let q := e ∘ π
  let fill (b : Signs (Fintype.card Q)) := b ∘ q
  have inj : Function.Injective fill := by
    intro a b h; funext i
    obtain ⟨v,rfl⟩ := e.surjective.comp hs i
    exact congrFun h v
  have image : univ.filter (agree ends S)=univ.image fill := by
    ext b
    simp only [mem_filter,mem_univ,true_and,mem_image,exists_const]
    constructor
    · intro h
      let g : Q → Bool := Quot.lift b (by
        rintro u v ⟨f,hf,he⟩
        have hd := h f hf
        rwa [he] at hd)
      refine ⟨g ∘ e.symm,?_⟩
      funext x
      simp [fill,q,Function.comp_def,g,π]
    · rintro ⟨g,rfl⟩ f hf
      apply congrArg g
      apply congrArg e
      exact Quot.sound (show R (ends f).1 (ends f).2 from ⟨f,hf,Prod.eta _ |>.symm⟩)
  rw [image,Finset.sum_image (fun _ _ _ _ h => inj h),Finset.sum_image (fun _ _ _ _ h => inj h)]
  exact constant_clusters q F c hc hF odd k

def factors (ends : E → V × V) (lo inc : E → ℝ) (b : V → Bool) :=
  ∏ e, ((if b (ends e).1=b (ends e).2 then inc e else 0) + lo e)

theorem comparison (ends : E → V × V) (lo inc : E → ℝ) (hl : ∀ e, 0≤lo e) (hi : ∀ e, 0 ≤ inc e)
    (F : (V → Bool) → ℝ) (c : V → ℝ) (hc : ∀ v, 0≤c v)
    (hF : ∀ b d, |F b-F d|≤2*radius c b d) (odd : ∀ b, F (fun v => !b v) = -F b) (k : ℕ) :
    (∑ b, factors ends lo inc b * F b^(2*k)) ≤
      ∑ b, factors ends lo inc b * signSum c b^(2*k) := by
  classical
  let mass (S : Finset E) := (∏ e ∈ S, inc e)*∏ e ∈ Sᶜ, lo e
  have expand (b : V → Bool) : factors ends lo inc b =
      ∑ S : Finset E, if agree ends S b then mass S else 0 := by
    rw [factors,Fintype.prod_add]
    apply sum_congr rfl
    intro S _
    by_cases h : agree ends S b
    · simp only [if_pos h,mass]
      congr 1
      exact prod_congr rfl fun e he => if_pos (h e he)
    · rw [if_neg h]
      unfold agree at h
      push_neg at h
      obtain ⟨e,he,hh⟩ := h
      rw [prod_eq_zero he (if_neg hh),zero_mul]
  have gather (G : (V → Bool) → ℝ) : (∑ b, factors ends lo inc b*G b) =
      ∑ S : Finset E, mass S * ∑ b ∈ univ.filter (agree ends S), G b := by
    simp only [expand,Finset.sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro S _
    simp only [Finset.mul_sum,Finset.sum_filter,ite_mul,mul_ite,zero_mul,mul_zero]
  rw [gather,gather]
  apply sum_le_sum
  intro S _
  exact mul_le_mul_of_nonneg_left (occupied ends S F c hc hF odd k)
    (mul_nonneg (prod_nonneg fun e _ => hi e) (prod_nonneg fun e _ => hl e))

end
end AKLT.DiamondEmbeddedIsing
