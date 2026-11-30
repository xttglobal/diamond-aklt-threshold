/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic

/-! The cyclic chessboard estimate for any even period. A reflection
extends a constant run in a maximizing word. Normalizing by the product
of the constant-word partition functions gives the full geometric mean. -/
namespace AKLT.DiamondChessboard
noncomputable section

abbrev Word (L : ℕ) (A : Type*) := Fin (2*L) → A

def mirror (L b : ℕ) (hb : b≤L) (i : Fin (2*L)) : Fin (2*L) :=
  ⟨if i.val < 2*b then 2*b-1-i.val else 2*L+2*b-1-i.val,by split <;> omega⟩

theorem mirror_involution (L b : ℕ) (hb : b≤L) : Function.Involutive (mirror L b hb) := by
  intro i
  apply Fin.ext
  simp only [mirror]
  split_ifs <;> omega

def leftSide (L b : ℕ) (i : Fin (2*L)) : Prop := (i.val < b) ∨ (b + L ≤ i.val)
instance (L b : ℕ) (i : Fin (2*L)) : Decidable (leftSide L b i) := by unfold leftSide; infer_instance

def left {L : ℕ} {A : Type*} (b : ℕ) (hb : b≤L) (w : Word L A) (i : Fin (2*L)) :=
  if leftSide L b i then w i else w (mirror L b hb i)

def right {L : ℕ} {A : Type*} (b : ℕ) (hb : b≤L) (w : Word L A) (i : Fin (2*L)) :=
  if leftSide L b i then w (mirror L b hb i) else w i

theorem normalization_product {L : ℕ} {A : Type*} (b : ℕ) (hb : b≤L) (w : Word L A) (g : A → ℝ) :
    (∏ i, g (left b hb w i)) * (∏ i, g (right b hb w i)) = (∏ i, g (w i))^2 := by
  rw [← Finset.prod_mul_distrib]
  have he (i : Fin (2*L)) : g (left b hb w i) * g (right b hb w i) = g (w i) * g (w (mirror L b hb i)) := by
    by_cases h : leftSide L b i <;> simp [left,right,h,mul_comm]
  simp_rw [he,Finset.prod_mul_distrib]
  let e : Fin (2*L) ≃ Fin (2*L) := (mirror_involution L b hb).toPerm _
  have hprod := e.prod_comp (fun i => g (w i))
  change (∏ i, g (w (mirror L b hb i))) = ∏ i, g (w i) at hprod
  rw [hprod,sq]

theorem max_constant {L : ℕ} (hL : 0<L) {A : Type*} [Fintype A]
    (Z : Word L A → ℝ) (nonneg : ∀ w, 0≤Z w)
    (reflect : ∀ (b : ℕ) (hb : b≤L) (w : Word L A), Z w ^ 2 ≤ Z (left b hb w) * Z (right b hb w))
    (input : Word L A) : ∃ a, Z input ≤ Z (fun _ => a) := by
  classical
  let first : Fin (2*L) := ⟨0,by omega⟩
  obtain ⟨w,_,hmax⟩ := Finset.exists_max_image Finset.univ Z ⟨input,Finset.mem_univ _⟩
  have hi (v : Word L A) : Z v ≤ Z w := hmax v (Finset.mem_univ _)
  have preserve (v : Word L A) (hv : Z v=Z w) (b : ℕ) (hb : b≤L) : Z (left b hb v)=Z w := by
    have h := reflect b hb v
    rw [hv] at h
    have bound := mul_le_mul_of_nonneg_left (hi (right b hb v)) (nonneg (left b hb v))
    by_cases hn : Z w=0
    · exact le_antisymm (hi _) (by rw [hn]; exact nonneg _)
    · exact le_antisymm (hi _) ((le_of_mul_le_mul_right (by simpa [sq] using h.trans bound)
        (lt_of_le_of_ne (nonneg w) (Ne.symm hn))))
  let a := w first
  have runs (k : ℕ) (hk : k≤L) (hk0 : 0<k) :
      ∃ v : Word L A, Z v=Z w ∧ ∀ i : Fin (2*L), i.val<k → v i=a := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hz : k=0
      · subst k
        exact ⟨w,rfl,fun i hi => congrArg w (Fin.ext (by dsimp [first]; omega))⟩
      · have hkl : k≤L := by omega
        obtain ⟨v,hv,hr⟩ := ih hkl (by omega)
        refine ⟨left k hkl v,preserve v hv k hkl,?_⟩
        intro i hii
        by_cases h : i.val<k
        · simpa [left,leftSide,h] using hr i h
        · have hi : i.val=k := by omega
          have hside : ¬leftSide L k i := by dsimp [leftSide]; omega
          rw [left,if_neg hside]
          apply hr
          dsimp [mirror]
          split <;> omega
  obtain ⟨v,hv,hr⟩ := runs L le_rfl hL
  have constant : left L le_rfl v = fun _ => a := by
    funext i
    by_cases h : i.val<L
    · simpa [left,leftSide,h] using hr i h
    · have hside : ¬leftSide L L i := by unfold leftSide; omega
      rw [left,if_neg hside]
      apply hr
      dsimp [mirror]; split <;> omega
  exact ⟨a, (hi input).trans_eq ((preserve v hv L le_rfl).symm.trans (congrArg Z constant))⟩

theorem cyclic_bound {L : ℕ} (hL : 0<L) {A : Type*} [Fintype A]
    (Z : Word L A → ℝ) (nonneg : ∀ w, 0≤Z w) (positive : ∀ a : A, 0 < Z (fun _ => a))
    (reflect : ∀ (b : ℕ) (hb : b≤L) (w : Word L A), Z w^2 ≤ Z (left b hb w)*Z (right b hb w))
    (input : Word L A) : Z input ^ (2*L) ≤ ∏ i, Z (fun _ => input i) := by
  let D (w : Word L A) := ∏ i, Z (fun _ => w i)
  let normalized (w : Word L A) := Z w ^ (2*L) / D w
  have dp (w : Word L A) : 0<D w := Finset.prod_pos fun i _ => positive (w i)
  have cs (b : ℕ) (hb : b≤L) (w : Word L A) :
      normalized w ^ 2 ≤ normalized (left b hb w) * normalized (right b hb w) := by
    have he : (Z w ^ 2)^(2*L) = (Z w ^ (2*L))^2 := by
      simp only [← pow_mul,Nat.mul_comm 2 (2*L)]
    have h := pow_le_pow_left₀ (sq_nonneg (Z w)) (reflect b hb w) (2*L)
    rw [he,mul_pow] at h
    dsimp only [normalized]
    rw [div_pow,div_mul_div_comm,show D (left b hb w)*D (right b hb w) = D w^2 from
      normalization_product b hb w (fun a => Z (fun _ => a))]
    exact div_le_div_of_nonneg_right h (sq_nonneg _)
  obtain ⟨a,ha⟩ := max_constant hL normalized
    (fun w => div_nonneg (pow_nonneg (nonneg w) _) (dp w).le) cs input
  have hone : normalized (fun _ => a) = 1 := by
    simp [normalized,D,(positive a).ne']
  rw [hone] at ha
  exact (div_le_one (dp input)).mp ha

end
end AKLT.DiamondChessboard
