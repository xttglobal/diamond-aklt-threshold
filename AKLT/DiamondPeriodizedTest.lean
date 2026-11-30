/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondFiniteExpectation
import AKLT.DiamondFiniteGradient

/-! Exact embeddings of finitely supported real tests into growing tori.
The squared coefficient sum stabilizes as soon as the sites in the
support have distinct images. -/
namespace AKLT.DiamondPeriodizedTest
open MeasureTheory Filter DiamondFiniteExpectation DiamondTorusLaw
noncomputable section
variable {I T : Type*} [Fintype I] [Fintype T] [DecidableEq T]

def push (e : I → T) (f : I → ℝ) (t : T) := ∑ x, if e x=t then f x else 0

theorem pairing (e : I → T) (f : I → ℝ) (v : T → ℝ) : (∑ t, push e f t*v t)=∑ x,f x*v (e x) := by
  unfold push
  simp_rw [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by simp

private theorem at_point (e : I → T) (he : Function.Injective e) (f : I → ℝ) (x : I) :
    push e f (e x)=f x := by classical simp [push,he.eq_iff]

theorem mapped (e : I → T) (he : Function.Injective e) (f : I → ℝ) (F : ℝ → ℝ) (zero : F 0=0) :
    (∑ t, F (push e f t))=∑ x, F (f x) := by
  classical
  have eq (t : T) : F (push e f t)=push e (F ∘ f) t := by
    by_cases h : t∈Set.range e
    · obtain ⟨x,rfl⟩ := h
      rw [at_point e he,at_point e he]; rfl
    · have ne : ∀ x, e x≠t := fun x hx => h ⟨x,hx⟩
      simp [push,ne,zero]
  simp_rw [eq]
  simpa using pairing e (F ∘ f) (fun _ => 1)

theorem cell_injective (S : Finset DiamondWalk.Cell) :
    ∀ᶠ L : ℕ in atTop, Function.Injective (fun x : S => modCell L x.val) := by
  let V := S.image (fun x : DiamondWalk.Cell => (x,false))
  let f (x : S) : V := ⟨(x.val,false),Finset.mem_image_of_mem _ x.property⟩
  filter_upwards [eventually_injective V] with L h
  intro x y e
  have z : f x=f y := h (show quotient L (f x).val=quotient L (f y).val from Prod.ext e rfl)
  exact Subtype.ext (congrArg (fun v : V => v.val.1) z)

def array (L : ℕ) {S : Finset DiamondWalk.Cell} (f : S → Fin 4 → ℝ) (p : Cell L) (j : Fin 4) :=
  push (fun x : S => modCell L x.val) (fun x => f x j) p

theorem array_moments {L : ℕ} {S : Finset DiamondWalk.Cell} (f : S → Fin 4 → ℝ)
    (h : Function.Injective (fun x : S => modCell L x.val)) :
    DiamondFiniteGradient.mass (array L f)=(∑ x, ∑ j, |f x j|) ∧
    DiamondFiniteGradient.energy2 (array L f)=(∑ x, ∑ j, (f x j)^2) := by
  have all (F : ℝ → ℝ) (F0 : F 0=0) : (∑ p, ∑ j, F (array L f p j))=∑ x, ∑ j,F (f x j) := by
    rw [Finset.sum_comm]
    simp_rw [array,mapped _ h _ F F0]
    rw [Finset.sum_comm]
  exact ⟨all abs abs_zero,all (fun x => x^2) (by norm_num)⟩

abbrev Config := DiamondWalk.Site → DiamondStars.Spin

def gradient {S : Finset DiamondWalk.Cell} (f : S → Fin 4 → ℝ) (δ : ℝ) (i : Fin 3) : C(Config,ℝ) :=
  ⟨fun s => ∑ x, ∑ j, f x j*(DiamondFiniteGradient.height δ i (s (x.val,false))-
    DiamondFiniteGradient.height δ i (s (DiamondWalk.next (x.val,false) j))),by fun_prop⟩

theorem finite_gradient (L : ℕ) {S : Finset DiamondWalk.Cell} (f : S → Fin 4 → ℝ) (δ : ℝ) (i : Fin 3)
    (s : Site L → DiamondStars.Spin) : DiamondRealBondSource.statistic δ i (array L f) s=
      gradient f δ i (periodic L s) := by
  unfold DiamondRealBondSource.statistic
  rw [Finset.sum_comm]
  simp_rw [array,pairing]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  exact Finset.sum_congr rfl fun j _ => by simp [gradient,periodic,quotient,DiamondWalk.next,
    modCell,DiamondRealBondSource.dst,DiamondFiniteGradient.height]

def bulk {S : Finset DiamondWalk.Site} (f : S → ℝ) (U : C(DiamondStars.Spin,ℝ)) : C(Config,ℝ) :=
  ⟨fun s => ∑ x, f x*U (s x.val),by fun_prop⟩

theorem finite_bulk (L : ℕ) {S : Finset DiamondWalk.Site} (f : S → ℝ) (U : C(DiamondStars.Spin,ℝ))
    (s : Site L → DiamondStars.Spin) :
    (∑ p,push (fun x : S => quotient L x.val) f p*U (s p))=bulk f U (periodic L s) :=
  pairing _ _ _

end
end AKLT.DiamondPeriodizedTest
