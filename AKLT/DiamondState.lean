/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondWalk
import AKLT.DiamondBond
import Foundations.Spin.ClebschGordan.TensorLocalOperators
import Foundations.Spin.Representation.FiniteTensorAction
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.GroupTheory.Index

/-! Local matrix algebras on the diamond lattice. A state is
specified by compatible normalized positive density matrices on every finite
set. `SpinTwoDisorder` and `OrderedStates` state the two parts of Theorem 1. -/

noncomputable section
namespace AKLT.DiamondState
open DiamondWalk Foundations.Spin
open scoped ComplexOrder

abbrev Config (M : ℕ) (V : Finset Site) := V → Fin (4*M+1)
abbrev Observable (M : ℕ) (V : Finset Site) := Matrix (Config M V) (Config M V) ℂ

def extend {M : ℕ} {V W : Finset Site} (h : V ⊆ W) (A : Observable M V) : Observable M W :=
  fun s t => if ∀ x : W, x.val ∉ V → s x = t x then
    A (fun x => s ⟨x.val, h x.property⟩) (fun x => t ⟨x.val, h x.property⟩) else 0

structure State (M : ℕ) where
  density (V : Finset Site) : Observable M V
  positive V : (density V).PosSemidef
  normalized V : (density V).trace = 1
  compatible {V W : Finset Site} (h : V ⊆ W) (A : Observable M V) :
    (density W * extend h A).trace = (density V * A).trace

def expect {M V} (ω : State M) (A : Observable M V) := (ω.density V * A).trace

def bond (M : ℕ) (V : Finset Site) (u v : V) : Observable M V :=
  let basis := (spinPairBasis (4*M) (4*M)).toBasis
  spinPairLocalMatrix (fun _ : V => 4*M) u v
    (LinearMap.toMatrix basis basis (DiamondBond.forbidden (4*M) M).toLinearMap)

def FrustrationFree {M : ℕ} (ω : State M) : Prop :=
  ∀ (p : Cell) (i : Fin 4) (V : Finset Site) (hu : (p,false) ∈ V)
    (hv : next (p,false) i ∈ V), expect ω (bond M V ⟨_,hu⟩ ⟨_,hv⟩) = 0

def sign (x : Site) : ℝ := if x.2 then -1 else 1

/-- Third spin component in the normalized magnetic basis (highest weight
at index zero). -/
def spinZ (M : ℕ) {V : Finset Site} (x : V) : Observable M V :=
  Matrix.diagonal fun s => (2*M:ℂ) - (s x).val

theorem spinZ_weight (M : ℕ) (i : Fin (4*M+1)) :
    Jz (4*M) (EuclideanSpace.single i 1) =
      ((2*M:ℂ)-i.val) • EuclideanSpace.single i 1 := by
  rw [Jz_single]
  push_cast
  congr 2
  ring

/-- Change from the paper's primitive-cell coordinates to the walk coordinates. -/
def primitive (r : Cell) : Cell := (r.1+r.2.1,r.1,r.2.2)

def cube (L : ℕ) : Finset Site :=
  Finset.univ.image (fun w : (Fin L × Fin L × Fin L) × Bool =>
    (primitive (w.1.1.val,w.1.2.1.val,w.1.2.2.val),w.2))

theorem cube_card (L : ℕ) : (cube L).card = 2*L^3 := by
  rw [cube, Finset.card_image_of_injective]
  · simp [pow_succ]; ring
  · rintro ⟨⟨i,j,k⟩,b⟩ ⟨⟨i',j',k'⟩,b'⟩ h
    simp [primitive, Prod.ext_iff] at h ⊢
    obtain ⟨⟨hij,hi,hk⟩,hb⟩ := h
    exact ⟨⟨by omega,by omega,by omega⟩,hb⟩

def staggeredAverage (M L : ℕ) : Observable M (cube L) :=
  (2*(L:ℂ)^3)⁻¹ • ∑ x : cube L, (sign x.val : ℂ) • spinZ M x

private def shift (t : Cell) (x : Site) : Site := (t+x.1,x.2)

def TranslationInvariantAt {M : ℕ} (ω : State M) (t : Cell) : Prop :=
  ∀ (V : Finset Site) (A : Observable M V),
    let W := V.image (shift t)
    let pull (s : Config M W) : Config M V :=
      fun x => s ⟨shift t x.val, Finset.mem_image_of_mem _ x.property⟩
    expect ω (V := W) (A.submatrix pull pull) = expect ω A

def RotationInvariant {M : ℕ} (ω : State M) : Prop :=
  ∀ (V : Finset Site) (g : SU2) (A : Observable M V),
    let d := fun _ : V => 4*M
    let U := LinearMap.toMatrix (spinManyBasis d) (spinManyBasis d) (spinManyRep d g)
    expect ω (U*A*U.conjTranspose) = expect ω A

def siteMoment {M : ℕ} (ω : State M) (x : Site) : ℝ :=
  (expect ω (V := {x}) (spinZ M ⟨x,by simp⟩)).re

/-- Both spin-two assertions, with a state-independent constant. -/
def SpinTwoDisorder : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧ ∀ (ω : State 1), FrustrationFree ω → ∀ L : ℕ, 0 < L →
    (expect ω ((staggeredAverage 1 L)^2)).re ≤ C/L) ∧
  (∀ (ω : State 1), FrustrationFree ω → ∀ H : AddSubgroup Cell, H.FiniteIndex →
    (∀ t ∈ H, TranslationInvariantAt ω t) → RotationInvariant ω)

/-- Existence allows a global choice of spin axes. Write the assertion
in coordinates after the rotation taking the common moment to +z. -/
def OrderedStates : Prop :=
  ∀ M : ℕ, 2 ≤ M → ∃ (ω : State M) (m : ℝ), FrustrationFree ω ∧
    (∀ t, TranslationInvariantAt ω t) ∧ 0 < m ∧
    1-4*green/(4*M+2) ≤ m^2 ∧ ∀ x, sign x * siteMoment ω x = (2*M+1)*m

end AKLT.DiamondState
