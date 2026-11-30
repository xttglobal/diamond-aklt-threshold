/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondFiniteWindowState

/-! The two successive limits of the spherical tori give a physical,
translation-invariant and frustration-free state for every multiplicity. -/
namespace AKLT.DiamondQuantumLimit
open MeasureTheory Filter DiamondWalk DiamondState DiamondStars DiamondGibbsLimit
open DiamondLawReconstruction DiamondWindowLimit DiamondFiniteWindowState DiamondFiniteExpectation
open DiamondLocalAlgebra
open scoped Topology
noncomputable section

def pairEquiv (x y : Site) (h : x≠y) : Fin 2 ≃ pair x y :=
  Equiv.ofBijective ![left x y,right x y] (by
    constructor
    · intro i j e
      fin_cases i <;> fin_cases j <;> simp_all [left,right,Subtype.ext_iff]
    · rintro ⟨s,hs⟩
      rcases Finset.mem_insert.mp hs with rfl|hh
      · exact ⟨0,rfl⟩
      · exact ⟨1,Subtype.ext (Finset.mem_singleton.mp hh).symm⟩)

theorem finite_pair (L M : ℕ) (p : Cell) (j : Fin 4) (δ : ℝ) :
    let x : Site := (p,false)
    let y := next x j
    let V := pair x y
    realized M V (bond M V (left x y) (right x y)) (DiamondTorusLaw.law L M δ) δ := by
  classical
  let x : Site := (p,false)
  let y := next x j
  let V := pair x y
  have neq : x≠y := by intro eq; exact Bool.noConfusion (congrArg Prod.snd eq)
  let a := pairEquiv x y neq
  let q (s : V) := DiamondTorusLaw.quotient L s.val
  have ij : Function.Injective q := by
    intro u v h
    obtain ⟨c,rfl⟩ := a.surjective u
    obtain ⟨d,rfl⟩ := a.surjective v
    fin_cases c <;> fin_cases d
    all_goals first | rfl | exact False.elim (Bool.noConfusion (congrArg Prod.snd h))
  let e := parts q ij
  apply realize e (fun _ => rfl) δ
  apply DiamondWindowEffect.killed
  intro k
  apply DiamondTorusBondKernel.kernel L M (DiamondTorusLaw.modCell L p) j e a rfl _ k
  change DiamondTorusLaw.quotient L (next (p,false) j)=_
  simp [DiamondTorusLaw.quotient,DiamondTorusLaw.modCell,next]

theorem physical {M : ℕ} {μ : ℕ → Law} {ν : Law} {a : ℕ → ℝ} {vol : ℕ → ℕ → ℕ}
    (hv : ∀ k, StrictMono (vol k) ∧ Tendsto (fun n => DiamondTorusLaw.law (vol k n) M (a k)) atTop (𝓝 (μ k)))
    (hl : Tendsto μ atTop (𝓝 ν)) (ha : Tendsto a atTop (𝓝 0)) :
    ∃ ω : State M, FrustrationFree ω ∧ (∀ t, TranslationInvariantAt ω t) ∧
      ∀ x, sign x*siteMoment ω x=(2*M+1:ℝ)*∫ s : Site → Spin, (s x).val 2 ∂ν := by
  have invar (t : Cell) : DiamondTorusLaw.invariant ν (DiamondTorusLaw.translate t) :=
    DiamondTorusLaw.invariant_limit _ hl (fun k => DiamondTorusLaw.invariant_limit _ (hv k).2
      (fun n => DiamondTorusLaw.translation (vol k n) M (a k) t))
  obtain ⟨ω,ground,hit⟩ := result (M := M) (ν := ν) (fun V => by
    apply closed hl ha
    apply Eventually.of_forall
    intro k
    apply closed (hv k).2 tendsto_const_nhds
    filter_upwards [(hv k).1.tendsto_atTop.eventually (eventually_injective V)] with n hn
    exact finite_window M _ V hn _) (fun p j => by
    apply closed hl ha
    apply Eventually.of_forall
    intro k
    apply closed (hv k).2 tendsto_const_nhds
    exact Eventually.of_forall (fun n => finite_pair (vol k n) M p j (a k)))
  exact ⟨ω,ground,fun t => translation ω hit t (invar t),moment ω hit⟩

end
end AKLT.DiamondQuantumLimit
