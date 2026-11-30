/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondWindowEffect
import AKLT.DiamondMarginal

/-! Factorization of product coherent measurements across any partition
of a finite torus into a window and its exterior. -/
namespace AKLT.DiamondWindowTensor
open MeasureTheory Matrix DiamondStars DiamondMagnetic DiamondMeasurement DiamondWindowEffect
open scoped ComplexConjugate ComplexOrder
noncomputable section
variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T]
  [DecidableEq I] [DecidableEq J] [DecidableEq T]

def join (e : I ⊕ J ≃ T) (A : Type*) : ((I → A) × (J → A)) ≃ (T → A) :=
  (Equiv.sumArrowEquivProdArrow I J A).symm.trans (e.arrowCongr (Equiv.refl A))

theorem join_left (e : I ⊕ J ≃ T) {A : Type*} (q : (I → A) × (J → A)) (i : I) :
    join e A q (e (.inl i))=q.1 i := by rcases q with ⟨f,g⟩; simp [join,Equiv.arrowCongr]
theorem join_right (e : I ⊕ J ≃ T) {A : Type*} (q : (I → A) × (J → A)) (j : J) :
    join e A q (e (.inr j))=q.2 j := by rcases q with ⟨f,g⟩; simp [join,Equiv.arrowCongr]
def inside (e : I ⊕ J ≃ T) {A : Type*} (s : T → A) := fun i => s (e (.inl i))
def outside (e : I ⊕ J ≃ T) {A : Type*} (s : T → A) := fun j => s (e (.inr j))

theorem split (e : I ⊕ J ≃ T) (F : (T → Spin) → ℂ) :
    (∫ s, F s ∂areaV T)=∫ q, F (join e Spin q) ∂(areaV I).prod (areaV J) := by
  let a := MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ J => Spin)
  let b := MeasurableEquiv.piCongrLeft (fun _ : T => Spin) e
  let m := a.symm.trans b
  have mp : MeasurePreserving m ((areaV I).prod (areaV J)) (areaV T) := (measurePreserving_piCongrLeft (fun _ : T => area) e).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : I ⊕ J => area))
  have he (q) : m q=join e Spin q := by
    funext t
    obtain ⟨u,rfl⟩ := e.surjective t
    change MeasurableEquiv.piCongrLeft (fun _ : T => Spin) e _ (e u)=_
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    cases u with
    | inl i => exact (join_left e q i).symm
    | inr j => exact (join_right e q j).symm
  have eq := (mp.integral_comp m.measurableEmbedding F).symm
  change (∫ s, F s ∂areaV T)=∫ q, F (m q) ∂(areaV I).prod (areaV J) at eq
  simpa only [he] using eq

theorem entry (e : I ⊕ J ≃ T) (n : ℕ) (s : T → Spin) (a b : BasisIndex T n) :
    povm n s a b = povm n (inside e s) (inside e a) (inside e b)*
      povm n (outside e s) (outside e a) (outside e b) := by
  unfold povm
  rw [←e.prod_comp,Fintype.prod_sum_type]
  rfl

theorem quant_entry (e : I ⊕ J ≃ T) (n : ℕ) (f : (I → Spin) → ℂ) (g : (J → Spin) → ℂ)
    (a b : BasisIndex I n × BasisIndex J n) :
    quant (areaV T) (povm n) (fun s => f (inside e s)*g (outside e s))
        (join e _ a) (join e _ b) =
      (quant (areaV I) (povm n) f a.1 b.1)*(quant (areaV J) (povm n) g a.2 b.2) := by
  have ilS (q : (I → Spin) × (J → Spin)) : inside e (join e Spin q)=q.1 := funext (join_left e q)
  have olS (q : (I → Spin) × (J → Spin)) : outside e (join e Spin q)=q.2 := funext (join_right e q)
  have il (q : BasisIndex I n × BasisIndex J n) : inside e (join e _ q)=q.1 := funext (join_left e q)
  have ol (q : BasisIndex I n × BasisIndex J n) : outside e (join e _ q)=q.2 := funext (join_right e q)
  unfold quant
  rw [split e]
  simp only [entry e n _ (join e _ a) (join e _ b),il,ol,ilS,olS]
  convert integral_prod_mul (μ := areaV I) (ν := areaV J)
    (fun s => f s*povm n s a.1 b.1) (fun s => g s*povm n s a.2 b.2) using 1
  apply integral_congr_ae
  exact ae_of_all _ fun q => by ring

def reduced (e : I ⊕ J ≃ T) (n : ℕ) (v : BasisIndex T n → ℂ) (w : C((J → Spin),ℝ)) :=
  contract (v ∘ join e (Fin (n+1))) (quant (areaV J) (povm n) (fun s => (w s:ℂ)))

theorem reduced_pos (e : I ⊕ J ≃ T) (n : ℕ) (v : BasisIndex T n → ℂ)
    (w : C((J → Spin),ℝ)) (hw : ∀ s, 0≤w s) : (reduced e n v w).PosSemidef :=
  positive _ _ (quant_positive _ _ (povm_continuous _) (povm_positive _) w hw)

theorem reduced_test (e : I ⊕ J ≃ T) (n : ℕ) (v : BasisIndex T n → ℂ)
    (w : C((J → Spin),ℝ)) (f : C((I → Spin),ℂ)) :
    ((reduced e n v w)*quant (areaV I) (povm n) f).trace =
      ∫ s, (f (inside e s)*(w (outside e s):ℂ))*((Matrix.vecMulVec v (star v))*povm n s).trace ∂areaV T := by
  let F (s : T → Spin) := f (inside e s)*(w (outside e s):ℂ)
  have hc : Continuous F := (f.continuous.comp (continuous_pi fun i => continuous_apply (e (.inl i)))).mul
    (Complex.continuous_ofReal.comp (w.continuous.comp (continuous_pi fun j => continuous_apply (e (.inr j)))))
  rw [first (areaV T) (povm n) (povm_continuous _) F hc]
  unfold reduced
  rw [trace_contract]
  let E := join e (Fin (n+1))
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
  conv_rhs => rw [←E.sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  rw [←E.sum_comp (fun b => Matrix.vecMulVec v (star v) (E a) b*quant (areaV T) (povm n) F b (E a))]
  apply Finset.sum_congr rfl
  intro b _
  change _=v (E a)*star (v (E b))*quant (areaV T) (povm n) F (E b) (E a)
  rw [show quant (areaV T) (povm n) F (E b) (E a)=_ from quant_entry e n f (fun s => (w s:ℂ)) b a]
  rfl

end
end AKLT.DiamondWindowTensor
