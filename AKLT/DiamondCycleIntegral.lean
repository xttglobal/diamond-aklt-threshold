/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondCycleCut
import AKLT.DiamondReflection
import Mathlib.MeasureTheory.Integral.Pi

/-! The cyclic transfer integral over all level spins, with its
closing edge, written as two paths sharing the two reflected walls. -/
namespace AKLT.DiamondCycleIntegral
open MeasureTheory DiamondCycleCut DiamondChessboard
noncomputable section
variable {X A : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X]
variable {n b : ℕ}

def readEdge (T : A → C(X × X,ℝ)) (a : A) (t : ℕ) (x y : X) :=
  if t%2=0 then T a (x,y) else T a (y,x)
def integrand (T : A → C(X × X,ℝ)) (a : Word (n+1) A) (s : Vertex n → X) :=
  ∏ i, readEdge T (a i) i.val (s i) (s (successor i))
def Z (μ : Measure X) (T : A → C(X × X,ℝ)) (a : Word (n+1) A) :=
  ∫ s, integrand T a s ∂Measure.pi (fun _ : Vertex n => μ)

def path (q : (Bool → X) × (Fin n → X)) (j : PathVertex n) :=
  if h : j.val=0 then q.1 false else if h' : j.val=n+1 then q.1 true else q.2 ⟨j.val-1,by omega⟩

def half (T : A → C(X × X,ℝ)) (b : ℕ) (word : Step n → A) :
    C((Bool → X) × (Fin n → X),ℝ) where
  toFun q := ∏ i : Step n, readEdge T (word i) (b+i.val) (path q i.castSucc) (path q i.succ)
  continuous_toFun := by
    have hp (j : PathVertex n) : Continuous (fun q : (Bool → X) × (Fin n → X) => path q j) := by
      unfold path; split <;> (try split) <;> fun_prop
    apply continuous_finsetProd _
    intro i _
    unfold readEdge
    split <;> fun_prop

def join (q : (Bool → X) × ((Fin n → X) × (Fin n → X))) : Split n → X :=
  Sum.elim q.1 (Sum.elim q.2.1 q.2.2)
def assemble (hb : b≤n+1) (q : (Bool → X) × ((Fin n → X) × (Fin n → X))) : Vertex n → X :=
  join q ∘ (Equiv.ofBijective (whereAt hb) (vertices_bijective hb)).symm

theorem at_path (hb : b≤n+1) (q : (Bool → X) × ((Fin n → X) × (Fin n → X))) (i : PathVertex n) :
    assemble hb q (posV hb i)=path (q.1,q.2.1) i ∧
    assemble hb q (negV hb i)=path (q.1,q.2.2) i := by
  have atLabel (j : Split n) : assemble hb q (whereAt hb j)=join q j := by
    let e := Equiv.ofBijective (whereAt hb) (vertices_bijective hb)
    change join q (e.symm (e j))=_
    rw [Equiv.symm_apply_apply]
  by_cases h : i.val=0
  · obtain rfl : i=0 := Fin.ext h
    rw [←(walls hb).1]
    simpa [whereAt,path,join] using And.intro (atLabel (.inl false)) (atLabel (.inl false))
  by_cases h' : i.val=n+1
  · obtain rfl : i=Fin.last (n+1) := Fin.ext h'
    rw [←(walls hb).2]
    simpa [whereAt,path,join] using And.intro (atLabel (.inl true)) (atLabel (.inl true))
  let j : Fin n := ⟨i.val-1,by omega⟩
  have hp : whereAt hb (.inr (.inl j)) = posV hb i := by
    apply congrArg (posV hb)
    apply Fin.ext
    dsimp [j]; omega
  have hm : whereAt hb (.inr (.inr j)) = negV hb i := by
    apply congrArg (negV hb)
    apply Fin.ext
    dsimp [j]; omega
  simpa [hp,hm,path,h,h',join,j] using And.intro (atLabel (.inr (.inl j))) (atLabel (.inr (.inr j)))

theorem product_halves (hb : b≤n+1) (T : A → C(X × X,ℝ)) (a : Word (n+1) A)
    (q : (Bool → X) × ((Fin n → X) × (Fin n → X))) :
    integrand T a (assemble hb q)=half T b (a ∘ posE hb) (q.1,q.2.1) *
      half T b (a ∘ negE hb) (q.1,q.2.2) := by
  let e := Equiv.ofBijective (edgeFun hb) (edges_bijective hb)
  rw [integrand,←e.prod_comp,Fintype.prod_prod_type,Fintype.prod_bool,mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    change readEdge T (a (posE hb i)) (posE hb i).val (assemble hb q (posE hb i)) (assemble hb q (successor (posE hb i)))=_
    rw [(path_edges hb i).2.1,(path_edges hb i).1,(at_path hb q _).1,(at_path hb q _).1]
    rw [←(path_edges hb i).1]
    rfl
  · apply Finset.prod_congr rfl
    intro i _
    change readEdge T (a (negE hb i)) (negE hb i).val (assemble hb q (negE hb i)) (assemble hb q (successor (negE hb i)))=_
    rw [(path_edges hb i).2.2.2,(path_edges hb i).2.2.1,(at_path hb q _).2,(at_path hb q _).2]
    change (if (negE hb i).val%2=0 then _ else _) = (if (posE hb i).val%2=0 then _ else _)
    have opposite := parity hb i
    by_cases h : (posE hb i).val%2=0
    · simp [h,mt opposite.mp (not_not.mpr h)] <;> rfl
    · simp [h,opposite.mpr h] <;> rfl

private def law (μ : Measure X) (I : Type*) [Fintype I] := Measure.pi (fun _ : I => μ)
private instance (μ : Measure X) [IsProbabilityMeasure μ] (I : Type*) [Fintype I] :
    IsProbabilityMeasure (law μ I) := by unfold law; infer_instance
private def glued (μ : Measure X) (F G : C((Bool → X) × (Fin n → X),ℝ)) :=
  ∫ q : (Bool → X) × ((Fin n → X) × (Fin n → X)), F (q.1,q.2.1)*G (q.1,q.2.2)
    ∂(law μ Bool).prod ((law μ (Fin n)).prod (law μ (Fin n)))

theorem partition_halves (μ : Measure X) [IsProbabilityMeasure μ] (hb : b≤n+1)
    (T : A → C(X × X,ℝ)) (a : Word (n+1) A) :
    Z μ T a = glued μ (half T b (a ∘ posE hb)) (half T b (a ∘ negE hb)) := by
  let e := Equiv.ofBijective (whereAt hb) (vertices_bijective hb)
  let f := MeasurableEquiv.piCongrLeft (fun _ : Vertex n => X) e
  let g := MeasurableEquiv.sumPiEquivProdPi (fun _ : Split n => X)
  let h := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => X)
  have H₁ := measurePreserving_piCongrLeft (fun _ : Vertex n => μ) e
  have H₂ := measurePreserving_sumPiEquivProdPi_symm (fun _ : Split n => μ)
  have H₃ := (MeasurePreserving.id (law μ Bool)).prod
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin n => μ))
  let m := ((MeasurableEquiv.refl (Bool → X)).prodCongr h.symm).trans (g.symm.trans f)
  have H := (H₁.comp (H₂.comp H₃)).integral_comp m.measurableEmbedding (integrand T a)
  change (∫ q, integrand T a (m q) ∂_) = Z μ T a at H
  have hh (q) : m q=assemble hb q := by
    funext v
    obtain ⟨k,rfl⟩ := e.surjective v
    change MeasurableEquiv.piCongrLeft (fun _ : Vertex n => X) e _ (e k)=join q (e.symm (e k))
    rw [MeasurableEquiv.piCongrLeft_apply_apply,Equiv.symm_apply_apply]
    rcases k with w | (p|p) <;> rfl
  simp_rw [hh] at H
  rw [←H]
  simp only [product_halves,glued,law]

theorem reflected (μ : Measure X) [IsProbabilityMeasure μ] (hb : b≤n+1)
    (T : A → C(X × X,ℝ)) (a : Word (n+1) A) :
    (Z μ T a)^2 ≤ Z μ T (left b hb a) * Z μ T (right b hb a) := by
  have lp : (left b hb a) ∘ posE hb = a ∘ negE hb := by
    funext i; simp [left,(sides hb i).1,(reflected_edges hb i).1]
  have lm : (left b hb a) ∘ negE hb = a ∘ negE hb := by
    funext i; simp [left,(sides hb i).2]
  have rp : (right b hb a) ∘ posE hb = a ∘ posE hb := by
    funext i; simp [right,(sides hb i).1]
  have rm : (right b hb a) ∘ negE hb = a ∘ posE hb := by
    funext i; simp [right,(sides hb i).2,(reflected_edges hb i).2]
  simp only [partition_halves μ hb,lp,lm,rp,rm]
  let reduce (F : C((Bool → X) × (Fin n → X),ℝ)) (w : Bool → X) := ∫ x, F (w,x) ∂law μ (Fin n)
  have hc (F : C((Bool → X) × (Fin n → X),ℝ)) : Continuous (reduce F) := by
    simpa only [reduce,Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := law μ (Fin n)) (f := fun w x => F (w,x)) F.continuous isCompact_univ
  have he (F G : C((Bool → X) × (Fin n → X),ℝ)) :
      glued μ F G = ∫ w, reduce F w*reduce G w ∂law μ Bool := by
    unfold glued
    rw [integral_prod]
    · exact integral_congr_ae (Filter.Eventually.of_forall fun w => integral_prod_mul (fun x => F (w,x)) (fun y => G (w,y)))
    · exact (show Continuous (fun q : (Bool → X) × ((Fin n → X) × (Fin n → X)) =>
          F (q.1,q.2.1)*G (q.1,q.2.2)) by fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [he]
  exact (DiamondReflection.continuous_cs _ _ _ (hc _) (hc _)).trans_eq (mul_comm _ _)

/-- Every even cyclic sequence of nonnegative spherical transfer kernels
is bounded by the geometric mean of the repeated single-slab integrals. -/
theorem chessboard [Fintype A] (μ : Measure X) [IsProbabilityMeasure μ] (T : A → C(X × X,ℝ))
    (hn : ∀ a x, 0≤T a x) (hp : ∀ a : A, 0<Z μ T (fun _ : Vertex n => a)) (a : Word (n+1) A) :
    Z μ T a ^ (2*(n+1)) ≤ ∏ i, Z μ T (fun _ : Vertex n => a i) := by
  apply cyclic_bound (Nat.succ_pos n) _ _ hp (fun _ hb w => reflected μ hb T w) a
  exact fun w => integral_nonneg fun s => Finset.prod_nonneg fun i _ => by
    unfold readEdge; split <;> apply hn

end
end AKLT.DiamondCycleIntegral
