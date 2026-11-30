/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondTomography
import AKLT.DiamondStars
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Constructions.Pi

/-! Polynomial upper symbols on physical spherical product spaces. Finite
matrix tomography supplies independence. The Gram matrix in spherical
L² then produces an upper symbol in the same finite polynomial space. -/
namespace AKLT.DiamondUpperSymbol
open MeasureTheory DiamondStars DiamondTomography
open scoped ComplexConjugate InnerProductSpace ComplexOrder
noncomputable section

private theorem dual {X I : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] (F : I → C(X,ℂ))
    (h : LinearIndependent ℂ F) (v : I → ℂ) :
    ∃ c : I → ℂ, ∀ i, (∫ x, (∑ j, c j * F j x) * conj (F i x) ∂μ) = v i := by
  let T := ContinuousMap.toLp (E := ℂ) 2 μ ℂ
  have hT : LinearIndependent ℂ (T ∘ F) := h.map' T.toLinearMap
    (LinearMap.ker_eq_bot.mpr (ContinuousMap.toLp_injective μ))
  obtain ⟨c,hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (Matrix.posDef_gram_of_linearIndependent hT).isUnit v
  refine ⟨c,fun i => ?_⟩
  have hi := congrFun hc i
  simp only [Matrix.mulVec, dotProduct,Matrix.gram_apply, Function.comp_apply,T,ContinuousMap.inner_toLp] at hi
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simpa only [integral_const_mul, mul_comm] using hi
  · intro j _
    exact ((continuous_const.mul ((F j).continuous.mul (Complex.continuous_conj.comp (F i).continuous)))
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def den (z : ℂ) : ℝ := 1+Complex.normSq z
theorem den_pos (z : ℂ) : 0 < den z := by unfold den; linarith [Complex.normSq_nonneg z]

def chart (z : ℂ) : Spin := by
  let d := den z
  let s : Space := WithLp.toLp 2 ![2*z.re/d,2*z.im/d,(1-Complex.normSq z)/d]
  refine ⟨s,mem_sphere_zero_iff_norm.mpr ?_⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  change (2*z.re/d)^2+(2*z.im/d)^2+((1-Complex.normSq z)/d)^2=1^2
  have hn : d≠0 := (den_pos z).ne'
  field_simp [hn]
  simp [d,den,Complex.normSq_apply]
  ring

def t (s : Spin) : ℂ := ((1+s.val 2)/2:ℝ)
def h (s : Spin) : ℂ := (⟨s.val 0,s.val 1⟩ : ℂ)/2

private theorem entries (z : ℂ) :
    t (chart z)=1/(den z:ℂ) ∧ h (chart z)=z/(den z:ℂ) ∧
    1-t (chart z)= z*conj z/(den z:ℂ) := by
  have hn := (den_pos z).ne'
  have hc : (den z : ℂ)≠0 := Complex.ofReal_ne_zero.mpr hn
  have h₁ : t (chart z) = 1/(den z:ℂ) := by
    unfold t
    norm_cast
    change (1+(1-Complex.normSq z)/den z)/2 = 1/den z
    field_simp [hn]
    unfold den; ring
  refine ⟨h₁,?_,?_⟩
  · change (⟨2*z.re/den z,2*z.im/den z⟩:ℂ)/2 = _
    apply Complex.ext <;> simp [Complex.div_ofReal_re,Complex.div_ofReal_im] <;> ring
  · rw [h₁,Complex.mul_conj]
    field_simp [hc]
    simp [den]

def element (n : ℕ) (i j : Fin (n+1)) (s : Spin) : ℂ :=
  t s ^ (n-max i.val j.val) * h s^(i.val-j.val) * conj (h s)^(j.val-i.val) *
    (1-t s)^(min i.val j.val)

theorem element_chart (n : ℕ) (i j : Fin (n+1)) (z : ℂ) :
    element n i j (chart z) = (z^i.val * conj z^j.val)/(den z:ℂ)^n := by
  obtain ⟨ht,hh,hc⟩ := entries z
  have hi : i.val-j.val+min i.val j.val=i.val := by omega
  have hj : j.val-i.val+min i.val j.val=j.val := by omega
  have hn : n-max i.val j.val+(i.val-j.val)+(j.val-i.val)+min i.val j.val=n := by omega
  unfold element
  rw [hc,ht,hh]
  simp only [map_div₀,Complex.conj_ofReal,div_pow,one_pow,mul_pow,div_mul_div_comm, ← pow_add,hn]
  congr 1
  calc
    _ = (z^(i.val-j.val)*z^(min i.val j.val)) *
        (conj z^(j.val-i.val)*conj z^(min i.val j.val)) := by ring
    _ = _ := by rw [← pow_add,←pow_add,hi,hj]

variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Pair (V : Type*) (n : ℕ) := Index V n × Index V n

def observableEntry (n : ℕ) (p : Pair V n) : C((V → Spin),ℂ) where
  toFun s := (scale n p.1 : ℂ) * scale n p.2 * ∏ i, element n (p.2 i) (p.1 i) (s i)
  continuous_toFun := by
    have hc (i : V) : Continuous (fun s : V → Spin => (⟨(s i).val 0,(s i).val 1⟩ : ℂ)) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (show Continuous (fun s : V → Spin => ((s i).val 0,(s i).val 1)) by fun_prop)
    unfold element t h
    fun_prop

private theorem at_chart (n : ℕ) (p : Pair V n) (z : V → ℂ) :
    observableEntry n p (chart ∘ z) = (conj (amplitude n z p.1) * amplitude n z p.2) /
      ∏ i, (den (z i):ℂ)^n := by
  change (scale n p.1:ℂ)*scale n p.2*(∏ i, element n (p.2 i) (p.1 i) (chart (z i))) = _
  simp only [element_chart, Finset.prod_div_distrib,
    Finset.prod_mul_distrib,amplitude,map_mul,map_prod,map_pow,Complex.conj_ofReal]
  ring

theorem independent (n : ℕ) : LinearIndependent ℂ (observableEntry (V := V) n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  let A : Matrix (Index V n) (Index V n) ℂ := fun i j => c (i,j)
  have zero : A=0 := by
    apply coherentValue_injective n
    funext z
    let d := ∏ i, (den (z i):ℂ)^n
    have hd : d≠0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _
      (Complex.ofReal_ne_zero.mpr (den_pos _).ne')
    have he := congrArg (fun f : C((V → Spin),ℂ) => f (chart ∘ z)) hc
    simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
      ContinuousMap.zero_apply,at_chart, ← mul_div_assoc,← Finset.sum_div] at he
    have hs := (div_eq_zero_iff.mp he).resolve_right hd
    rw [Fintype.sum_prod_type] at hs
    simp only [coherentValue, Matrix.zero_apply, mul_zero,zero_mul,Finset.sum_const_zero,A]
    simpa only [mul_left_comm,mul_assoc] using hs
  exact congrFun (congrFun zero p.1) p.2

/-- Every complex local matrix admits a polynomial upper symbol with
respect to the product spherical measure. Coefficients depend on
the support and the matrix, and may encode entangled observables. -/
theorem upper_symbol (n : ℕ) (A : Matrix (Index V n) (Index V n) ℂ) :
    ∃ c : Pair V n → ℂ, ∀ i j, (∫ s : V → Spin,
      (∑ q, c q * observableEntry n q s) * conj (observableEntry n (i,j) s)
        ∂Measure.pi (fun _ : V => area)) = A i j := by
  letI := Measure.pi.isOpenPosMeasure (fun _ : V => area)
  obtain ⟨c,hc⟩ := dual (Measure.pi (fun _ : V => area)) (observableEntry n) (independent n)
    (fun p => A p.1 p.2)
  exact ⟨c,fun i j => hc (i,j)⟩

end
end AKLT.DiamondUpperSymbol
