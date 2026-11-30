/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondWiring
import AKLT.DiamondSphericalTensor
import Mathlib.MeasureTheory.Integral.Pi

/-! Exact equality between the sphere partition integral and the binary
trace contraction on the physical bipartite wiring. -/
namespace AKLT.DiamondNetworkIntegral
open MeasureTheory DiamondStars DiamondAzimuth DiamondSphericalTensor DiamondWiring DiamondSiteTensor
noncomputable section

theorem trace_pair (s t : Spin) :
    (∑ a : Bool, ∑ b : Bool, projector s a b*projector t b a)=(kernel s t : ℂ) := by
  apply Complex.ext <;>
    simp [Fintype.sum_bool,projector,kernel,PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply,
      Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring

def pair : (Bool → Bool) ≃ Bool × Bool where
  toFun f := (f false,f true)
  invFun p b := if b then p.2 else p.1
  left_inv f := by funext b; cases b <;> rfl
  right_inv p := rfl

private theorem coordinates_continuous (a b : Bool) : Continuous (fun s : Spin => projector s a b) := by
  have hc (h : Spin → ℝ) (hh : Continuous h) :
      Continuous (fun s : Spin => (⟨s.val 0,h s⟩:ℂ)) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((show Continuous (fun s : Spin => s.val 0) by fun_prop).prodMk hh)
  cases a <;> cases b <;> unfold projector <;> fun_prop

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ}
abbrev Site (C : Type) := C × Bool

theorem edge_sum (dest : Fin n → C ≃ C) (s : Site C → Spin) :
    (∑ b : BitWire C n → Bool, ∏ v : Site C, ∏ j : Fin n,
      projector (s v) (b (physical dest (v,Sum.inl j)).1) (b (physical dest (v,Sum.inr j)).1)) =
    ∏ e : C × Fin n, (kernel (s (e.1,false)) (s (dest e.2 e.1,true)) : ℂ) := by
  classical
  simp only [gather dest (fun v => projector (s v))]
  let E := C × Fin n
  let f (e : E) (p : Bool → Bool) := projector (s (e.1,false)) (p false) (p true) *
    projector (s (dest e.2 e.1,true)) (p true) (p false)
  rw [←(Equiv.curry E Bool Bool).symm.sum_comp]
  change (∑ p : E → Bool → Bool, ∏ e, f e (p e))=_
  rw [←Fintype.prod_sum]
  apply Finset.prod_congr rfl
  intro e _
  rw [←pair.symm.sum_comp,Fintype.sum_prod_type]
  exact trace_pair ..

def partition (dest : Fin n → C ≃ C) (w : Site C → C(Spin,ℂ)) :=
  ∫ s : Site C → Spin, (∏ v, w v (s v)) *
    ∏ e : C × Fin n, (kernel (s (e.1,false)) (s (dest e.2 e.1,true)) : ℂ)
    ∂Measure.pi (fun _ : Site C => area)

theorem network_eq (dest : Fin n → C ≃ C) (w : Site C → C(Spin,ℂ)) :
    (∑ b : BitWire C n → Bool, ∏ v : Site C,
      measured (w v) (fun j => b (physical dest (v,j)).1)) =
      (n+1:ℂ)^Fintype.card (Site C) * partition dest w := by
  classical
  let atom (b : BitWire C n → Bool) (v : Site C) (s : Spin) := w v s *
    ∏ j : Fin n, projector s (b (physical dest (v,Sum.inl j)).1) (b (physical dest (v,Sum.inr j)).1)
  have ha (b : BitWire C n → Bool) (v : Site C) : Continuous (atom b v) :=
    (w v).continuous.mul (continuous_finsetProd _ fun j _ => coordinates_continuous ..)
  have h (b : BitWire C n → Bool) :
      (∏ v, measured (w v) (fun j => b (physical dest (v,j)).1)) =
        (n+1:ℂ)^Fintype.card (Site C) *
          ∫ s : Site C → Spin, ∏ v, atom b v (s v) ∂Measure.pi (fun _ => area) := by
    simp only [measured,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
    rw [integral_fintype_prod_eq_prod]
    rfl
  simp_rw [h,← Finset.mul_sum]
  congr 1
  rw [←integral_finsetSum (f := fun b (s : Site C → Spin) => ∏ v, atom b v (s v)) _ (fun b _ => (continuous_finsetProd _ fun v _ => (ha b v).comp
    (continuous_apply v)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s
  dsimp only [atom]
  simp_rw [Finset.prod_mul_distrib,←Finset.mul_sum,edge_sum]

theorem measured_continuous (n : ℕ) :
    Continuous (fun w : C(Spin,ℂ) => fun b : Slots n → Bool => measured (w:Spin → ℂ) b) := by
  apply continuous_pi
  intro b
  have hc : Continuous (Function.uncurry fun (w : C(Spin,ℂ)) (s : Spin) =>
      w s * entry (b ∘ Sum.inl) (b ∘ Sum.inr) s) := by
    unfold Function.uncurry entry
    exact continuous_eval.mul (continuous_finsetProd _ fun i _ => (coordinates_continuous ..).comp continuous_snd)
  have H := continuousOn_integral_of_compact_support (μ := area) (s := Set.univ) isCompact_univ
    hc.continuousOn (fun _ _ _ h => (h (Set.mem_univ _)).elim)
  exact continuous_const.mul (continuousOn_univ.mp H)

/-- A common neighbourhood in the sup norm of the site weights works
for every finite periodic graph made from the given slot bijections. -/
theorem weights_stable (M : ℕ) {δ r : ℝ} (hr : 1<r) (hd : r<Real.exp δ) :
    let w₀ : C(Spin,ℂ) := ⟨fun s => (DiamondGibbs.bias M δ s:ℂ),Complex.continuous_ofReal.comp
      ((DiamondGibbs.bias_continuous M).comp (continuous_const.prodMk continuous_id))⟩
    ∃ η : ℝ, 0<η ∧ ∀ {C : Type} [Fintype C] (dest : Fin (4*M) → C ≃ C) (w : Site C → C(Spin,ℂ)),
      (∀ v, dist (w v) w₀ < η) → partition dest w ≠ 0 := by
  dsimp only
  obtain ⟨ε,hε,h⟩ := labeled_network (4*M) hr hd
  let w₀ : C(Spin,ℂ) := ⟨fun s => (DiamondGibbs.bias M δ s : ℂ),Complex.continuous_ofReal.comp
    ((DiamondGibbs.bias_continuous M).comp (continuous_const.prodMk continuous_id))⟩
  have hct := (measured_continuous (4*M)).continuousAt (x := w₀)
  obtain ⟨η,hη,hη'⟩ := Metric.continuousAt_iff.mp hct ε hε
  refine ⟨η,hη,?_⟩
  intro C _ dest w near
  classical
  have hb : (fun b => measured (w₀:Spin → ℂ) b)=tensor (4*M) δ := funext (actual_boost M δ)
  have hn := h (physical dest) (fun v b => measured (w v) b) (fun v => by
    rw [←hb]; exact hη' (near v))
  rw [network_eq] at hn
  exact fun H => hn (by rw [H,mul_zero])

end
end AKLT.DiamondNetworkIntegral
