/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondFrame
import AKLT.DiamondAzimuth
import AKLT.DiamondBoost
import AKLT.DiamondSiteTensor
import AKLT.DiamondGibbs
import Mathlib.Topology.Order.ProjIcc

/-! The binary-slot tensor integrated against the biased spherical
measure is the local tensor used in the zero-free contraction theorem. -/
namespace AKLT.DiamondSphericalTensor
open MeasureTheory DiamondStars DiamondAzimuth DiamondSiteTensor DiamondFrame
open scoped ComplexConjugate
noncomputable section

def spinor (s : Spin) (b : Bool) : ℂ := frame s (if b then 1 else 0)

theorem rank_one (s : Spin) (a b : Bool) :
    projector s a b = spinor s a * conj (spinor s b) := by
  obtain ⟨h0,h1,hc⟩ := frame_entries s
  cases a <;> cases b
  · simpa [projector,spinor,t,Complex.mul_conj] using (congrArg Complex.ofReal h0).symm
  · have hid : projector s false true = conj (h s) := by
      change (⟨s.val 0,-s.val 1⟩ : ℂ)/2 = conj ((⟨s.val 0,s.val 1⟩ : ℂ)/2)
      rw [map_div₀,Complex.conj_ofNat]
      rfl
    rw [hid,←hc,map_mul,starRingEnd_self_apply]
    rfl
  · simpa [spinor,projector,h,mul_comm] using hc.symm
  · simp [projector,spinor,Complex.mul_conj,h1,t]; ring

theorem ones_le {n : ℕ} (a : Fin n → Bool) : ones a ≤ n := by
  calc
    _ ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum fun i _ => by cases a i <;> decide
    _ = _ := by simp

theorem product_bits {n : ℕ} (a : Fin n → Bool) (f : Bool → ℂ) :
    ∏ i, f (a i) = f false^(n-ones a)*f true^(ones a) := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    have h := ones_le (Fin.tail a)
    have e : ones a=(a 0).toNat + ones (Fin.tail a) := by simp [ones,Fin.sum_univ_succ,Fin.tail]
    rw [Fin.prod_univ_succ,e]
    rw [show (∏ i : Fin n, f (a i.succ)) = _ from ih (Fin.tail a)]
    cases a 0 <;> simp only [Bool.toNat_false,Bool.toNat_true,zero_add]
    · rw [show n+1-ones (Fin.tail a)=n-ones (Fin.tail a)+1 by omega,pow_succ]
      ring
    · rw [show n+1-(1+ones (Fin.tail a))=n-ones (Fin.tail a) by omega,pow_add]
      ring

def entry {n : ℕ} (a b : Fin n → Bool) (s : Spin) := ∏ i, projector s (a i) (b i)

theorem entry_diagonal {n : ℕ} (a b : Fin n → Bool) (hab : ones a=ones b) (s : Spin) :
    entry a b s = ((t s)^(n-ones a) * (1-t s)^(ones a) : ℝ) := by
  simp only [entry,rank_one,Finset.prod_mul_distrib,← map_prod,product_bits,← hab,map_mul,map_pow]
  have h0 : spinor s false * conj (spinor s false)=(t s : ℂ) := by
    rw [←rank_one]; rfl
  have h1 : spinor s true * conj (spinor s true)=(1-t s : ℝ) := by
    rw [←rank_one]
    simp [projector,t]; ring
  push_cast at h0 h1 ⊢
  rw [←h1,←h0,mul_pow,mul_pow]
  ring

private theorem uniform_on (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) :
    (∫ s, f (t s) ∂area) = ∫ x : ℝ in 0..1, f x := by
  let g (x : ℝ) := f (Set.projIcc 0 1 zero_le_one x).val
  have hg : Continuous g := hf.restrict.comp continuous_projIcc
  have eq (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : g x=f x := by simp [g,Set.projIcc_of_mem _ hx]
  calc
    _ = ∫ s, g (t s) ∂area := by simp_rw [fun s => eq (t s) (trange s)]
    _ = _ := DiamondFrame.uniform g hg
    _ = _ := intervalIntegral.integral_congr fun x hx => eq x (by simpa using hx)

def measured {n : ℕ} (w : Spin → ℂ) (b : Slots n → Bool) :=
  (n+1:ℂ) * ∫ s, w s * entry (b ∘ Sum.inl) (b ∘ Sum.inr) s ∂area

theorem axial {n : ℕ} (w : ℝ → ℝ) (hw : ContinuousOn w (Set.Icc 0 1))
    (b : Slots n → Bool) :
    let i := ones (b ∘ Sum.inl)
    let j := ones (b ∘ Sum.inr)
    measured (fun s => (w (t s):ℂ)) b = if i=j then
      (((n+1:ℝ) * ∫ x : ℝ in 0..1, w x * (x^(n-i)*(1-x)^i) : ℝ) : ℂ) else (0:ℂ) := by
  let a := b ∘ Sum.inl
  let c := b ∘ Sum.inr
  change _ = if ones a=ones c then _ else _
  by_cases h : ones a=ones c
  · rw [if_pos h]
    change (n+1:ℂ)*(∫ s, (w (t s):ℂ) * entry a c s ∂area) = _
    simp_rw [entry_diagonal a c h,← Complex.ofReal_mul]
    rw [integral_complex_ofReal,uniform_on (fun x => w x * (x^(n-ones a)*(1-x)^ones a)) (hw.mul (by fun_prop))]
    push_cast; rfl
  · rw [if_neg h]
    have hh := projector_off_diagonal a c h (fun z => (w ((1+z)/2):ℂ))
    change (n+1:ℂ)*_ = 0
    exact mul_eq_zero_of_right _ hh

private theorem beta (n : ℕ) (i : Fin (n+1)) :
    ((n+1:ℝ) * (∫ x : ℝ in 0..1, x^(n-i.val)*(1-x)^i.val):ℂ) =
      DiamondPolarization.symmetricEntry n i.val i.val := by
  have he := congrFun (congrFun (DiamondCoherent.resolution n) i) i
  have cv := DiamondCoherent.axial_entry n (fun _ => 1) i i
  simp only [Complex.ofReal_one] at cv
  rw [cv] at he
  simp only [if_pos,one_mul,Matrix.one_apply_eq] at he
  have hp : (n.choose i.val:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : i.val ≤ n)).ne'
  simp only [DiamondPolarization.symmetricEntry,if_pos rfl]
  rw [← one_div]
  apply (eq_div_iff hp).mpr
  push_cast at he ⊢
  linear_combination he

theorem actual_boost (M : ℕ) (δ : ℝ) (b : Slots (4*M) → Bool) :
    measured (fun s => (DiamondGibbs.bias M δ s : ℂ)) b = tensor (4*M) δ b := by
  let n := 4*M
  let a := Real.exp (-δ)
  let c := Real.exp δ
  have hac : a*c=1 := by simp [a,c,Real.exp_neg]
  have hc : 0<c := Real.exp_pos _
  have ha : 0<a := Real.exp_pos _
  let i := ones (b ∘ Sum.inl)
  let j := ones (b ∘ Sum.inr)
  let w (x : ℝ) := (DiamondBoost.D a c x ^ (n+2))⁻¹
  have hw : ContinuousOn w (Set.Icc 0 1) := by
    apply ContinuousOn.inv₀
    · unfold DiamondBoost.D; fun_prop
    · intro x hx
      apply pow_ne_zero
      change a*x+c*(1-x)≠0
      by_cases h : x=0
      · simp [h,hc.ne']
      · exact (add_pos_of_pos_of_nonneg (mul_pos ha (lt_of_le_of_ne hx.1 (Ne.symm h)))
          (mul_nonneg hc.le (sub_nonneg.mpr hx.2))).ne'
  have eq (s : Spin) : DiamondGibbs.bias M δ s = w (t s) := by
    unfold DiamondGibbs.bias DiamondGibbs.denominator w DiamondBoost.D t
    congr 2 <;> dsimp [a,c,n] <;> ring
  simp_rw [eq]
  rw [axial w hw]
  change (if i=j then _ else _) = _
  unfold tensor bare
  change _ = (Real.exp (n*δ):ℂ) * DiamondPolarization.symmetricEntry n i j * _
  by_cases hij : i=j
  · rw [if_pos hij,←hij]
    have hi : i≤n := ones_le _
    have hb := DiamondBoost.biased_monomial ha hc hac (n-i) i
    rw [Nat.sub_add_cancel hi] at hb
    have he : (∫ x : ℝ in 0..1, w x * (x^(n-i)*(1-x)^i)) =
        (∫ x : ℝ in 0..1, x^(n-i)*(1-x)^i)/(a^(n-i)*c^i) := by
      apply (eq_div_iff (mul_pos (pow_pos ha _) (pow_pos hc _)).ne').mpr
      simpa [w,mul_assoc,mul_comm,mul_left_comm] using hb
    rw [he]
    have bet := beta n (⟨i,by omega⟩)
    change ((n+1:ℝ)*(∫ x : ℝ in 0..1, x^(n-i)*(1-x)^i):ℂ)=_ at bet
    rw [←bet,Fintype.prod_sum_type]
    have fac (k : Fin n → Bool) : (∏ l, if k l then (Real.exp (-δ):ℂ) else 1)= (a:ℂ)^ones k := by
      simpa [a] using product_bits k (fun q => if q then (Real.exp (-δ):ℂ) else 1)
    have fl := fac (b ∘ Sum.inl)
    have fr := fac (b ∘ Sum.inr)
    simp only [Function.comp_apply] at fl fr
    change _ = _ * _ * ((∏ l : Fin n, if b (.inl l) then (Real.exp (-δ):ℂ) else 1) *
      (∏ l : Fin n, if b (.inr l) then (Real.exp (-δ):ℂ) else 1))
    refine Eq.trans ?_ (congrArg (fun z : ℂ => _ * _ * z) (congrArg₂ (·*·) fl fr).symm)
    change _ = _ * _ * ((a:ℂ)^i*(a:ℂ)^j)
    rw [←hij]
    have hex : Real.exp (n*δ)=c^n := by rw [←Real.exp_nat_mul]
    have hfac : (a^(n-i)*c^i)⁻¹ = c^n*(a^i*a^i) := by
      have hcn : c^n=c^(n-i)*c^i := by rw [←pow_add,Nat.sub_add_cancel hi]
      rw [hcn,show a=c⁻¹ from Real.exp_neg _]
      simp only [inv_pow]
      field_simp
    rw [hex,div_eq_mul_inv,hfac]
    dsimp only [n]
    push_cast
    ring
  · simp [hij,DiamondPolarization.symmetricEntry]

end
end AKLT.DiamondSphericalTensor
