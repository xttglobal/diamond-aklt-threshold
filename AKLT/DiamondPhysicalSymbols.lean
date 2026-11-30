/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondUpperSymbol
import AKLT.DiamondQuantumTomography

/-! Upper symbols for the normalized physical product POVM at every
multiplicity. Equal coherent laws therefore give equal expectations on
the entire local matrix algebra. -/
namespace AKLT.DiamondPhysicalSymbols
open MeasureTheory DiamondStars DiamondMagnetic DiamondFrame DiamondSpinor
open DiamondUpperSymbol DiamondMeasurement Matrix
open scoped ComplexConjugate ComplexOrder
noncomputable section

private theorem split_powers (a b : ℂ) {n : ℕ} (i j : Fin (n+1)) :
    (a*conj a)^(n-max j.val i.val)*(conj a*b)^(j.val-i.val)*
      (a*conj b)^(i.val-j.val)*(b*conj b)^(min j.val i.val)=
    (conj a^(n-i.val)*conj b^i.val)*(a^(n-j.val)*b^j.val) := by
  have h₁ : n-max j.val i.val+(j.val-i.val)=n-i.val := by omega
  have h₂ : n-max j.val i.val+(i.val-j.val)=n-j.val := by omega
  have h₃ : j.val-i.val+min j.val i.val=j.val := by omega
  have h₄ : i.val-j.val+min j.val i.val=i.val := by omega
  calc
    _ = (conj a^(n-max j.val i.val+(j.val-i.val))*conj b^(i.val-j.val+min j.val i.val))*
        (a^(n-max j.val i.val+(i.val-j.val))*b^(j.val-i.val+min j.val i.val)) := by
          simp only [mul_pow,pow_add]; ring
    _ = _ := by rw [h₁,h₂,h₃,h₄]

private theorem entry_value (n : ℕ) (s : Spin) (i j : Fin (n+1)) :
    site n s i j=(n+1:ℂ)*(DiamondMagnetic.scale i*DiamondMagnetic.scale j)*
      element n j i s := by
  let a := frame s 0
  let b := frame s 1
  have e := frame_entries s
  have h₁ : DiamondUpperSymbol.t s=a*conj a := by
    rw [Complex.mul_conj,e.1]; rfl
  have h₂ : DiamondUpperSymbol.h s=conj a*b := e.2.2.symm
  have h₃ : 1-DiamondUpperSymbol.t s=b*conj b := by
    rw [Complex.mul_conj,e.2.1]; push_cast; rfl
  rw [site_amplitude]
  rw [element,h₃,h₁,h₂,map_mul,starRingEnd_self_apply,split_powers]
  simp only [DiamondMagnetic.amplitude,DiamondMagnetic.scale,map_mul,map_pow,Complex.conj_ofReal,a,b]
  ring

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem povm_entry (n : ℕ) (s : V → Spin) (i j : BasisIndex V n) :
    povm n s i j=(n+1:ℂ)^Fintype.card V * observableEntry n (i,j) s := by
  simp only [povm,entry_value,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    observableEntry,ContinuousMap.coe_mk,DiamondTomography.scale,DiamondMagnetic.scale,Complex.ofReal_prod]
  ring

theorem quant_surjective (n : ℕ) (A : Matrix (BasisIndex V n) (BasisIndex V n) ℂ) :
    ∃ f : C((V → Spin),ℂ), quant (areaV V) (povm n) f=A := by
  let k : ℂ := (n+1:ℂ)^Fintype.card V
  have hk : k≠0 := pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero n)
  obtain ⟨c,h⟩ := upper_symbol n (fun i j => k⁻¹ * A j i)
  let f : C((V → Spin),ℂ) := ∑ p, c p • observableEntry n p
  refine ⟨f,?_⟩
  ext i j
  have sym (s : V → Spin) : povm n s i j=k*conj (observableEntry n (j,i) s) := by
    have he := congrFun (congrFun (povm_positive n s).isHermitian.eq i) j
    change conj (povm n s j i)=povm n s i j at he
    rw [←he,povm_entry,map_mul]
    simp [k]
  change (∫ s, f s*povm n s i j ∂areaV V)=_
  simp_rw [sym,mul_left_comm (f _) k]
  rw [integral_const_mul]
  change k*(∫ s, (∑ p, c p • observableEntry n p) s*conj (observableEntry n (j,i) s)
    ∂Measure.pi (fun _ : V => area))=_
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,h,mul_inv_cancel_left₀ hk]

end
end AKLT.DiamondPhysicalSymbols
