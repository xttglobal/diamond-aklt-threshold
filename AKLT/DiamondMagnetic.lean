/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondSphericalTensor
import AKLT.DiamondMeasurement
import AKLT.DiamondLocalAlgebra
import Mathlib.MeasureTheory.Integral.Pi

/-! Resolution and axial spin moments for the physical normalized
magnetic basis on the spherical probability measure. -/
namespace AKLT.DiamondMagnetic
open MeasureTheory DiamondStars DiamondAzimuth DiamondFrame DiamondSiteTensor DiamondSphericalTensor
open scoped ComplexConjugate ComplexOrder
noncomputable section

private theorem has_bits (n : ℕ) (i : Fin (n+1)) : ∃ b : Fin n → Bool, ones b=i.val := by
  induction n with
  | zero => exact ⟨Fin.elim0,by simp [ones]⟩
  | succ n ih =>
    refine Fin.cases ⟨fun _ => false,by simp [ones]⟩ (fun k => ?_) i
    obtain ⟨b,h⟩ := ih k
    refine ⟨Fin.cons true b,?_⟩
    change (∑ l : Fin (n+1), Bool.toNat ((Fin.cons true b : Fin (n+1) → Bool) l))=_
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Bool.toNat_true]
    change 1+ones b=_
    rw [h,Fin.val_succ,Nat.add_comm]
def bits {n : ℕ} (i : Fin (n+1)) := (has_bits n i).choose
@[simp] theorem ones_bits {n : ℕ} (i : Fin (n+1)) : ones (bits i)=i.val := (has_bits n i).choose_spec

def scale {n : ℕ} (i : Fin (n+1)) : ℂ := (Real.sqrt (n.choose i.val):ℂ)
def site (n : ℕ) (s : Spin) (i j : Fin (n+1)) :=
  (n+1:ℂ) * (scale i*scale j) * entry (bits j) (bits i) s

private theorem sym_scale {n : ℕ} (i : Fin (n+1)) : scale i * scale i=(n.choose i.val:ℂ) := by
  unfold scale
  exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (n.choose i.val) : 0≤(n.choose i.val:ℝ))

theorem site_axial (n : ℕ) (w : ℝ → ℝ) (hw : ContinuousOn w (Set.Icc 0 1)) (i j : Fin (n+1)) :
    (∫ s : Spin, (w (t s):ℂ)*site n s i j ∂area)=
      DiamondCoherent.quantize n (fun x => (w x:ℂ)) i j := by
  let b := Sum.elim (bits j) (bits i)
  have h (s : Spin) : (w (t s):ℂ)*site n s i j=
      (scale i*scale j*(n+1:ℂ))*((w (t s):ℂ)*entry (b ∘ Sum.inl) (b ∘ Sum.inr) s) := by
    dsimp [site,b]; ring
  simp_rw [h,integral_const_mul,mul_assoc]
  change scale i*(scale j*measured (fun s => (w (t s):ℂ)) b)=_
  rw [axial w hw,DiamondCoherent.axial_entry]
  change _ * (_ * (if ones (bits j)=ones (bits i) then _ else _))=_
  simp only [ones_bits]
  by_cases e : i=j
  · subst j
    have hb : ones (b ∘ Sum.inl)=i.val := ones_bits i
    simp only [if_pos rfl,←mul_assoc,sym_scale,hb]
    simp_rw [mul_assoc]
    push_cast
    ring
  · simp [e,show j.val≠i.val from fun h => e (Fin.ext h.symm)]

theorem site_identity (n : ℕ) (i j : Fin (n+1)) :
    (∫ s, site n s i j ∂area)=(1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) i j := by
  simpa [DiamondCoherent.resolution] using site_axial n (fun _ => 1) continuousOn_const i j

theorem site_height (n : ℕ) (i j : Fin (n+1)) :
    (∫ s : Spin, (s.val 2:ℂ)*site n s i j ∂area)=
      Matrix.diagonal (fun k : Fin (n+1) => ((n:ℂ)-2*k.val)/(n+2)) i j := by
  have hh := site_axial n (fun x => 2*x-1) (by fun_prop) i j
  have e (s : Spin) : 2*t s-1=s.val 2 := by unfold t; ring
  simpa only [e,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_one,
    DiamondCoherent.first_moment] using hh

def amplitude {n : ℕ} (s : Spin) (i : Fin (n+1)) :=
  scale i * (frame s 0)^(n-i.val)*(frame s 1)^i.val

theorem site_amplitude (n : ℕ) (s : Spin) (i j : Fin (n+1)) :
    site n s i j=(n+1:ℂ)*conj (amplitude s i)*amplitude s j := by
  have eq (k : Fin (n+1)) := product_bits (bits k) (spinor s)
  simp only [ones_bits] at eq
  simp only [site,entry,rank_one,Finset.prod_mul_distrib,←map_prod]
  rw [eq,eq]
  simp only [amplitude,spinor,Bool.false_eq_true,if_false,if_true,map_mul,map_pow,scale,Complex.conj_ofReal]
  ring

variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev BasisIndex (V : Type*) (n : ℕ) := V → Fin (n+1)
def povm (n : ℕ) (s : V → Spin) : Matrix (BasisIndex V n) (BasisIndex V n) ℂ :=
  fun i j => ∏ v, site n (s v) (i v) (j v)
def areaV (V : Type*) [Fintype V] := Measure.pi (fun _ : V => area)
instance (V : Type*) [Fintype V] : IsProbabilityMeasure (areaV V) := by unfold areaV; infer_instance

theorem povm_continuous (n : ℕ) (i j : BasisIndex V n) :
    Continuous (fun s : V → Spin => povm n s i j) := by
  have hp (a b : Bool) : Continuous (fun s : Spin => projector s a b) := by
    cases a <;> cases b <;> unfold projector
    all_goals first | fun_prop | apply Continuous.div_const
    · exact Complex.equivRealProdCLM.symm.continuous.comp (show Continuous (fun s : Spin => (s.val 0,-s.val 1)) by fun_prop)
    · exact Complex.equivRealProdCLM.symm.continuous.comp (show Continuous (fun s : Spin => (s.val 0,s.val 1)) by fun_prop)
  apply continuous_finsetProd _
  intro v _
  unfold site entry
  fun_prop

def manyAmplitude {n : ℕ} (s : V → Spin) (i : BasisIndex V n) :=
  ∏ v, amplitude (s v) (i v)

theorem povm_entry (n : ℕ) (s : V → Spin) (i j : BasisIndex V n) :
    povm n s i j=(n+1:ℂ)^Fintype.card V * conj (manyAmplitude s i) * manyAmplitude s j := by
  simp [povm,site_amplitude,Finset.prod_mul_distrib,manyAmplitude,map_prod]

theorem povm_positive (n : ℕ) (s : V → Spin) : (povm n s).PosSemidef := by
  have hg := (Matrix.posSemidef_vecMulVec_star_self (manyAmplitude (n := n) s)).smul
    (show (0:ℝ)≤(n+1:ℝ)^Fintype.card V by positivity)
  convert hg using 1
  ext i j
  simp [povm_entry, Matrix.smul_apply,Matrix.vecMulVec,Pi.star_apply,RCLike.star_def,
    Complex.real_smul,mul_assoc]

theorem amplitude_row (n : ℕ) (s : V → Spin) (i : BasisIndex V n) :
    manyAmplitude s i = DiamondPatchLaw.row (fun _ : V => n) (fun p => frame (s p.1) p.2) i := by
  simp [DiamondSpinor.row_binary,Foundations.Spin.spinConfigurationScale,Foundations.Spin.spinNormalization,
    manyAmplitude,amplitude,scale,Finset.prod_mul_distrib,mul_assoc]

theorem trace_density (n : ℕ) (R : Matrix (BasisIndex V n) (BasisIndex V n) ℂ) (s : V → Spin) :
    (R*povm n s).trace=(n+1:ℂ)^Fintype.card V * DiamondPatchLaw.quadratic
      (DiamondPatchLaw.row (fun _ : V => n) (fun p => frame (s p.1) p.2)) R := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,dotProduct,povm_entry,amplitude_row,
    DiamondPatchLaw.quadratic,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem product_identity (n : ℕ) :
    DiamondMeasurement.quant (areaV V) (povm n) (fun _ => 1)=1 := by
  ext i j
  simp only [DiamondMeasurement.quant,povm,one_mul,areaV]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : V => area) (fun v s => site n s (i v) (j v))]
  simp only [site_identity,Matrix.one_apply]
  by_cases h : i=j
  · subst j; simp
  · obtain ⟨x,hx⟩ := Function.ne_iff.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx)

theorem product_height (n : ℕ) (v : V) : DiamondMeasurement.quant (areaV V) (povm n)
    (fun s => ((s v).val 2:ℂ)) = Matrix.diagonal (fun i => ((n:ℂ)-2*(i v).val)/(n+2)) := by
  ext i j
  let f (x : V) (s : Spin) := (if x=v then (s.val 2:ℂ) else 1)*site n s (i x) (j x)
  have he (s : V → Spin) : (s v).val 2 * povm n s i j = ∏ x, f x (s x) := by
    simp only [f,povm,Finset.prod_mul_distrib]
    congr 1
    simp
  simp only [DiamondMeasurement.quant,he,areaV,integral_fintype_prod_eq_prod]
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
  have remain (x : V) (hx : x∈Finset.univ.erase v) :
      (∫ s, f x s ∂area) = if i x=j x then (1:ℂ) else 0 := by
    simp [f,(Finset.mem_erase.mp hx).1,site_identity,Matrix.one_apply]
  simp only [Finset.prod_congr rfl remain]
  simp only [f,if_pos rfl,ite_true,site_height]
  by_cases e : i=j
  · subst j; simp
  · obtain ⟨y,hy⟩ := Function.ne_iff.mp e
    rw [Matrix.diagonal_apply_ne _ e]
    by_cases h : y=v
    · subst y; simp [Matrix.diagonal_apply_ne _ hy]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩) (if_neg hy),mul_zero]

open DiamondState DiamondWalk DiamondLocalAlgebra

def cubeSymbol {W : Finset Site} (M L : ℕ) (h : cube L ⊆ W) (s : W → Spin) : ℝ :=
  (2*(L:ℝ)^3)⁻¹ * ∑ x : cube L, (sign x.val*(2*M+1))*(s ⟨x.val,h x.property⟩).val 2

theorem cube_quant {W : Finset Site} (M L : ℕ) (h : cube L ⊆ W) :
    DiamondMeasurement.quant (areaV W) (povm (4*M)) (fun s => (cubeSymbol M L h s:ℂ)) =
      Matrix.diagonal (fun i => eigenvalue M L (restrictConfig h i)) := by
  let v (x : cube L) : W := ⟨x.val,h x.property⟩
  let c (x : cube L) := (sign x.val:ℂ)*(2*M+1)
  have eq (i j : Config M W) (s : W → Spin) : (cubeSymbol M L h s:ℂ)*povm (4*M) s i j =
      (2*(L:ℂ)^3)⁻¹ * ∑ x : cube L, c x * (((s (v x)).val 2:ℂ)*povm (4*M) s i j) := by
    simp [cubeSymbol,c,v,Finset.sum_mul,mul_assoc]
  ext i j
  change (∫ s, _ ∂areaV W) = _
  simp_rw [eq]
  rw [integral_const_mul,integral_finsetSum _ (fun x _ =>
    (show Continuous (fun s : W → Spin => c x*(((s (v x)).val 2:ℂ)*povm (4*M) s i j)) by
      have := povm_continuous (4*M) i j; fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
  have axial (x : cube L) := congrFun (congrFun (product_height (4*M) (v x)) i) j
  simp only [DiamondMeasurement.quant] at axial
  simp_rw [integral_const_mul,axial]
  by_cases hij : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,eigenvalue]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    change (sign x.val:ℂ)*(2*M+1)*
      ((((4*M:ℕ):ℂ)-2*(i (v x)).val)/(((4*M:ℕ):ℂ)+2)) =
      (sign x.val:ℂ)*((2*M:ℂ)-(i (v x)).val)
    have hd : (4*(M:ℂ)+2)≠0 := by exact_mod_cast (show 4*M+2≠0 by omega)
    push_cast
    field_simp
    <;> ring
  · simp [Matrix.diagonal_apply_ne _ hij,hij]

/-- The physical staggered spin square is bounded by the second moment
of the measured height in any containing patch, for every mixed state. -/
theorem cube_second {W : Finset Site} {M : ℕ} (ω : State M) (L : ℕ) (h : cube L ⊆ W) :
    (expect ω ((staggeredAverage M L)^2)).re ≤ ∫ s : W → Spin,
      cubeSymbol M L h s ^ 2 * (ω.density W * povm (4*M) s).trace.re ∂areaV W := by
  let A := Matrix.diagonal (fun i : Config M W => eigenvalue M L (restrictConfig h i))
  have ha : A.IsHermitian := by
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    simp [IsSelfAdjoint,eigenvalue,RCLike.star_def,map_sum]
  have hc : Continuous (cubeSymbol M L h) := by unfold cubeSymbol; fun_prop
  have hQ := DiamondMeasurement.second (areaV W) (povm (4*M)) (povm_continuous _) (povm_positive _)
    (product_identity _) _ hc A (ω.density W) ha (ω.positive W) (cube_quant M L h)
  rw [cube_second_on_patch ω W h]
  simpa only [expect,A,sq,Matrix.diagonal_mul_diagonal] using hQ

end
end AKLT.DiamondMagnetic
