/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondMagnetic
import AKLT.DiamondCovariance

/-! The normalized-spinor measurements separate spin-two density matrices.
These identities allow a change of spin frame at every site. -/
namespace AKLT.DiamondQuantumTomography
open DiamondStars DiamondFrame DiamondMagnetic DiamondAzimuth DiamondSphericalTensor
open DiamondSpinor DiamondPatchLaw DiamondState DiamondWalk Foundations.Spin Matrix
open scoped ComplexConjugate
noncomputable section

private def bitIndex (b : Bool) : Fin 2 := if b then 1 else 0
theorem qubit_entry (u : Spinor) (hu : mass u=1) (a b : Bool) :
    projector (direction u hu) a b = u (bitIndex a)*conj (u (bitIndex b)) := by
  unfold mass at hu
  cases a <;> cases b
  · simp only [projector,direction,vector,bitIndex,if_false,Matrix.cons_val_zero,Complex.mul_conj]
    apply congrArg Complex.ofReal
    change (1+(Complex.normSq (u 0)-Complex.normSq (u 1)))/2=Complex.normSq (u 0)
    linarith
  · apply Complex.ext <;> simp [projector,direction,vector,bitIndex,Complex.div_ofNat_re,Complex.div_ofNat_im,
      Complex.mul_re,Complex.mul_im] <;> ring
  · apply Complex.ext <;> simp [projector,direction,vector,bitIndex,Complex.div_ofNat_re,Complex.div_ofNat_im,
      Complex.mul_re,Complex.mul_im] <;> ring
  · simp only [projector,direction,vector,bitIndex,if_true,Complex.mul_conj]
    apply congrArg Complex.ofReal
    change (1-(Complex.normSq (u 0)-Complex.normSq (u 1)))/2=Complex.normSq (u 1)
    linarith

def localRow {n : ℕ} (u : Spinor) (i : Fin (n+1)) := scale i*(u 0)^(n-i.val)*(u 1)^i.val

theorem site_unit (n : ℕ) (u : Spinor) (hu : mass u=1) (i j : Fin (n+1)) :
    DiamondMagnetic.site n (direction u hu) i j=(n+1:ℂ)*conj (localRow u i)*localRow u j := by
  have h (l : Fin (n+1)) := product_bits (bits l) (fun b => u (bitIndex b))
  simp only [ones_bits,bitIndex,Bool.false_eq_true,if_true,if_false] at h
  simp only [DiamondMagnetic.site,entry,qubit_entry,Finset.prod_mul_distrib,←map_prod]
  simp only [bitIndex]
  rw [h,h]
  simp only [localRow,map_mul,map_pow,scale,Complex.conj_ofReal]
  ring

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem unit_trace (n : ℕ) (Q : Matrix (BasisIndex V n) (BasisIndex V n) ℂ)
    (u : V → Spinor) (hu : ∀ x, mass (u x)=1) :
    (Q * povm n (fun x => direction (u x) (hu x))).trace =
    (n+1:ℂ)^Fintype.card V * quadratic (row (fun _ : V => n) (fun p => u p.1 p.2)) Q := by
  have r (i : BasisIndex V n) : (∏ v, localRow (u v) (i v)) =
      row (fun _ : V => n) (fun p => u p.1 p.2) i := by
    simp [row_binary,spinConfigurationScale,spinNormalization,localRow,scale,Finset.prod_mul_distrib,mul_assoc]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,povm,site_unit,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,←map_prod,r,quadratic,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem transformed {I : Type*} [Fintype I] (r : I → ℂ) (U Q : Matrix I I ℂ) :
    quadratic (r ᵥ* U) Q=quadratic r (U*Q*U.conjTranspose) := by
  have e (v : I → ℂ) (A : Matrix I I ℂ) : quadratic v A=(v ᵥ* A) ⬝ᵥ star v := by
    simp only [quadratic,Matrix.vecMul,dotProduct,Pi.star_apply,RCLike.star_def,Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [e,e,star_vecMul,dotProduct_mulVec,vecMul_vecMul,vecMul_vecMul,Matrix.mul_assoc]

theorem row_scale (n : ℕ) (a : V → ℂ) (z : V × Fin 2 → ℂ) (i : BasisIndex V n) :
    row (fun _ : V => n) (fun p => a p.1*z p) i =
    (∏ v, a v^n)*row (fun _ : V => n) z i := by
  have term (v : V) : (a v*z (v,0))^(n-(i v).val)*(a v*z (v,1))^(i v).val =
      a v^n*(z (v,0)^(n-(i v).val)*z (v,1)^(i v).val) := by
    calc
      _ = (a v^(n-(i v).val)*a v^(i v).val)*(z (v,0)^(n-(i v).val)*z (v,1)^(i v).val) := by
        rw [mul_pow,mul_pow]; ring
      _ = _ := by rw [←pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (i v).isLt)]
  simp only [row_binary,term,Finset.prod_mul_distrib]
  ring

theorem separates {S : Finset Site} (Q R : Observable 1 S)
    (h : ∀ u : S → Spinor, (∀ x, mass (u x)=1) →
      diagonal Q (fun p => u p.1 p.2) = diagonal R (fun p => u p.1 p.2)) : Q=R := by
  apply DiamondTomography.coherentValue_injective 4
  funext z
  rw [←stereographic_diagonal,←stereographic_diagonal]
  let t (x : S) := (Real.sqrt (1+Complex.normSq (z x)))⁻¹
  let w (p : S × Fin 2) : ℂ := if p.2=0 then 1 else conj (z p.1)
  have ht (x : S) : 0<t x := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [Complex.normSq_nonneg (z x)]))
  have norm (x : S) : mass (fun b => (t x:ℂ)*w (x,b))=1 := by
    have he := Real.sq_sqrt (show 0≤1+Complex.normSq (z x) by linarith [Complex.normSq_nonneg (z x)])
    simp [mass,w,Complex.normSq_ofReal,←sq,t]
    field_simp
    rw [he,div_self (by linarith [Complex.normSq_nonneg (z x)])]
  have eq := h (fun x b => (t x:ℂ)*w (x,b)) norm
  let D : ℂ := ∏ x, (t x:ℂ)^4
  have hd : D≠0 := Finset.prod_ne_zero_iff.mpr fun x _ => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ht x).ne')
  have cov (A : Observable 1 S) : diagonal A (fun p => (t p.1:ℂ)*w p)=
      (D*conj D)*diagonal A w := by
    have sc := row_scale 4 (fun x : S => (t x:ℂ)) w
    simp only [DiamondPatchLaw.diagonal,quadratic,sc,map_mul,Finset.mul_sum,D]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  change diagonal Q (fun p => (t p.1:ℂ)*w p)=diagonal R (fun p => (t p.1:ℂ)*w p) at eq
  rw [cov,cov] at eq
  exact mul_left_cancel₀ (mul_ne_zero hd ((map_ne_zero (starRingEnd ℂ)).mpr hd)) eq

end
end AKLT.DiamondQuantumTomography
