/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.PolynomialHomogeneousFactor
import AKLT.ManyPolynomial

/-! Exact site degrees and homogeneous graph-product quotients. -/
noncomputable section
namespace AKLT
open MvPolynomial Foundations.Spin
variable {V : Type*} [Fintype V] [DecidableEq V]

def polynomialSiteWeight (v : V) : V × Fin 2 → ℕ :=
  fun x => if x.1 = v then 1 else 0

/-- A site's weighted exponent is exactly the sum of its two physical exponents. -/
theorem polynomialSiteWeight_exponent (v : V) (e : V × Fin 2 →₀ ℕ) :
    Finsupp.weight (polynomialSiteWeight v) e = e (v,0) + e (v,1) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by intro x; simp)]
  rw [Fintype.sum_prod_type]
  simp [polynomialSiteWeight, Fin.sum_univ_two, nsmul_eq_mul]

/-- Separate homogeneity at every physical site is exactly the
multihomogeneous support condition. -/
theorem manySpinPolynomial_mem_iff_site_homogeneous (d : V → ℕ)
    (p : MvPolynomial (V × Fin 2) ℂ) :
    p ∈ ManySpinPolynomial d ↔ ∀ v, IsWeightedHomogeneous (polynomialSiteWeight v) p (d v) := by
  rw [MvPolynomial.mem_restrictSupport_iff]
  constructor
  · intro support v e nonzero
    rw [polynomialSiteWeight_exponent]
    exact support (MvPolynomial.mem_support_iff.mpr nonzero) v
  · intro homogeneous e support v
    have h := homogeneous v (MvPolynomial.mem_support_iff.mp support)
    rw [polynomialSiteWeight_exponent] at h
    exact h

/-- A nonzero full graph factor and a full-degree product force exactly the
required residual degrees in the quotient. This proves every support condition. -/
theorem manySpinPolynomial_factor_of_mul (g r : V → ℕ)
    (p q : MvPolynomial (V × Fin 2) ℂ) (nonzero : p ≠ 0)
    (hp : p ∈ ManySpinPolynomial g) (product : p * q ∈ ManySpinPolynomial (g + r)) :
    q ∈ ManySpinPolynomial r := by
  apply (manySpinPolynomial_mem_iff_site_homogeneous r q).mpr
  intro v
  exact weightedHomogeneous_factor_of_mul (polynomialSiteWeight v) p q (g v) (r v) nonzero
    ((manySpinPolynomial_mem_iff_site_homogeneous g p).mp hp v)
    ((manySpinPolynomial_mem_iff_site_homogeneous (g + r) (p * q)).mp product v)

end AKLT
