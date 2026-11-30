/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondPatchLaw
import AKLT.DiamondStars
import AKLT.DiamondTomography

/-! The squared determinant of two unit spinors is the staggered spherical
edge kernel. Multiplying this identity on each retained bond gives the
physical coherent weight of a spin-two patch. -/
namespace AKLT.DiamondSpinor
open DiamondStars
open scoped ComplexConjugate InnerProductSpace
noncomputable section

abbrev Spinor := Fin 2 → ℂ
def mass (u : Spinor) := Complex.normSq (u 0) + Complex.normSq (u 1)
def det (u v : Spinor) := u 0*v 1 - u 1*v 0
def vector (u : Spinor) : Space :=
  WithLp.toLp 2 ![2*(conj (u 0)*u 1).re, 2*(conj (u 0)*u 1).im,
    Complex.normSq (u 0)-Complex.normSq (u 1)]

theorem det_identity (u v : Spinor) :
    2*Complex.normSq (det u v) = mass u * mass v - inner ℝ (vector u) (vector v) := by
  simp [det, mass, vector, PiLp.inner_apply, Fin.sum_univ_three,
    Complex.normSq_apply, Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  ring

def direction (u : Spinor) (h : mass u = 1) : Spin := ⟨vector u, by
  apply mem_sphere_zero_iff_norm.mpr
  have hh := det_identity u u
  rw [show det u u = 0 by unfold det; ring, map_zero, h, real_inner_self_eq_norm_sq] at hh
  nlinarith [norm_nonneg (vector u)]⟩

def antipode (s : Spin) : Spin := ⟨-s.val, mem_sphere_zero_iff_norm.mpr (by
  rw [norm_neg,mem_sphere_zero_iff_norm.mp s.property])⟩

theorem squared_bracket (u v : Spinor) (hu : mass u=1) (hv : mass v=1) :
    Complex.normSq (det u v) = kernel (direction u hu) (antipode (direction v hv)) := by
  have h := det_identity u v
  rw [hu,hv] at h
  unfold kernel direction antipode
  simp only [inner_neg_right]
  linarith

theorem graph_weight {V : Type*} [DecidableEq V] (E : Finset (V × V)) (z : V → Spinor)
    (h : ∀ v, mass (z v)=1) :
    Complex.normSq (MvPolynomial.aeval (fun p : V × Fin 2 => z p.1 p.2) (graphBracketProduct E)) =
      ∏ e ∈ E, kernel (direction (z e.1) (h _)) (antipode (direction (z e.2) (h _))) := by
  simp only [graphBracketProduct, map_prod]
  apply Finset.prod_congr rfl
  intro e _
  simpa [graphSpinBracket,det] using squared_bracket (z e.1) (z e.2) (h _) (h _)

open DiamondPatchLaw DiamondWalk DiamondState DiamondPatch Foundations.Spin

theorem row_binary {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ) (z : V × Fin 2 → ℂ)
    (s : SpinConfiguration d) :
    row d z s = (spinConfigurationScale d s : ℂ) *
      ∏ x, z (x,0)^(d x-(s x).val) * z (x,1)^(s x).val := by
  change MvPolynomial.aeval z (manyPolynomialModel d (spinManyBasis d s)).val = _
  rw [manyPolynomialModel_basis, Submodule.coe_smul, map_smul, manySpinMonomialBasis_coe,
    MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type]
  simp [Fin.prod_univ_two,smul_eq_mul]

theorem stereographic_diagonal {V : Finset Site} (ρ : Observable 1 V) (w : V → ℂ) :
    diagonal ρ (fun p => if p.2=0 then 1 else conj (w p.1)) =
      DiamondTomography.coherentValue 4 ρ w := by
  unfold diagonal quadratic DiamondTomography.coherentValue
  simp [row_binary, DiamondTomography.amplitude, DiamondTomography.scale, spinConfigurationScale,
    spinNormalization, map_prod]

/-- The physical weight of every arbitrary mixed spin-two patch state is
the bare staggered Gibbs product times a nonnegative boundary function. -/
theorem physical_boundary_weight (ω : State 1) (hω : FrustrationFree ω) (V : Finset Site)
    (E : Finset (V × V)) (bonds : ∀ e ∈ E, IsBond e.1.val e.2.val) :
    ∃ B : (({x : V // graphSpinDegree E x < 4} × Fin 2) → ℂ) → ℝ,
      (∀ p, 0 ≤ B p) ∧ ∀ (z : V → Spinor) (h : ∀ x, mass (z x)=1),
      diagonal (ω.density V) (fun p => z p.1 p.2) =
        ((∏ e ∈ E, kernel (direction (z e.1) (h _)) (antipode (direction (z e.2) (h _)))) : ℝ) *
        (B (fun p => z p.1.val p.2) : ℂ) := by
  obtain ⟨B,hB,eq⟩ := patch_boundary ω hω V E bonds
  exact ⟨B,hB,fun z h => by rw [eq, graph_weight E z h]⟩

end
end AKLT.DiamondSpinor
