/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.Bidegree

/-! # Diagonal SU(2) action on bidegree polynomials

Each variable pair carries covariant column
substitution. The two separate degrees are preserved by this action.
-/

noncomputable section
namespace Foundations.Spin

/-- The simultaneous column substitution on both variable pairs. -/
def spinBiPolynomialAction (g : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial SpinBiVariable ℂ →ₐ[ℂ] MvPolynomial SpinBiVariable ℂ :=
  MvPolynomial.aeval fun i => ∑ j : Fin 2, g j i.2 • MvPolynomial.X (i.1, j)

@[simp] theorem spinBiPolynomialAction_X (g : Matrix (Fin 2) (Fin 2) ℂ) (i : SpinBiVariable) :
    spinBiPolynomialAction g (MvPolynomial.X i) =
      ∑ j : Fin 2, g j i.2 • MvPolynomial.X (i.1, j) := MvPolynomial.aeval_X _ _

/-- The diagonal action has the group multiplication order. -/
theorem spinBiPolynomialAction_mul (g h : Matrix (Fin 2) (Fin 2) ℂ) :
    spinBiPolynomialAction (g * h) = (spinBiPolynomialAction g).comp (spinBiPolynomialAction h) := by
  ext1 i
  simp only [AlgHom.comp_apply, spinBiPolynomialAction_X, map_sum, map_smul,
    Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]

@[simp] theorem spinBiPolynomialAction_one : spinBiPolynomialAction 1 = AlgHom.id ℂ _ := by
  ext1 i
  simp [Matrix.one_apply]

/-- Weighted homogeneous substitution when every generator keeps its own weight. -/
theorem spinWeighted_aeval {σ τ M : Type*} [AddCommMonoid M]
    {w : σ → M} {v : τ → M} {d : M} {p : MvPolynomial σ ℂ}
    (hp : p.IsWeightedHomogeneous w d) (f : σ → MvPolynomial τ ℂ)
    (hf : ∀ i, (f i).IsWeightedHomogeneous v (w i)) :
    (MvPolynomial.aeval f p).IsWeightedHomogeneous v d := by
  classical
  change (MvPolynomial.eval₂ MvPolynomial.C f p).IsWeightedHomogeneous v d
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro e he
  rw [← zero_add d]
  apply MvPolynomial.IsWeightedHomogeneous.mul (MvPolynomial.isWeightedHomogeneous_C v _) _
  convert! MvPolynomial.IsWeightedHomogeneous.prod e.support (fun i => f i ^ e i)
    (fun i => e i • w i) (fun i _ => (hf i).pow (e i)) using 1
  rw [Finsupp.mem_support_iff] at he
  rw [← hp he, Finsupp.weight_apply]
  rfl

/-- Simultaneous substitution preserves both homogeneous degrees. -/
theorem spinBiPolynomialAction_bidegree {n m : ℕ} {p : MvPolynomial SpinBiVariable ℂ}
    (hp : p.IsWeightedHomogeneous spinBiWeight (n, m)) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    (spinBiPolynomialAction g p).IsWeightedHomogeneous spinBiWeight (n, m) := by
  apply spinWeighted_aeval hp
  intro i
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro j _
  apply (MvPolynomial.weightedHomogeneousSubmodule ℂ spinBiWeight (spinBiWeight i)).smul_mem
  exact MvPolynomial.isWeightedHomogeneous_X ℂ spinBiWeight (i.1, j)

/-- The constructed action on the bidegree submodule. -/
def biPolySpinAction (n m : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    BiPolySpin n m →ₗ[ℂ] BiPolySpin n m where
  toFun p := ⟨spinBiPolynomialAction g p, spinBiPolynomialAction_bidegree p.property g⟩
  map_add' p q := Subtype.ext ((spinBiPolynomialAction g).map_add p q)
  map_smul' c p := Subtype.ext ((spinBiPolynomialAction g).toLinearMap.map_smul c p)

/-- The diagonal SU(2) representation on bidegree polynomials. -/
def biPolySpinRep (n m : ℕ) : Representation ℂ SU2 (BiPolySpin n m) where
  toFun g := biPolySpinAction n m g.val
  map_one' := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    exact congrArg (fun f : MvPolynomial SpinBiVariable ℂ →ₐ[ℂ] MvPolynomial SpinBiVariable ℂ => f p.val)
      spinBiPolynomialAction_one
  map_mul' g h := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    exact congrArg (fun f : MvPolynomial SpinBiVariable ℂ →ₐ[ℂ] MvPolynomial SpinBiVariable ℂ => f p.val)
      (spinBiPolynomialAction_mul g.val h.val)

end Foundations.Spin
