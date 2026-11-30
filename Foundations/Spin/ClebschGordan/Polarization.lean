/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Spin.ClebschGordan.Bracket

/-! # Equivariant bidegree polarization

Substitute x₁+x₂,y₁+y₂ and extract the chosen
bidegree. Diagonal substitution commutes with bidegree extraction,
so this constructs group-equivariant maps.
-/

noncomputable section
namespace Foundations.Spin

/-- The polarization substitution into two pairs of variables. -/
def spinPolarization : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial SpinBiVariable ℂ :=
  MvPolynomial.aeval fun i => MvPolynomial.X (0, i) + MvPolynomial.X (1, i)

@[simp] theorem spinPolarization_X (i : Fin 2) :
    spinPolarization (MvPolynomial.X i) = MvPolynomial.X (0, i) + MvPolynomial.X (1, i) :=
  MvPolynomial.aeval_X _ _

/-- Polarization is equivariant for the polynomial matrix actions. -/
theorem spinPolarization_intertwines (g : Matrix (Fin 2) (Fin 2) ℂ) :
    (spinBiPolynomialAction g).comp spinPolarization =
      spinPolarization.comp (spinPolynomialAction g) := by
  ext1 i
  simp only [AlgHom.comp_apply, spinPolarization_X, map_add,
    spinBiPolynomialAction_X, spinPolynomialAction_X, map_sum, map_smul,
    smul_add, Finset.sum_add_distrib]

/-- The diagonal polynomial action commutes with every bidegree projection. -/
theorem spinBiPolynomialAction_component (g : Matrix (Fin 2) (Fin 2) ℂ)
    (n m : ℕ) (p : MvPolynomial SpinBiVariable ℂ) :
    MvPolynomial.weightedHomogeneousComponent spinBiWeight (n, m) (spinBiPolynomialAction g p) =
      spinBiPolynomialAction g (MvPolynomial.weightedHomogeneousComponent spinBiWeight (n, m) p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    have hd := MvPolynomial.isWeightedHomogeneous_monomial spinBiWeight d c rfl
    have ha := spinWeighted_aeval hd (fun i => ∑ j : Fin 2, g j i.2 • MvPolynomial.X (i.1, j))
      (by
        intro i
        apply MvPolynomial.IsWeightedHomogeneous.sum
        intro j _
        apply (MvPolynomial.weightedHomogeneousSubmodule ℂ spinBiWeight (spinBiWeight i)).smul_mem
        exact MvPolynomial.isWeightedHomogeneous_X ℂ spinBiWeight (i.1, j))
    change (spinBiPolynomialAction g (MvPolynomial.monomial d c)).IsWeightedHomogeneous
      spinBiWeight (Finsupp.weight spinBiWeight d) at ha
    rw [MvPolynomial.weightedHomogeneousComponent_of_mem ha,
      MvPolynomial.weightedHomogeneousComponent_of_mem hd]
    split <;> simp
  | add p q hp hq => simp only [map_add, hp, hq]

/-- Bidegree extraction of the polarization of a homogeneous polynomial. -/
def polySpinPolarization (n m : ℕ) : PolySpin (n + m) →ₗ[ℂ] BiPolySpin n m where
  toFun p := ⟨MvPolynomial.weightedHomogeneousComponent spinBiWeight (n, m) (spinPolarization p.val),
    MvPolynomial.weightedHomogeneousComponent_mem spinBiWeight _ _⟩
  map_add' p q := by apply Subtype.ext; simp
  map_smul' c p := by apply Subtype.ext; simp

/-- The bidegree polarization intertwines the SU(2) representations. -/
theorem polySpinPolarization_intertwines (n m : ℕ) (g : SU2) (p : PolySpin (n + m)) :
    polySpinPolarization n m (polySpinRep (n + m) g p) =
      biPolySpinRep n m g (polySpinPolarization n m p) := by
  apply Subtype.ext
  change MvPolynomial.weightedHomogeneousComponent spinBiWeight (n, m)
      (spinPolarization (spinPolynomialAction g.val p.val)) = _
  have hh := congrArg (fun f : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial SpinBiVariable ℂ => f p.val)
    (spinPolarization_intertwines g.val)
  change spinBiPolynomialAction g.val (spinPolarization p.val) =
    spinPolarization (spinPolynomialAction g.val p.val) at hh
  rw [← hh, spinBiPolynomialAction_component]
  rfl

end Foundations.Spin
