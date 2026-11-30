/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondStars
import Mathlib.MeasureTheory.Integral.Prod

/-! Uniform deletion cost of a physical site with up to four incident
bonds. The endpoint multipliers can be different on every bond and can
depend on the spin being integrated. -/
namespace AKLT.DiamondSiteDeletion
open MeasureTheory DiamondStars
open scoped InnerProductSpace
noncomputable section

theorem kernel_le_one (s t : Spin) : kernel s t≤1 := by
  have h := real_inner_le_norm s.val t.val
  rw [mem_sphere_zero_iff_norm.mp s.property,mem_sphere_zero_iff_norm.mp t.property] at h
  unfold kernel
  linarith

def localMass {d : ℕ} (M : ℕ) (p : Fin d → Spin) (H : Fin d → C(Spin,ℝ)) :=
  ∫ s, ∏ i, kernel (p i) s^M * H i s ∂area

theorem uniform_mass (M : ℕ) (a b : ℝ) (ha : 0<a) (hb : a≤b) :
    ∃ lo hi : ℝ, 0<lo ∧ 0<hi ∧ ∀ d : ℕ, d≤4 → ∀ p : Fin d → Spin, ∀ H : Fin d → C(Spin,ℝ),
      (∀ i s, a≤H i s ∧ H i s≤b) → lo ≤ localMass M p H ∧ localMass M p H≤hi := by
  choose m B hm h using fun d : Fin 5 => uniform_star_bounds d.val M
  let lows (d : Fin 5) := a^d.val * m d
  let highs (d : Fin 5) := b^d.val
  obtain ⟨d₀,_,h₀⟩ := Finset.exists_min_image Finset.univ lows Finset.univ_nonempty
  obtain ⟨d₁,_,h₁⟩ := Finset.exists_max_image Finset.univ highs Finset.univ_nonempty
  refine ⟨lows d₀,highs d₁,mul_pos (pow_pos ha _) (hm _),pow_pos (ha.trans_le hb) _,?_⟩
  intro d hd p H bound
  let j : Fin 5 := ⟨d,by omega⟩
  have hc : Continuous (fun s => ∏ i, kernel (p i) s^M * H i s) := by unfold kernel; fun_prop
  have hk : Continuous (fun s : Spin => ∏ i, kernel (p i) s^M) := by unfold kernel; fun_prop
  have int {f : Spin → ℝ} (h : Continuous f) : Integrable f area :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  constructor
  · refine (h₀ j (Finset.mem_univ _)).trans ((mul_le_mul_of_nonneg_left (h j p).1 (pow_pos ha d).le).trans ?_)
    rw [DiamondStars.star, ←integral_const_mul]
    apply integral_mono (int (by fun_prop)) (int hc)
    intro s
    dsimp only
    rw [Finset.prod_mul_distrib,mul_comm (a^d)]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => pow_nonneg (kernel_nonneg ..) _)
    simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin d => a)
      (fun _ _ => ha.le) (fun i _ => (bound i s).1)
  · refine LE.le.trans ?_ (h₁ j (Finset.mem_univ _))
    calc
      _ ≤ ∫ _ : Spin, b^d ∂area := by
        apply integral_mono (int hc) (int continuous_const)
        intro s
        have hp (i : Fin d) : kernel (p i) s^M*H i s≤b :=
          (mul_le_of_le_one_left ((ha.le.trans (bound i s).1))
            (pow_le_one₀ (kernel_nonneg ..) (kernel_le_one ..))).trans (bound i s).2
        simpa using Finset.prod_le_prod (s := Finset.univ)
          (fun i _ => mul_nonneg (pow_nonneg (kernel_nonneg ..) _) (ha.le.trans (bound i s).1))
          (fun i _ => hp i)
      _ = _ := by simp [highs,j]

/-- Fubini deletes one site from a partition integral. Both comparison
constants are independent of the number and the values of all other spins. -/
theorem eliminate {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P] [MeasurableSpace P] [BorelSpace P]
    [SecondCountableTopology P] (μ : Measure P) [IsFiniteMeasure μ] (F : C(P,ℝ))
    (H : C(P × Spin,ℝ)) (nonneg : ∀ p, 0≤F p) (lo hi : ℝ)
    (mass : ∀ p, lo≤∫ s, H (p,s) ∂area) (mass' : ∀ p, (∫ s, H (p,s) ∂area)≤hi) :
    lo*(∫ p, F p ∂μ) ≤ ∫ q : P × Spin, F q.1*H q ∂μ.prod area ∧
      (∫ q : P × Spin, F q.1*H q ∂μ.prod area) ≤ hi*(∫ p, F p ∂μ) := by
  have hc : Continuous (fun p => ∫ s, H (p,s) ∂area) := by
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := area) (f := fun p s => H (p,s)) H.continuous isCompact_univ
  have int {g : P → ℝ} (h : Continuous g) : Integrable g μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod (fun q : P × Spin => F q.1 * H q) (((F.continuous.comp continuous_fst).mul H.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  simp only [integral_const_mul]
  constructor
  · rw [←integral_const_mul]
    apply integral_mono (int (by fun_prop)) (int (by fun_prop))
    intro p
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (mass p) (nonneg p)
  · rw [←integral_const_mul]
    apply integral_mono (int (by fun_prop)) (int (by fun_prop))
    intro p
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (mass' p) (nonneg p)

end
end AKLT.DiamondSiteDeletion
