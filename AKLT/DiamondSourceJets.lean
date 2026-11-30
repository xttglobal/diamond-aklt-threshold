/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondComplexSource
import AKLT.DiamondHolomorphicIntegral

/-! First and second derivatives of the ordinary-torus bond source,
computed under the biased spherical law. -/
namespace AKLT.DiamondSourceJets
open MeasureTheory DiamondStars DiamondComplexSource DiamondTorusLaw Complex Metric
noncomputable section

def accel (δ : ℝ) (i : Fin 3) (s : Spin) : ℂ :=
  (DiamondSource.accel (Real.tanh δ) i s / DiamondSource.base (Real.tanh δ) s : ℝ)
def slope (δ : ℝ) (i : Fin 3) (s : Spin) : ℂ := (DiamondSource.Y (Real.tanh δ) i s:ℝ)

private theorem coeff_cont (δ : ℝ) (i : Fin 3) :
    Continuous (accel δ i) ∧ Continuous (slope δ i) := by
  have hn (s : Spin) : DiamondSource.base (Real.tanh δ) s≠0 := by
    have h := (DiamondSource.normalized_denominator δ s) ▸ DiamondGibbs.denominator_pos δ s
    exact (pos_of_mul_pos_right h (Real.cosh_pos δ).le).ne'
  have hb : Continuous (DiamondSource.base (Real.tanh δ)) := by unfold DiamondSource.base; fun_prop
  have ha : Continuous (DiamondSource.accel (Real.tanh δ) i) := by unfold DiamondSource.accel; fun_prop
  have hs : Continuous (DiamondSource.slope (Real.tanh δ) i) := by unfold DiamondSource.slope; fun_prop
  exact ⟨Complex.continuous_ofReal.comp (ha.div hb hn),Complex.continuous_ofReal.comp (hs.div hb hn)⟩

def dr (δ : ℝ) (i : Fin 3) (j : Fin 4) (z : ℂ) (p : Params) :=
  let h := ((p.1 j).val:ℂ)
  h*(sinh (z*h)*accel δ i p.2+cosh (z*h)*slope δ i p.2)
def ddr (δ : ℝ) (i : Fin 3) (j : Fin 4) (z : ℂ) (p : Params) :=
  let h := ((p.1 j).val:ℂ)
  h^2*(cosh (z*h)*accel δ i p.2+sinh (z*h)*slope δ i p.2)

theorem rat_derivs (δ : ℝ) (i : Fin 3) (j : Fin 4) (z : ℂ) (p : Params) :
    HasDerivAt (fun w => ratio δ i j (w,p)) (dr δ i j z p) z ∧
    HasDerivAt (fun w => dr δ i j w p) (ddr δ i j z p) z := by
  let h := ((p.1 j).val:ℂ)
  let a := accel δ i p.2
  let b := slope δ i p.2
  have d : HasDerivAt (fun w : ℂ => w*h) h z := by simpa using (hasDerivAt_id z).mul_const h
  refine ⟨?_,?_⟩
  · apply (((hasDerivAt_const z (1:ℂ)).add ((d.ccosh.sub_const 1).mul_const a)).add (d.csinh.mul_const b)).congr_deriv
    dsimp only [dr,h,a,b]; ring
  · apply ((d.csinh.mul_const a |>.add (d.ccosh.mul_const b)).const_mul h).congr_deriv
    dsimp only [ddr,h,a,b]; ring

def logTerm (δ : ℝ) (i : Fin 3) (j : Fin 4) (z : ℂ) (p : Params) :=
  log (ratio δ i j (z,p))
def first (δ : ℝ) (i : Fin 3) (j : Fin 4) (z : ℂ) (p : Params) :=
  dr δ i j z p / ratio δ i j (z,p)
def second (δ : ℝ) (i : Fin 3) (j : Fin 4) (z : ℂ) (p : Params) :=
  ddr δ i j z p / ratio δ i j (z,p)-(first δ i j z p)^2

theorem log_derivs (δ : ℝ) (i : Fin 3) (j : Fin 4) (p : Params) (z : ℂ)
    (h : ratio δ i j (z,p)∈slitPlane) :
    HasDerivAt (fun w => logTerm δ i j w p) (first δ i j z p) z ∧
    HasDerivAt (fun w => first δ i j w p) (second δ i j z p) z := by
  obtain ⟨d,e⟩ := rat_derivs δ i j z p
  have hn := Complex.slitPlane_ne_zero h
  refine ⟨d.clog h,(e.div d hn).congr_deriv ?_⟩
  unfold second first
  field_simp [hn] <;> ring

private theorem regular (δ : ℝ) (i : Fin 3) (j : Fin 4) (q : ℂ × Params)
    (h : ratio δ i j q∈slitPlane) : ContinuousAt (logTerm δ i j).uncurry q ∧
      ContinuousAt (first δ i j).uncurry q ∧ ContinuousAt (second δ i j).uncurry q := by
  have ha := (coeff_cont δ i).1.comp (continuous_snd.comp continuous_snd : Continuous (fun p : ℂ × Params => p.2.2))
  have hb := (coeff_cont δ i).2.comp (continuous_snd.comp continuous_snd : Continuous (fun p : ℂ × Params => p.2.2))
  have c : Continuous (fun q : ℂ × Params => ((q.2.1 j).val:ℂ)) := by fun_prop
  have arg := (continuous_fst (Y := Params) (X := ℂ)).mul c
  have sh := Complex.continuous_sinh.comp arg
  have ch := Complex.continuous_cosh.comp arg
  have rd : Continuous (dr δ i j).uncurry := c.mul ((sh.mul ha).add (ch.mul hb))
  have rdd : Continuous (ddr δ i j).uncurry := (c.pow 2).mul ((ch.mul ha).add (sh.mul hb))
  have r := (ratio_continuous δ i j).continuousAt (x := q)
  have fst : ContinuousAt (first δ i j).uncurry q := rd.continuousAt.div r (Complex.slitPlane_ne_zero h)
  exact ⟨r.clog h,fst,(rdd.continuousAt.div r (Complex.slitPlane_ne_zero h)).sub (fst.pow 2)⟩

variable {L : ℕ}
abbrev Factor := ℂ → Params → ℂ
def exponent (M : ℕ) (terms : Fin 4 → Factor) (a : Site L → Profile) (z : ℂ) (s : Site L → Spin) :=
  (-((4*M+2:ℕ):ℂ)/4)*(∑ v, ∑ j, terms j z (a v,s v))
def tilted (M : ℕ) (δ : ℝ) (i : Fin 3) (a : Site L → Profile) (z : ℂ) (s : Site L → Spin) :=
  exp (exponent M (logTerm δ i) a z s)
def partition (M : ℕ) (δ : ℝ) (i : Fin 3) (a : Site L → Profile) (z : ℂ) :=
  ∫ s, tilted M δ i a z s ∂finiteLaw L M δ

private theorem exp_derivs (M : ℕ) (δ : ℝ) (i : Fin 3) (a : Site L → Profile) (s : Site L → Spin)
    (z : ℂ) (h : ∀ p : Params, ∀ j, ratio δ i j (z,p)∈slitPlane) :
    let F := fun w => tilted M δ i a w s
    let G := fun w => exponent M (first δ i) a w s
    let H := fun w => exponent M (second δ i) a w s
    HasDerivAt F (F z*G z) z ∧ HasDerivAt (fun w => F w*G w) (F z*(G z^2+H z)) z := by
  have derivSum (f g : Fin 4 → Factor) (d : ∀ v j, HasDerivAt (fun w => f j w (a v,s v)) (g j z (a v,s v)) z) :
      HasDerivAt (fun w => exponent M f a w s) (exponent M g a z s) z :=
    (HasDerivAt.fun_sum fun v _ => HasDerivAt.fun_sum fun j _ => d v j).const_mul _
  have d₁ := (derivSum _ _ fun v j => (log_derivs δ i j _ z (h _ j)).1).cexp
  have d₂ := derivSum _ _ fun v j => (log_derivs δ i j _ z (h _ j)).2
  refine ⟨d₁,(d₁.mul d₂).congr_deriv ?_⟩
  dsimp only [tilted]; ring

private theorem econt (M : ℕ) (f : Fin 4 → Factor) (a : Site L → Profile) (z : ℂ)
    (h : ∀ p : Params, ∀ j, ContinuousAt (f j).uncurry (z,p)) (s : Site L → Spin) :
    ContinuousAt (exponent M f a).uncurry (z,s) := by
  apply ContinuousAt.mul continuousAt_const
  apply tendsto_finsetSum
  intro v _
  apply tendsto_finsetSum
  intro j _
  have lift : Continuous (fun q : ℂ × (Site L → Spin) => (q.1,a v,q.2 v)) := by fun_prop
  exact (h (a v,s v) j).comp (x := (z,s)) (f := fun q : ℂ × (Site L → Spin) => (q.1,a v,q.2 v)) lift.continuousAt

theorem derivatives (M : ℕ) (δ : ℝ) (i : Fin 3) (a : Site L → Profile) {r : ℝ}
    (valid : ∀ z∈ball (0:ℂ) r, ∀ p : Params, ∀ j, ratio δ i j (z,p)∈slitPlane)
    {z : ℂ} (hz : z∈ball 0 r) :
    let F := tilted M δ i a
    let G := exponent M (first δ i) a
    let H := exponent M (second δ i) a
    HasDerivAt (partition M δ i a) (∫ s, F z s*G z s ∂finiteLaw L M δ) z ∧
      HasDerivAt (fun w => ∫ s, F w s*G w s ∂finiteLaw L M δ)
        (∫ s, F z s*(G z s^2+H z s) ∂finiteLaw L M δ) z := by
  let F := tilted M δ i a
  let G := exponent M (first δ i) a
  let H := exponent M (second δ i) a
  have cF (w) (hw : w∈ball (0:ℂ) r) (s : Site L → Spin) : ContinuousAt F.uncurry (w,s) :=
    (econt M _ a w (fun p j => (regular δ i j (w,p) (valid w hw p j)).1) s).cexp
  have cG (w) (hw : w∈ball (0:ℂ) r) (s : Site L → Spin) : ContinuousAt G.uncurry (w,s) :=
    econt M _ a w (fun p j => (regular δ i j (w,p) (valid w hw p j)).2.1) s
  have cH (w) (hw : w∈ball (0:ℂ) r) (s : Site L → Spin) : ContinuousAt H.uncurry (w,s) :=
    econt M _ a w (fun p j => (regular δ i j (w,p) (valid w hw p j)).2.2) s
  have d (s : Site L → Spin) (w) (hw : w∈ball (0:ℂ) r) := exp_derivs M δ i a s w (valid w hw)
  have cSecond (w) (hw : w∈ball (0:ℂ) r) (s : Site L → Spin) :
      ContinuousAt (fun q : ℂ × (Site L → Spin) => F q.1 q.2*(G q.1 q.2^2+H q.1 q.2)) (w,s) := by
    simpa only [Function.uncurry,Pi.mul_def,Pi.add_def,Pi.pow_def] using
      (cF w hw s).mul (((cG w hw s).pow 2).add (cH w hw s))
  exact ⟨DiamondHolomorphicIntegral.derivative _ F (fun w s => F w s*G w s) cF
    (fun w hw s => (cF w hw s).mul (cG w hw s)) (fun w hw s => (d s w hw).1) hz,
    DiamondHolomorphicIntegral.derivative _ (fun w s => F w s*G w s) (fun w s => F w s*(G w s^2+H w s))
      (fun w hw s => (cF w hw s).mul (cG w hw s)) cSecond
      (fun w hw s => (d s w hw).2) hz⟩

end
end AKLT.DiamondSourceJets
