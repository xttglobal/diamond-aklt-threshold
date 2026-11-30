/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondOutcome
import AKLT.DiamondPeriods

/-! Compatibility of coherent outcome laws on nested physical windows.
Integrating over the exterior coordinates gives exactly the identity
on every spectator spin, for every state. -/
namespace AKLT.DiamondMarginal
open scoped ComplexOrder
open MeasureTheory Matrix DiamondStars DiamondSpinor DiamondFrame DiamondState DiamondWalk DiamondMagnetic DiamondOutcome DiamondMeasurement
noncomputable section
variable {V W : Finset Site}

def within (h : V⊆W) (v : V) : W := ⟨v.val,h v.property⟩
def outside (v : ↥(W \ V)) : W := ⟨v.val,(Finset.mem_sdiff.mp v.property).1⟩
def inclusion (h : V⊆W) : V ⊕ ↥(W \ V) → W := Sum.elim (within h) outside
theorem inclusion_bijective (h : V⊆W) : Function.Bijective (inclusion h) := by
  constructor
  · rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun p : W => p.val) e))
    · exact ((Finset.mem_sdiff.mp y.property).2 ((congrArg Subtype.val e) ▸ x.property)).elim
    · exact ((Finset.mem_sdiff.mp x.property).2 ((congrArg Subtype.val e).symm ▸ y.property)).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun p : W => p.val) e))
  · intro x
    by_cases hx : x.val∈V
    · exact ⟨.inl ⟨_,hx⟩,rfl⟩
    · exact ⟨.inr ⟨_,Finset.mem_sdiff.mpr ⟨x.property,hx⟩⟩,rfl⟩

def parts (h : V⊆W) := Equiv.ofBijective _ (inclusion_bijective h)
def join (h : V⊆W) (q : (V → Spin) × ((W \ V : Finset Site) → Spin)) (x : W) :=
  Sum.elim q.1 q.2 ((parts h).symm x)
theorem join_at (h : V⊆W) (q) (i : V ⊕ ↥(W \ V)) :
    join h q (inclusion h i)=Sum.elim q.1 q.2 i := by
  change Sum.elim _ _ ((parts h).symm (parts h i))=_
  rw [Equiv.symm_apply_apply]

theorem split_integral (h : V⊆W) (F : (W → Spin) → ℂ) :
    (∫ s, F s ∂areaV W)=∫ q, F (join h q) ∂(areaV V).prod (areaV (W \ V : Finset Site)) := by
  let a := MeasurableEquiv.sumPiEquivProdPi (fun _ : V ⊕ ↥(W \ V) => Spin)
  let b := MeasurableEquiv.piCongrLeft (fun _ : W => Spin) (parts h)
  let m := a.symm.trans b
  have ha := measurePreserving_sumPiEquivProdPi_symm (fun _ : V ⊕ ↥(W \ V) => area)
  have hb := measurePreserving_piCongrLeft (fun _ : W => area) (parts h)
  have H := ((hb.comp ha).integral_comp m.measurableEmbedding F).symm
  change (∫ s, F s ∂areaV W) = ∫ q, F (m q) ∂_ at H
  have he (q) : m q = join h q := by
    funext x
    obtain ⟨i,rfl⟩ := (parts h).surjective x
    change MeasurableEquiv.piCongrLeft (fun _ : W => Spin) (parts h) _ (parts h i)=Sum.elim q.1 q.2 ((parts h).symm (parts h i))
    rw [MeasurableEquiv.piCongrLeft_apply_apply,Equiv.symm_apply_apply]
    cases i <;> rfl
  simpa only [he,areaV] using H

private theorem all_entries {n : ℕ} (h : V⊆W) (q) (i j : BasisIndex W n) :
    povm n (join h q) i j=
      povm n q.1 (i ∘ within h) (j ∘ within h) * povm n q.2 (i ∘ outside) (j ∘ outside) := by
  unfold povm
  rw [←(parts h).prod_comp,Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro x _
    rw [show join h q (parts h (.inl x))=q.1 x from join_at h q (.inl x)]; rfl
  · apply Finset.prod_congr rfl
    intro x _
    rw [show join h q (parts h (.inr x))=q.2 x from join_at h q (.inr x)]; rfl

theorem quant_restrict (M : ℕ) (h : V⊆W) (f : (V → Spin) → ℂ) :
    quant (areaV W) (povm (4*M)) (fun s => f (s ∘ within h)) =
      extend h (quant (areaV V) (povm (4*M)) f) := by
  ext i j
  have he : (i ∘ outside (V := V) = j ∘ outside (V := V)) ↔ ∀ x : W, x.val∉V → i x=j x := by
    exact ⟨fun eq x hx => congrFun eq ⟨x.val,Finset.mem_sdiff.mpr ⟨x.property,hx⟩⟩,
      fun H => funext fun x => H (outside x) (Finset.mem_sdiff.mp x.property).2⟩
  change (∫ s, f (s ∘ within h) * povm (4*M) s i j ∂areaV W)=_
  rw [split_integral h]
  have inside (q) : join h q ∘ within h=q.1 := funext fun x => join_at h q (.inl x)
  simp_rw [inside,all_entries,←mul_assoc]
  rw [integral_prod_mul (fun s : V → Spin => f s*povm (4*M) s (i ∘ within h) (j ∘ within h))
    (fun s : ↥(W \ V) → Spin => povm (4*M) s (i ∘ outside) (j ∘ outside))]
  have spec := congrFun (congrFun (product_identity (V := ↥(W \ V)) (4*M)) (i ∘ outside)) (j ∘ outside)
  simp only [quant,one_mul,Matrix.one_apply,he] at spec
  rw [spec]
  simp only [DiamondState.extend,mul_ite,mul_one,mul_zero,quant,within,Function.comp_def]

theorem expectation {M : ℕ} (ω : State M) (V : Finset Site) (F : (V → Spin) → ℝ) (hF : Continuous F) :
    Complex.ofReal (∫ s, F s ∂law ω V) = expect ω
      (quant (areaV V) (povm (4*M)) (fun s => (F (stagger s):ℂ))) := by
  let f (s : V → Spin) := (F (stagger s):ℂ)
  have hf : Continuous f := Complex.continuous_ofReal.comp (hF.comp stagger_continuous)
  have self (s : V → Spin) : stagger (stagger s)=s := by
    funext x
    cases b : x.val.2 <;> simp [stagger,reverse,b,antipode]
  have real_trace (s : V → Spin) : ((ω.density V*povm (4*M) s).trace.re:ℂ) =
      (ω.density V*povm (4*M) s).trace := by
    have h := (povm_positive (4*M) s).isHermitian.eq
    have g := (ω.positive V).isHermitian.eq
    have conj_eq : star (ω.density V*povm (4*M) s).trace=(ω.density V*povm (4*M) s).trace := by
      rw [←Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,h,g,Matrix.trace_mul_comm]
    exact Complex.ext rfl (by
      have hi := congrArg Complex.im conj_eq
      simp [RCLike.star_def] at hi ⊢
      linarith)
  rw [integral_law,←integral_complex_ofReal,expect,← first (areaV V) (povm (4*M)) (povm_continuous _) f hf]
  have traceC : Continuous (fun s : V → Spin => (ω.density V*povm (4*M) s).trace) := by
    have h := povm_continuous (V := V) (4*M)
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,dotProduct]; fun_prop
  have pres := integral_map stagger_preserving.aemeasurable (hf.mul traceC).aestronglyMeasurable
  rw [stagger_preserving.map_eq] at pres
  change _=∫ s, f s*(ω.density V*povm (4*M) s).trace ∂areaV V
  simp only [Pi.mul_apply] at pres
  rw [pres]
  apply integral_congr_ae
  exact ae_of_all _ fun s => by simp [density,f,self,real_trace, mul_comm]

theorem marginal {M : ℕ} (ω : State M) (h : V⊆W) (F : (V → Spin) → ℝ) (hF : Continuous F) :
    (∫ s, F (s ∘ within h) ∂law ω W) = ∫ s, F s ∂law ω V := by
  apply Complex.ofReal_injective
  rw [expectation ω W (fun s => F (s ∘ within h)) (hF.comp (continuous_pi fun x => continuous_apply _)),expectation ω V F hF]
  have commute (s : W → Spin) : stagger s ∘ within h=stagger (s ∘ within h) := rfl
  simp_rw [commute]
  rw [quant_restrict M h (fun s => (F (stagger s):ℂ))]
  exact ω.compatible h _

def shifted (V : Finset Site) (t : Cell) := V.image (DiamondPeriods.translate t)
def move (V : Finset Site) (t : Cell) : V ≃ shifted V t :=
  Equiv.ofBijective (fun x => (⟨DiamondPeriods.translate t x.val,Finset.mem_image_of_mem _ x.property⟩ : shifted V t)) (by
    constructor
    · intro x y eq
      have cell := congrArg (fun z : shifted V t => z.val.1) eq
      have side := congrArg (fun z : shifted V t => z.val.2) eq
      exact Subtype.ext (Prod.ext (add_left_cancel cell) side)
    · rintro ⟨_,hx⟩
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨⟨_,hv⟩,rfl⟩)

theorem quant_relabel (M : ℕ) (e : V ≃ W) (f : (V → Spin) → ℂ) :
    quant (areaV W) (povm (4*M)) (fun s => f (s ∘ e)) =
      (quant (areaV V) (povm (4*M)) f).submatrix (fun i => i ∘ e) (fun j => j ∘ e) := by
  ext i j
  let m := MeasurableEquiv.piCongrLeft (fun _ : W => Spin) e
  have h : ∀ s : W → Spin, povm (4*M) s i j=povm (4*M) (s ∘ e) (i ∘ e) (j ∘ e) := by
    intro s
    exact (e.prod_comp (fun w => site (4*M) (s w) (i w) (j w))).symm
  change (∫ s, f (s ∘ e)*povm (4*M) s i j ∂areaV W)=_
  simp_rw [h]
  exact ((measurePreserving_piCongrLeft (fun _ : W => area) e).symm.integral_comp
    m.symm.measurableEmbedding (fun s => f s * povm (4*M) s (i ∘ e) (j ∘ e)))

theorem periodic_expectation {M : ℕ} (ω : State M) (V : Finset Site) (t : Cell)
    (ht : TranslationInvariantAt ω t) (F : (V → Spin) → ℝ) (hF : Continuous F) :
    (∫ s, F (s ∘ move V t) ∂law ω (shifted V t)) = ∫ s, F s ∂law ω V := by
  apply Complex.ofReal_injective
  rw [expectation ω _ (fun s => F (s ∘ move V t)) (hF.comp (continuous_pi fun _ => continuous_apply _)),expectation ω V F hF]
  have commute (s : shifted V t → Spin) : stagger s ∘ move V t=stagger (s ∘ move V t) := rfl
  simp_rw [commute]
  rw [quant_relabel M (move V t) (fun s => (F (stagger s):ℂ))]
  exact ht V _

end
end AKLT.DiamondMarginal
