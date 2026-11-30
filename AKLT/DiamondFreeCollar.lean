/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondOutcome
import AKLT.DiamondLinearWalk
import AKLT.DiamondStarComparison

/-! The comparison of the physical coherent outcome to the free spherical
law after deleting the layer of B stars incident to the pin set. -/
namespace AKLT.DiamondFreeCollar
open MeasureTheory DiamondWalk DiamondState DiamondStars DiamondCollar DiamondPhysicalCollar
open DiamondCollarPartition DiamondMagnetic
noncomputable section

abbrev P (L : ℕ) := pins L → Spin
abbrev X (L : ℕ) := bulk L → Spin
abbrev D (L : ℕ) := ↥(badCenters L)
abbrev Data (L : ℕ) := (P L × X L) × (D L → Spin)

def spin (L : ℕ) (u : Data L) (v : patch L) : Spin :=
  Sum.elim (Sum.elim u.1.1 u.1.2) u.2 ((partition L).symm v)
theorem spin_at (L : ℕ) (u : Data L) (i : Blocks L) :
    spin L u (packedVertex L i)=Sum.elim (Sum.elim u.1.1 u.1.2) u.2 i := by
  change Sum.elim _ _ ((partition L).symm (partition L i))=_
  rw [Equiv.symm_apply_apply]
theorem spin_continuous (L : ℕ) : Continuous (spin L) := by
  apply continuous_pi
  intro v
  rcases h : (partition L).symm v with (p|x)|d <;> simp only [spin,h,Sum.elim_inl,Sum.elim_inr] <;> fun_prop

theorem regroup (L : ℕ) (F : (patch L → Spin) → ℝ) :
    (∫ s, F s ∂areaV (patch L)) = ∫ u, F (spin L u)
      ∂((areaV (pins L)).prod (areaV (bulk L))).prod (areaV (D L)) := by
  let p := MeasurableEquiv.piCongrLeft (fun _ : patch L => Spin) (partition L)
  let b := MeasurableEquiv.sumPiEquivProdPi (fun _ : Blocks L => Spin)
  let a := MeasurableEquiv.sumPiEquivProdPi (fun _ : pins L ⊕ bulk L => Spin)
  let m := (a.symm.prodCongr (MeasurableEquiv.refl (D L → Spin))).trans (b.symm.trans p)
  have h₁ := measurePreserving_piCongrLeft (fun _ : patch L => area) (partition L)
  have h₂ := measurePreserving_sumPiEquivProdPi_symm (fun _ : Blocks L => area)
  have h₃ := (measurePreserving_sumPiEquivProdPi_symm (fun _ : pins L ⊕ bulk L => area)).prod
    (MeasurePreserving.id (areaV (D L)))
  have he := ((h₁.comp (h₂.comp h₃)).integral_comp m.measurableEmbedding F).symm
  change (∫ s, F s ∂areaV (patch L)) = ∫ u, F (m u) ∂_ at he
  have eq (u : Data L) : m u=spin L u := by
    funext x
    obtain ⟨i,rfl⟩ := (partition L).surjective x
    change MeasurableEquiv.piCongrLeft (fun _ : patch L => Spin) (partition L) _ (partition L i)=
      Sum.elim (Sum.elim u.1.1 u.1.2) u.2 ((partition L).symm (partition L i))
    rw [MeasurableEquiv.piCongrLeft_apply_apply,Equiv.symm_apply_apply]
    rcases i with (p|x)|d <;> rfl
  simpa only [eq,areaV] using he

def inside (L : ℕ) (e : DiamondTrails.Edge) (he : e∈freeEdges L) (b : Bool) :
    DiamondLinearWalk.endpoint e b ∈ bulk L := by
  obtain ⟨⟨q,i⟩,hm,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨left,right⟩ := free_endpoints L q (Finset.mem_product.mp hm).1 i
  cases b
  · exact left
  · change next ((edgeAt q i).1,false) i∈bulk L
    rw [edgeAt_right]; exact right

def ends (L : ℕ) := DiamondLinearWalk.ends (bulk L) (freeEdges L) (inside L)
def free (L : ℕ) : C(X L,ℝ) :=
  ⟨fun s => ∏ e : freeEdges L, kernel (s ((ends L e).1)) (s ((ends L e).2)),by unfold kernel; fun_prop⟩
theorem free_nn (L : ℕ) (s : X L) : 0≤free L s := Finset.prod_nonneg fun _ _ => kernel_nonneg ..

def bVertex (L : ℕ) (q : centers L) := vertex L (.inr q)
def aVertex (L : ℕ) (q : centers L) (i : Fin 4) := vertex L (.inl (neighbour L q i))
def badAsCenter (L : ℕ) (d : D L) : centers L := ⟨d.val,((bad_iff ..).mp d.property).1⟩
def pinSource (L : ℕ) (d : D L) (i : Fin 4) : P L × X L → Spin :=
  let v := aVertex L (badAsCenter L d) i
  if hp : v.val∈pins L then fun u => u.1 ⟨v.val,hp⟩ else
    fun u => u.2 ⟨v.val,Finset.mem_sdiff.mpr ⟨v.property,by
      simp only [Finset.mem_union,not_or]; exact ⟨hp,deleted_Apart L (d.val-axis i)⟩⟩⟩
theorem pin_continuous (L : ℕ) (d : D L) (i : Fin 4) : Continuous (pinSource L d i) := by
  dsimp only [pinSource]
  split <;> fun_prop

theorem bad_ends (L : ℕ) (u : Data L) (d : D L) (i : Fin 4) :
    spin L u (aVertex L (badAsCenter L d) i) = pinSource L d i u.1 ∧
    spin L u (bVertex L (badAsCenter L d)) = u.2 d := by
  refine ⟨?_,spin_at L u (.inr d)⟩
  dsimp only [pinSource]
  split
  · rename_i h
    exact spin_at L u (.inl (.inl ⟨_,h⟩))
  · exact spin_at L u (.inl (.inr ⟨_,_⟩))

private def bondFactor (L : ℕ) (s : patch L → Spin) (q : centers L) :=
  ∏ i, kernel (s (aVertex L q i)) (s (bVertex L q))
theorem product_centers (L : ℕ) (s : patch L → Spin) :
    (∏ e ∈ edges L, kernel (s e.1) (s e.2)) = ∏ q : centers L, bondFactor L s q := by
  classical
  rw [edges,Finset.prod_image (fun _ _ _ _ h => endpoint_inj L h),Fintype.prod_prod_type]; rfl

private def keptCenter (L : ℕ) (q : keep L) : centers L := ⟨q.val,(Finset.mem_sdiff.mp q.property).1⟩
private def edgeId (L : ℕ) (q : keep L × Fin 4) : freeEdges L :=
  ⟨edgeAt q.1.val q.2,Finset.mem_image.mpr ⟨(q.1.val,q.2),Finset.mem_product.mpr ⟨q.1.property,Finset.mem_univ _⟩,rfl⟩⟩
private theorem edge_bijective (L : ℕ) : Function.Bijective (edgeId L) := by
  refine ⟨?_,?_⟩
  · rintro ⟨q,i⟩ ⟨q',i'⟩ h
    have e : (q.val,i)=(q'.val,i') := edgeAt_inj (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (congrArg (fun p : Cell × Fin 4 => p.1) e)) (congrArg (fun p : Cell × Fin 4 => p.2) e)
  · rintro ⟨_,hm⟩
    obtain ⟨⟨q,i⟩,hq,rfl⟩ := Finset.mem_image.mp hm
    exact ⟨(⟨q,(Finset.mem_product.mp hq).1⟩,i),rfl⟩

theorem kept_product (L : ℕ) (u : Data L) :
    (∏ q : keep L, bondFactor L (spin L u) (keptCenter L q))=free L u.1.2 := by
  let e := Equiv.ofBijective (edgeId L) (edge_bijective L)
  change _=∏ b : freeEdges L, kernel (u.1.2 ((ends L b).1)) (u.1.2 ((ends L b).2))
  rw [←e.prod_comp, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro q _
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨hl,hr⟩ := free_endpoints L q.val q.property i
  have l := spin_at L u (.inl (.inr ⟨_,hl⟩))
  have r := spin_at L u (.inl (.inr ⟨_,hr⟩))
  have pt : (ends L (e (q,i))).2=⟨B q.val,hr⟩ := Subtype.ext (edgeAt_right q.val i)
  rw [pt]
  exact congrArg₂ kernel l r

private def centerId (L : ℕ) : keep L ⊕ D L → centers L := Sum.elim (keptCenter L) (badAsCenter L)
private theorem center_bijective (L : ℕ) : Function.Bijective (centerId L) := by
  constructor
  · rintro (q|q) (t|t) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : centers L => z.val) h))
    · exact ((Finset.mem_sdiff.mp q.property).2 ((congrArg Subtype.val h).symm ▸ t.property)).elim
    · exact ((Finset.mem_sdiff.mp t.property).2 ((congrArg Subtype.val h) ▸ q.property)).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun z : centers L => z.val) h))
  · intro q
    by_cases h : q.val∈badCenters L
    · exact ⟨.inr ⟨_,h⟩,Subtype.ext rfl⟩
    · exact ⟨.inl ⟨_,Finset.mem_sdiff.mpr ⟨q.property,h⟩⟩,Subtype.ext rfl⟩

theorem edge_split (L : ℕ) (u : Data L) :
    (∏ e ∈ edges L, kernel (spin L u e.1) (spin L u e.2))=
      free L u.1.2 * DiamondStarComparison.removed (pinSource L) u.1 u.2 := by
  let e := Equiv.ofBijective (centerId L) (center_bijective L)
  rw [product_centers,←e.prod_comp,Fintype.prod_sum_type]
  change (∏ q : keep L, bondFactor L (spin L u) (keptCenter L q)) *
    (∏ d : D L, bondFactor L (spin L u) (badAsCenter L d)) = _
  rw [kept_product]
  congr 1
  apply Finset.prod_congr rfl
  intro d _
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg₂ kernel (bad_ends L u d i).1 (bad_ends L u d i).2

def restrict (L : ℕ) (s : patch L → Spin) (v : bulk L) : Spin :=
  s ⟨v.val,(Finset.mem_sdiff.mp v.property).1⟩
theorem spin_bulk (L : ℕ) (u : Data L) : restrict L (spin L u)=u.1.2 :=
  funext fun v => spin_at L u (.inl (.inr v))

private def grouped (ω : State 1) (L : ℕ) : C(Data L,ℝ) :=
  ⟨fun u => DiamondOutcome.density ω (patch L) (spin L u),
    (DiamondOutcome.density_continuous ω (patch L)).comp (spin_continuous L)⟩

set_option maxHeartbeats 2000000 in
private theorem grouped_apply (ω : State 1) (L : ℕ) (u : Data L) :
    grouped ω L u=DiamondOutcome.density ω (patch L) (spin L u) := by rw [grouped,ContinuousMap.coe_mk]

theorem total_law (ω : State 1) (L : ℕ) (Y : C(X L,ℝ)) :
    (∫ s, Y (restrict L s) ∂DiamondOutcome.law ω (patch L)) =
    DiamondStarComparison.total (areaV (pins L)) (areaV (bulk L)) (grouped ω L) Y := by
  rw [DiamondOutcome.integral_law,regroup]
  simp only [DiamondStarComparison.total,DiamondReflection.law,areaV,grouped_apply,spin_bulk]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => mul_comm _ _

theorem comparison (ω : State 1) (ff : FrustrationFree ω) (L : ℕ) (Y : C(X L,ℝ))
    (ny : ∀ s, 0≤Y s) (lo hi C : ℝ) (hl : 0<lo) (hn : 0≤hi) (hc : 0≤C)
    (bounds : ∀ p : Fin 4 → Spin, lo≤star 4 1 p ∧ star 4 1 p≤hi)
    (moment : (∫ s, Y s*free L s ∂areaV (bulk L)) ≤ C*∫ s, free L s ∂areaV (bulk L)) :
    (∫ s, Y (restrict L s) ∂DiamondOutcome.law ω (patch L)) ≤ (hi/lo)^(badCenters L).card*C := by
  obtain ⟨B,nb,factor⟩ := DiamondOutcome.factor ω ff L
  let z := Classical.choice (NormedSpace.sphere_nonempty_rclike (𝕜 := ℝ) (E := Space)
    (by norm_num : (0:ℝ)≤1))
  have hk : kernel z z=1 := by
    simp [kernel,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp z.property]
  have hr (u : P L × X L) (s : D L → Spin) : grouped ω L (u,s)=
      B u.1 * free L u.2 * DiamondStarComparison.removed (pinSource L) u s := by
    have hpin : (fun p : pins L => spin L (u,s) ⟨p.val,pin_patch L p.property⟩)=u.1 :=
      funext fun p => spin_at L (u,s) (.inl (.inl p))
    have eq := factor (spin L (u,s))
    rw [hpin,edge_split,←mul_assoc] at eq
    rw [grouped_apply]
    exact eq
  have H := DiamondStarComparison.comparison (areaV (pins L)) (areaV (bulk L)) (pinSource L)
    (pin_continuous L) B nb (free L) (free_nn L) (fun _ => z) (by simp [free,hk])
    (grouped ω L) hr Y ny lo hi C hl hn hc bounds moment
  rw [←total_law,←total_law] at H
  simpa [D] using H

def w (L : ℕ) (s : bulk L) : ℝ := if s.val∈cube L then 1 else 0
def cubePoint (L : ℕ) (x : cube L) : bulk L := ⟨x.val,cube_bulk L x.property⟩
private theorem subset_sum {S W : Finset Site} (h : S⊆W) (f : W → ℝ) :
    (∑ x : W, (if x.val∈S then 1 else 0)*f x)=∑ x : S, f ⟨x.val,h x.property⟩ := by
  simp only [ite_mul,one_mul,zero_mul]
  rw [←Finset.sum_filter]
  apply Finset.sum_bij (fun x hx => (⟨x.val,(Finset.mem_filter.mp hx).2⟩ : S))
  · intros; exact Finset.mem_univ _
  · intro x _ y _ e; exact Subtype.ext (congrArg (fun p : S => p.val) e)
  · intro x _
    let y : W := ⟨x.val,h x.property⟩
    have hy : y∈Finset.univ.filter (fun z : W => z.val∈S) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property⟩
    exact ⟨y,hy,rfl⟩
  · intros; rfl

theorem cube_sum (L : ℕ) (f : bulk L → ℝ) :
    (∑ x, w L x*f x)=∑ x : cube L, f (cubePoint L x) :=
  subset_sum (cube_bulk L) f
theorem w_mass (L : ℕ) : (∑ v, w L v)=(2*(L:ℝ)^3) := by
  simpa [cube_card] using cube_sum L (fun _ => 1)

def statistic (L : ℕ) (s : X L) := DiamondLinearMarks.stat (w L) 2 s
theorem statistic_law (L : ℕ) (s : patch L → Spin) :
    statistic L (restrict L s)=DiamondOutcome.measureSum L (patch L) (cube_in_patch L) s :=
  cube_sum L (fun v => (restrict L s v).val 2)

theorem unnormalized (L : ℕ) (F : X L → ℝ) :
    (∫ s, F s*free L s ∂areaV (bulk L)) = (2:ℝ)⁻¹ ^ (freeEdges L).card *
      ∫ s, F s * DiamondLinearMarks.weight (ends L) s ∂areaV (bulk L) := by
  rw [←integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro s
  simp only [free,ContinuousMap.coe_mk,kernel,div_eq_inv_mul,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_coe,DiamondLinearMarks.weight]
  ring

theorem reference_moment (L k : ℕ) :
    (∫ s, statistic L s^(2*k)*free L s ∂areaV (bulk L)) ≤
      ((2*(k:ℝ))*((973/3:ℝ)*(2*(L:ℝ)^3)))^k * ∫ s, free L s ∂areaV (bulk L) := by
  have H := DiamondLinearWalk.even_moment (bulk L) (freeEdges L) (inside L) (w L)
    (fun x => by simp [w]; split <;> norm_num) (fun x => by simp [w]; split <;> norm_num) 2 k
  rw [w_mass] at H
  rw [unnormalized]
  have h₀ := unnormalized L (fun _ => 1)
  simp only [one_mul] at h₀
  rw [h₀,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [DiamondLinearMarks.raw,statistic,areaV,ends,pow_zero,one_mul,mul_comm] using H

end
end AKLT.DiamondFreeCollar
