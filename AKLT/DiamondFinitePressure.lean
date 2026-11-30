/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AKLT.DiamondDisagreementCost
import AKLT.DiamondPressureMaximum

/-! Uniform asymptotic Gaussian domination on the ordinary diamond tori.
All real bond rapidities in the unit interval share the same surface
error. The proof uses the finite folded partition and the cost of
inconsistent stars; the rapidity array need not be periodic. -/
namespace AKLT.DiamondFinitePressure
open DiamondTorusPermutations DiamondPermutationAverage DiamondDisagreementCost
open DiamondFoldAverages DiamondFoldCover DiamondStars DiamondConstantSource
open DiamondAdaptedCover DiamondPartitionCoordinates DiamondFoldIncidence
open Filter
open scoped Topology
noncomputable section

abbrev Label := Set.Icc (-1:ℝ) 1
abbrev LabelsAt (n : ℕ) := G n → Labels → Label
def weights (M : ℕ) (δ : ℝ) (i : Fin 3) (j : Label) := multiplier M δ i j.val
def realArray {n : ℕ} (c : LabelsAt n) (x : G n) (j : Labels) := (c x j).val
def size (n : ℕ) : ℝ := Fintype.card (G n)
theorem size_eq (n : ℕ) : size n=(n+1:ℝ)^3 := by
  simp [size,G,DiamondTorusLaw.Cell,Fintype.card_prod,ZMod.card]; ring
def pressure (M : ℕ) (δ : ℝ) (i : Fin 3) {n : ℕ} (c : LabelsAt n) :=
  Real.log (sourceIntegral n M δ i (realArray c))/size n
def reference (M : ℕ) (δ : ℝ) (n : ℕ) := Real.log (DiamondTorusLaw.Z n M δ)/size n

private theorem raw (M : ℕ) (δ : ℝ) (i : Fin 3) {n : ℕ} (c : LabelsAt n) :
    sourceIntegral n M δ i (realArray c)=
      DiamondSeamComparison.Z M (weights M δ i) (DiamondBoostDefects.dest n) c := by
  exact full M (weights M δ i) (DiamondBoostDefects.dest n) c

private theorem ordinary_raw (M : ℕ) (δ : ℝ) (i : Fin 3) {n : ℕ} (c : LabelsAt n) :
    sourceIntegral n M δ i (realArray c)=
      DiamondSeamComparison.Z M (weights M δ i) ordinaryDest (fun x => c (ordinaryCell n x)) :=
  ordinary M (weights M δ i) c

private theorem compact_bounds {T : Type} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    (f : T → ℝ) (hc : Continuous f) (hp : ∀ q, 0<f q) :
    ∃ a b : ℝ, 0<a ∧ a≤b ∧ ∀ q, a≤f q ∧ f q≤b := by
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  exact ⟨f u,f v,hp u,hu (Set.mem_univ v),fun q => ⟨hu (Set.mem_univ q),hv (Set.mem_univ q)⟩⟩

private def weightFn (M : ℕ) (δ : ℝ) (i : Fin 3) (q : Label × Spin × Spin) :=
  endpoint M δ i q.1.val q.2.1 * endpoint M δ i (-q.1.val) q.2.2

private theorem weight_cont (M : ℕ) (δ : ℝ) (i : Fin 3) : Continuous (weightFn M δ i) := by
  have v : Continuous (fun q : Label × Spin × Spin => q.1.val) := continuous_subtype_val.comp continuous_fst
  have left : Continuous (fun q : Label × Spin × Spin => (q.1.val,q.2.1)) := v.prodMk (continuous_fst.comp continuous_snd)
  have right : Continuous (fun q : Label × Spin × Spin => (-q.1.val,q.2.2)) := v.neg.prodMk (continuous_snd.comp continuous_snd)
  exact ((endpoint_joint M δ i).comp left).mul ((endpoint_joint M δ i).comp right)

private theorem multipliers (M : ℕ) (δ : ℝ) (i : Fin 3) : ∃ a b : ℝ, 0<a ∧ a≤b ∧
    ∀ (j : Label) (p : Spin × Spin), a≤weights M δ i j p ∧ weights M δ i j p≤b := by
  letI : Nonempty Spin := NormedSpace.sphere_nonempty_rclike (𝕜 := ℝ) (E := Space) (by norm_num : (0:ℝ)≤1)
  letI : Nonempty Label := ⟨⟨0,by constructor <;> norm_num⟩⟩
  have hp (q : Label × Spin × Spin) : 0<weightFn M δ i q :=
    mul_pos (endpoint_pos M δ i q.1.val q.2.1) (endpoint_pos M δ i (-q.1.val) q.2.2)
  obtain ⟨a,b,ha,hb,h⟩ := compact_bounds (weightFn M δ i) (weight_cont M δ i) hp
  exact ⟨a,b,ha,hb,fun j p => h (j,p)⟩

theorem pressure_step (M : ℕ) (δ : ℝ) (i : Fin 3) :
    ∃ A : ℝ, 0≤A ∧ ∀ n (c : LabelsAt n),
      pressure M δ i c≤avg (pressure M δ i ∘ DiamondDisagreementCost.step c)+A/(n+1:ℝ) := by
  obtain ⟨a,b,ha,hb,w⟩ := multipliers M δ i
  obtain ⟨K,hK,cut⟩ := DiamondFiniteFolding.cut_bound (J := Label) M a b ha hb
  refine ⟨4*K,by positivity,?_⟩
  intro n c
  let P := @pressure M δ i n
  have fixed (σ : Equiv.Perm Labels) (t : G n) :
      P c≤avg (fun k : DiamondCycleCut.Vertex n => avg (fun v : Fin 2 => P (output c σ t k v)))+
        4*K/(n+1:ℝ) := by
    let d := transformed σ t c
    have inv : sourceIntegral n M δ i (realArray d)=sourceIntegral n M δ i (realArray c) := by
      rw [raw,raw]
      exact DiamondTorusPermutations.partition ..
    have he (k : DiamondCycleCut.Vertex n) (v : Fin 2) :
        DiamondSeamComparison.Z M (weights M δ i) ordinaryDest
          (DiamondFiniteFolding.sheet (DiamondRepeatedSlab.folded
            (DiamondFiniteFolding.lift (fun x => d (ordinaryCell n x))) k) v)=
        sourceIntegral n M δ i (realArray (output c σ t k v)) := by
      rw [ordinary_raw,←lift_label]
      congr 1
      funext x j
      simp [output,DiamondFoldCover.sheet,d]
    have bound := cut _ w n (fun x => d (ordinaryCell n x))
    rw [←ordinary_raw,inv] at bound
    simp_rw [he] at bound
    dsimp only [P,pressure,avg]
    simp only [size_eq,Fintype.card_fin,←Finset.sum_div]
    push_cast at *
    field_simp
    nlinarith only [bound]
  have av := avg_mono (fun σ : Equiv.Perm Labels => avg_mono (fun t : G n => fixed σ t))
  simp_rw [avg_const,avg_add,avg_const] at av
  have reorder :
      avg (fun σ : Equiv.Perm Labels => avg (fun t : G n => avg (fun k : DiamondCycleCut.Vertex n =>
        avg (fun v : Fin 2 => P (output c σ t k v))))) =
      avg (P ∘ DiamondDisagreementCost.step c) := by
    let F (s : Equiv.Perm Labels × G n) (q : DiamondCycleCut.Vertex n × Fin 2) :=
      P (output c s.1 s.2 q.1 q.2)
    have split {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
        avg f=avg (fun a => avg (fun b => f (a,b))) := avg_prod (fun a b => f (a,b))
    have exchange := avg_comm F
    simp only [split (A := Equiv.Perm Labels) (B := G n),
      split (A := DiamondCycleCut.Vertex n) (B := Fin 2),F] at exchange
    change _=avg (fun q : Draw n => P (output c q.2.2.1 q.2.2.2 q.1 q.2.1))
    simpa only [split (A := DiamondCycleCut.Vertex n) (B := Fin 2 × Equiv.Perm Labels × G n),
      split (A := Fin 2) (B := Equiv.Perm Labels × G n),split (A := Equiv.Perm Labels) (B := G n)] using exchange
  rw [reorder] at av
  exact av

private theorem defects (M : ℕ) (δ : ℝ) (i : Fin 3) :
    ∃ B : ℝ, 0≤B ∧ ∀ n (c : LabelsAt n),
      pressure M δ i c≤reference M δ n+B*count c := by
  obtain ⟨K,hK,h⟩ := DiamondBoostDefects.compare M δ i 1 zero_le_one
  refine ⟨12*K,by positivity,?_⟩
  intro n c
  have count_eq : count (realArray c)=count c := by
    simp only [count,disagreement,mismatch,DiamondPermutationAverage.incident,realArray,Subtype.val_inj] <;> rfl
  have card := cost_card (realArray c)
  rw [count_eq] at card
  have le := h n (realArray c) (fun x j => abs_le.mpr (c x j).property)
  have sz : 0<size n := Nat.cast_pos.mpr Fintype.card_pos
  unfold pressure reference
  apply (div_le_iff₀ sz).mpr
  rw [add_mul,div_mul_cancel₀ _ sz.ne']
  change ((DiamondBoostDefects.bad _).card:ℝ)≤12*size n*count c at card
  linarith only [le,mul_le_mul_of_nonneg_right card hK]

/-- One error sequence works for every real source profile on every torus. -/
theorem domination (M : ℕ) (δ : ℝ) (i : Fin 3) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n (c : LabelsAt n),
      pressure M δ i c≤reference M δ n+e n := by
  letI : Nonempty Label := ⟨⟨0,by norm_num⟩⟩
  obtain ⟨A,hA,fold⟩ := pressure_step M δ i
  obtain ⟨B,hB,cost⟩ := defects M δ i
  let r (n : ℕ) := (n+1:ℝ)⁻¹
  let penalty (n : ℕ) := Real.sqrt (r n)
  let e (n : ℕ) := B*(6*((A+1)*penalty n+12*r n))+2*penalty n+r n
  have hr (n) : 0<r n := by dsimp [r]; positivity
  have hl (n) : 0<penalty n := Real.sqrt_pos.mpr (hr n)
  have lim : Tendsto r atTop (𝓝 0) := by
    simpa only [r,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have lim' : Tendsto penalty atTop (𝓝 0) := by simpa only [Real.sqrt_zero] using lim.sqrt
  refine ⟨e,?_,?_⟩
  · simpa [e] using (((((lim'.const_mul (A+1)).add (lim.const_mul 12)).const_mul 6).const_mul B).add
      (lim'.const_mul 2) |>.add lim)
  intro n c
  have b := DiamondPressureMaximum.bound DiamondDisagreementCost.step (@pressure M δ i n) count 2
    (A/(n+1:ℝ)) (12/(n+1:ℝ)) (penalty n) (reference M δ n) 0 B (r n) (hl n) hB (hr n) range
    (fold n) collapse (fun x => by simpa only [add_zero] using cost n x) c
  have sq : (penalty n)^2=r n := Real.sq_sqrt (hr n).le
  have eq : (A/(n+1:ℝ)+r n)/penalty n=(A+1)*penalty n := by
    rw [div_eq_mul_inv A]; change (A*r n+r n)/penalty n=_
    apply (div_eq_iff (hl n).ne').mpr
    linear_combination -(A+1)*sq
  rw [eq] at b
  simpa only [e,r,div_eq_mul_inv,add_zero,mul_comm (penalty n) 2,add_assoc] using b

end
end AKLT.DiamondFinitePressure
