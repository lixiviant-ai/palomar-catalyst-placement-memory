module
public import Placement.SeedTrace
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

namespace HeatExtension
variable {V : System Ω} {R : HeatFlow V} (E : HeatExtension R)
variable [NormalSpace Ω] [V.μ.WeaklyRegular]

def embed (V : System Ω) : C(Ω,ℝ) →L[ℝ] (Ω →₁[V.μ] ℝ) := ContinuousMap.toLp 1 V.μ ℝ

omit [NormalSpace Ω] [V.μ.WeaklyRegular] in
theorem embed_eq (v : C(Ω,ℝ)) : embed V v = (field_integrable V.μ v).toL1 v := by
  rfl

theorem dense (V : System Ω) [V.μ.WeaklyRegular] : DenseRange (embed V) :=
  ContinuousMap.toLp_denseRange ℝ V.μ ℝ (by simp : (1:ENNReal) ≠ ⊤)

omit [NormalSpace Ω] [V.μ.WeaklyRegular] in
theorem norm_embed (u : C(Ω,ℝ)) : ‖embed V u‖ = massNorm V.μ u := by
  rw [embed_eq,Integrable.norm_toL1]
  simpa only [Real.norm_eq_abs,massNorm,edist_zero_right] using
    (integral_norm_eq_lintegral_enorm (field_integrable V.μ u).aestronglyMeasurable).symm

theorem contract {t : ℝ} (ht : 0 < t) (v : Ω →₁[V.μ] ℝ) :
    ‖embed V (E.op t v)‖ ≤ ‖v‖ := by
  refine (dense V).induction_on v (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro u
  rw [norm_embed, norm_embed,embed_eq,E.agrees t ht]
  exact R.l1 ht.le u


theorem initial (v : Ω →₁[V.μ] ℝ) :
    Tendsto (fun t => embed V (E.op t v)) (𝓝[>] 0) (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨w,hw⟩ := Metric.denseRange_iff.mp (dense V) v (ε/3) (by positivity)
  have hl : Tendsto (fun t => R.act t w) (𝓝[>] 0) (𝓝 w) := by
    have hh := R.joint.comp (f := fun t => (t,w))
      (continuousOn_id.prodMk continuousOn_const)
      (show MapsTo (fun t => (t,w)) (Ici 0) (Ici 0 ×ˢ univ) from fun _ h => ⟨h,trivial⟩)
    have hx := (hh 0 le_rfl).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    simpa only [Function.comp_def,R.zero] using hx
  have hy := (embed V).continuous.continuousAt.tendsto.comp hl
  filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp hy (ε/3) (by positivity)] with t ht hh
  have hb : dist (embed V (E.op t v)) (embed V (R.act t w)) ≤ dist v (embed V w) := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub,← E.agrees _ ht w,← embed_eq,← map_sub]
    exact E.contract ht _
  change dist (embed V (R.act t w)) (embed V w) < ε/3 at hh
  apply (dist_triangle _ (embed V (R.act t w)) _).trans_lt
  linarith [dist_triangle (embed V (R.act t w)) (embed V w) v,dist_comm v (embed V w)]

theorem nonneg [Measure.IsOpenPosMeasure V.μ] {t : ℝ} (ht : 0 < t) {f : Ω → ℝ}
    (hf : Integrable f V.μ) (h : ∀ᵐ z ∂V.μ, 0 ≤ f z) (z : Ω) :
    0 ≤ E.op t (hf.toL1 f) z := by
  let u := E.op t (hf.toL1 f)
  have hle := E.contract ht (hf.toL1 f)
  rw [norm_embed,Integrable.norm_toL1] at hle
  have hu : (∫ z, |u z| ∂V.μ) ≤ ∫ z, u z ∂V.μ := by
    rw [← average_eq,E.mass t ht]
    apply hle.trans_eq
    simp only [edist_zero_right,← integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable]
    exact integral_congr_ae (h.mono fun _ hx => Real.norm_of_nonneg hx)
  have hi := field_integrable V.μ u
  have hz : (∫ z, |u z| - u z ∂V.μ) = 0 := by
    rw [integral_sub hi.abs hi]
    exact sub_eq_zero.mpr (le_antisymm hu (integral_mono hi hi.abs (fun _ => le_abs_self _)))
  have he := (integral_eq_zero_iff_of_nonneg (fun _ => sub_nonneg.mpr (le_abs_self _))
    (hi.abs.sub hi)).mp hz
  have hx : (fun z => |u z| - u z) = fun _ => 0 :=
    Measure.eq_of_ae_eq he (u.continuous.abs.sub u.continuous) continuous_const
  exact abs_eq_self.mp (sub_eq_zero.mp (congrFun hx z))

theorem range [Measure.IsOpenPosMeasure V.μ] {t : ℝ} (ht : 0 < t) {f : Ω → ℝ}
    (hf : Integrable f V.μ) (h : ∀ᵐ z ∂V.μ, f z ∈ Icc 0 1) (z : Ω) :
    E.op t (hf.toL1 f) z ∈ Icc 0 1 := by
  refine ⟨E.nonneg ht hf (h.mono fun _ hx => hx.1) z,?_⟩
  have he := E.nonneg ht ((field_integrable V.μ 1).sub hf)
    (h.mono fun _ hx => sub_nonneg.mpr hx.2) z
  rw [Integrable.toL1_sub _ _ (field_integrable V.μ 1) hf,map_sub,E.agrees t ht,R.constants t ht.le,
    ContinuousMap.sub_apply,ContinuousMap.one_apply] at he
  exact sub_nonneg.mp he

omit [NormalSpace Ω] [V.μ.WeaklyRegular] in
theorem op_cont (v : Ω →₁[V.μ] ℝ) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s => E.op s v) t := by
  let a := t/2
  have ha : 0 < a := by unfold a; positivity
  have hta : a < t := by unfold a; linarith
  have hl : Continuous (fun s => (s-a,E.op a v)) := by fun_prop
  have hx := R.joint.continuousAt (x := (t-a,E.op a v))
    (prod_mem_nhds (Ici_mem_nhds (sub_pos.mpr hta)) univ_mem)
  have hcomp := hx.comp (f := fun s => (s-a,E.op a v)) (hl.continuousAt (x := t))
  apply hcomp.congr
  filter_upwards [le_mem_nhds hta] with s hs
  exact (E.evolution a ha (s-a) (sub_nonneg.mpr hs) v).symm.trans
    (by rw [sub_add_cancel])

theorem rough_data [Measure.IsOpenPosMeasure V.μ] {f : Ω → ℝ} (hf : Integrable f V.μ)
    (h : ∀ᵐ z ∂V.μ, f z ∈ Icc 0 1) {k : ℝ} (hk : 0 < k) :
    let c := fun t => E.op (k*t) (hf.toL1 f)
    ContinuousOn c (Ioi 0) ∧ (∀ t > 0, ∀ z, c t z ∈ Icc 0 1) ∧
    Tendsto (fun t => embed V (c t)) (𝓝[>] 0) (𝓝 (hf.toL1 f)) := by
  intro c
  refine ⟨fun t ht => ((E.op_cont _ (mul_pos hk ht)).comp
    (continuousAt_const.mul continuousAt_id)).continuousWithinAt,
    fun t ht => E.range (mul_pos hk ht) hf h,?_⟩
  have hl : Tendsto (fun t => k*t) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using! (continuous_const.mul continuous_id : Continuous (fun t => k*t)).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos hk ht
  exact (E.initial _).comp hl

end HeatExtension
end PlacementProofs
