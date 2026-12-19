module
public import Placement.Generator

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

def SeedTrace (V : System Ω) (T : ℝ) (f : Ω → ℝ) (c : ℝ → C(Ω,ℝ)) : Prop :=
  Tendsto (fun r => ∫ x, |c r x - exp (-V.ν*T)*f x| ∂V.μ) (𝓝[>] 0) (𝓝 0)

def seedMoment (V : System Ω) (T : ℝ) (f : Ω → ℝ) (c : ℝ → C(Ω,ℝ))
    (ψ : C(Ω,ℝ)) (r : ℝ) : ℝ :=
  if r = 0 then exp (-V.ν*T)*(∫ x, f x * ψ x ∂V.μ) else moment V.μ ψ (c r)

variable {V : System Ω} {T k t : ℝ} {f : Ω → ℝ} {c : ℝ → C(Ω,ℝ)}

theorem SeedTrace.moment_limit (h : SeedTrace V T f c) (hf : Integrable f V.μ)
    (ψ : C(Ω,ℝ)) :
    Tendsto (fun r => moment V.μ ψ (c r)) (𝓝[>] 0)
      (𝓝 (exp (-V.ν*T)*(∫ x, f x * ψ x ∂V.μ))) := by
  have hi := hf.mul_bdd (field_integrable V.μ ψ).aestronglyMeasurable
    (ae_of_all _ ψ.norm_coe_le_norm)
  let a := exp (-V.ν*T)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  unfold SeedTrace at h
  have hb : Tendsto (fun r => (∫ x, |c r x-a*f x| ∂V.μ)*‖ψ‖) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using h.mul_const ‖ψ‖
  apply squeeze_zero (fun _ => norm_nonneg _) _ hb
  intro r
  change ‖(∫ x, c r x*ψ x ∂V.μ) - a*(∫ x, f x*ψ x ∂V.μ)‖ ≤ _
  rw [← integral_const_mul,← integral_sub (show Integrable (fun x => c r x * ψ x) V.μ from field_integrable V.μ (c r*ψ)) (hi.const_mul a),
    ← integral_mul_const]
  apply norm_integral_le_of_norm_le
    (((field_integrable V.μ (c r)).sub (hf.const_mul a)).abs.mul_const ‖ψ‖)
  filter_upwards with x
  rw [← mul_assoc,← sub_mul,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (ψ.norm_coe_le_norm x) (abs_nonneg _)

theorem SeedTrace.continuous (h : SeedTrace V T f c) (hf : Integrable f V.μ)
    (hc : ContinuousOn c (Ioc 0 T)) (ψ : C(Ω,ℝ)) :
    ContinuousOn (seedMoment V T f c ψ) (Icc 0 T) := by
  intro r hr
  rcases hr.1.eq_or_lt with he | hp
  · subst r
    apply ContinuousWithinAt.mono (t := insert (0:ℝ) (Ioi 0))
    · rw [continuousWithinAt_insert_self,ContinuousWithinAt]
      simp only [seedMoment,ite_true]
      apply (h.moment_limit hf ψ).congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ite_eq_right (ne_of_gt hs)).symm
    · intro s hs
      exact hs.1.eq_or_lt.imp Eq.symm id
  · have hd := (testCLM V.μ ψ).continuous.continuousAt.comp_continuousWithinAt
      (hc r ⟨hp,hr.2⟩)
    rw [ContinuousWithinAt,seedMoment,ite_eq_right hp.ne']
    have hsub : 𝓝[Icc 0 T] r ≤ 𝓝[Ioc 0 T] r := by
      apply nhdsWithin_le_of_mem
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)]
        with s hs hsp
      exact ⟨hsp,hs.2⟩
    apply (hd.tendsto.mono_left hsub).congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)] with s hs
    exact (ite_eq_right (ne_of_gt hs)).symm

theorem SeedTrace.toL1 (h : SeedTrace V T f c) (hf : Integrable f V.μ) :
    Tendsto (fun r => (field_integrable V.μ (c r)).toL1 (c r)) (𝓝[>] 0)
      (𝓝 (exp (-V.ν*T) • hf.toL1 f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  unfold SeedTrace at h
  apply h.congr
  intro r
  let g := (field_integrable V.μ (c r)).sub (hf.smul (exp (-V.ν*T)))
  rw [← Integrable.toL1_smul,← Integrable.toL1_sub,Integrable.norm_toL1]
  simpa only [Real.norm_eq_abs,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,edist_zero_right] using
    integral_norm_eq_lintegral_enorm g.aestronglyMeasurable

/-- Positive-time heat smoothing on integrable initial data. No operator
at time zero from L¹ to continuous functions is required. -/
structure HeatExtension (R : HeatFlow V) where
  op : ℝ → (Ω →₁[V.μ] ℝ) →L[ℝ] C(Ω,ℝ)
  agrees : ∀ u > 0, ∀ v : C(Ω,ℝ),
    op u ((field_integrable V.μ v).toL1 v) = R.act u v
  evolution : ∀ u > 0, ∀ s ≥ 0, ∀ v, op (s+u) v = R.act s (op u v)
  mass : ∀ u > 0, ∀ f : Ω → ℝ, ∀ hf : Integrable f V.μ,
    average V.μ (op u (hf.toL1 f)) = ∫ x, f x ∂V.μ
  smooth : ∀ u > 0, ∀ f : Ω → ℝ, ∀ hf : Integrable f V.μ, (∀ᵐ x ∂V.μ, 0 ≤ f x) →
    (∫ x, f x ∂V.μ) = 1 → ∀ x, op u (hf.toL1 f) x ≤ V.C*(1+u^(-(V.n:ℝ)/2))

namespace HeatExtension
variable {R : HeatFlow V} (E : HeatExtension R)

open scoped Classical in
def act (u : ℝ) (f : Ω → ℝ) : C(Ω,ℝ) :=
  if hf : Integrable f V.μ then E.op u (hf.toL1 f) else 0

theorem heat (hk : 0 < k) (hf : CappedSeed V.μ (exp (-(V.ν*T))) f)
    (r : ℝ) (hr : r ∈ Ioc 0 T) :
    Integrable (E.act (k*r) f) V.μ ∧ (∫ x, E.act (k*r) f x ∂V.μ) = 1 ∧
    ∀ x, E.act (k*r) f x ≤ V.C*(1+(k*r)^(-(V.n:ℝ)/2)) := by
  obtain ⟨hi,hp,hm⟩ := hf
  have hu := mul_pos hk hr.1
  rw [act,dite_eq_left hi,← average_eq,E.mass _ hu,hm]
  exact ⟨field_integrable _ _,rfl,E.smooth _ hu f hi (hp.mono fun _ h => h.1) hm⟩

/-- Split off half of the available heat time. A fixed smoothing operator
turns the trace into uniform convergence, then joint continuity suffices. -/
theorem trace (hk : 0 < k) (ht : 0 < t) (hf : Integrable f V.μ)
    (h : SeedTrace V T f c) :
    Tendsto (fun r => R.act (k*(t-r)) (c r)) (𝓝[>] 0)
      (𝓝 (exp (-V.ν*T) • E.act (k*t) f)) := by
  let u := k*t/2
  have hu : 0 < u := by unfold u; positivity
  have hx : Tendsto (fun r => k*(t-r)-u) (𝓝[>] 0) (𝓝 u) := by
    have hc : Continuous (fun r => k*(t-r)-u) := by fun_prop
    have he : k*(t-0)-u = u := by unfold u; ring
    simpa only [he] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hy := (E.op u).continuous.continuousAt.tendsto.comp (h.toL1 hf)
  have hp := hx.eventually (le_mem_nhds hu)
  have hj := tendsto_nhdsWithin_iff.mpr
    (show _ ∧ ∀ᶠ r in 𝓝[>] 0, (k*(t-r)-u,
      E.op u ((field_integrable V.μ (c r)).toL1 (c r))) ∈ Ici 0 ×ˢ univ from
        ⟨hx.prodMk_nhds hy,hp.mono fun _ hr => ⟨hr,trivial⟩⟩)
  have hl := (R.joint (u,_) ⟨hu.le,trivial⟩).tendsto.comp hj
  rw [act,dite_eq_left hf,show k*t = u+u by unfold u; ring,E.evolution _ hu _ hu.le,
    ← map_smul,← map_smul]
  apply hl.congr'
  filter_upwards [hp] with r hr
  change R.act (k*(t-r)-u) (E.op u ((field_integrable V.μ (c r)).toL1 (c r))) = _
  rw [← E.evolution _ hu _ hr,sub_add_cancel,E.agrees _ (by linarith)]

end HeatExtension
end PlacementProofs
end
