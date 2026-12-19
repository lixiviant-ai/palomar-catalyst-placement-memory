module
public import Placement.Mean
public import Placement.History

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {C M ν x y T k δ a₀ : ℝ} {L : C(Ω,ℝ) → C(Ω,ℝ)}
  {P : ℝ → C(Ω,ℝ) → C(Ω,ℝ)} {ψ : C(Ω,ℝ)} {a b c : ℝ → C(Ω,ℝ)}
  {H : ℝ → Ω → ℝ} {m z : ℝ → ℝ}

omit [MeasurableSpace Ω] [BorelSpace Ω] in
/-- No continuity of the catalyst at the initial time is needed. A bounded
multiplier preserves the zero trace of the substrate error. -/
theorem product_trace {f : ℝ → C(Ω,ℝ)} (hf : ContinuousOn f (Icc 0 T)) (h0 : f 0 = 0)
    (hc : ContinuousOn c (Ioc 0 T)) (hcap : ∀ t ∈ Icc 0 T, ‖c t‖ ≤ 1) :
    ContinuousOn (fun t => c t * f t) (Icc 0 T) := by
  intro t ht
  rcases ht.1.eq_or_lt with he | he
  · subst t
    change Tendsto _ (𝓝[Icc (0:ℝ) T] 0) (𝓝 (c 0*f 0))
    rw [h0,mul_zero]
    have h : Tendsto (fun r => ‖f r‖) (𝓝[Icc (0:ℝ) T] 0) (𝓝 ‖f 0‖) := (hf 0 ht).norm
    rw [h0,norm_zero] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hcap r hr))
  · have hs : Ioc 0 T ∈ 𝓝[Icc (0:ℝ) T] t := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds he)] with r hr hr'
      exact ⟨hr',hr.2⟩
    exact ((hc t ⟨he,ht.2⟩).mono_of_mem_nhdsWithin hs).mul (hf t ht)

theorem Experiment.error_continuity
    (h : Experiment μ n C M ν x y T k δ a₀ L P ψ a b c H m z)
    (hψ : moment μ ψ 1 = 0)
    (ha : ContinuousOn a (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hc : ContinuousOn c (Ioc 0 T)) :
    ContinuousOn (fun t => errorA μ δ (a t) (b t) (c t) (freeField x ψ t)) (Icc 0 T) ∧
    ContinuousOn (fun t => errorB μ δ (a t) (b t) (c t) (freeField x ψ t)) (Icc 0 T) := by
  have hq := ((removeMean μ).mkContinuous 2 (removeMean_bound μ)).continuous
  have hu : ContinuousOn (fun t => removeMean μ (a t)) (Icc 0 T) := hq.comp_continuousOn ha
  have hv : ContinuousOn (fun t => removeMean μ (b t)) (Icc 0 T) := hq.comp_continuousOn hb
  have hw : ContinuousOn (freeField x ψ) (Icc 0 T) := by unfold freeField; fun_prop
  have hp : removeMean μ ψ = ψ := by
    have he : moment μ 1 ψ = 0 := by simpa [moment] using hψ
    change ψ - moment μ 1 ψ • (1:C(Ω,ℝ)) = ψ
    rw [he,zero_smul,sub_zero]
  have hav : Continuous (average μ) := (testCLM μ 1).continuous
  constructor
  · unfold errorA
    apply hav.comp_continuousOn
    apply product_trace _ _ hc h.heat.cap
    · fun_prop
    · simp [h.traceA,h.traceB,hp,freeField]
  · unfold errorB
    apply hav.comp_continuousOn
    apply product_trace _ _ hc h.heat.cap
    · fun_prop
    · simp [h.traceA,h.traceB,hp,freeField]
end PlacementProofs


