module
public import Placement.Dissipation
public import Placement.SlowFamily

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

namespace Family
variable {V : System Ω} (b : Family V)

/-- Heat action and regularity on the tested family. No long-time
asymptotic estimate appears in these conditions. -/
structure Reflecting (ι : Type*) : Prop where
  test : ∀ t ≥ 0, ∀ u, moment V.μ V.ψ (V.S t u) = exp (-t)*moment V.μ V.ψ u
  first : ∀ δ ∈ Ioc 0 V.δ₀, b.BiasData V.ψ 1 δ
  spectral : ∃ (basis : ι → C(Ω,ℝ)) (ev : ι → ℝ),
    (∀ i, moment V.μ 1 (basis i) = 0) ∧ (∀ i, 0 < ev i) ∧
    (∀ i, ∀ t ≥ 0, V.S t (basis i) = exp (-(ev i)*t) • basis i) ∧
    (∀ u, moment V.μ 1 u = 0 → (∀ i, moment V.μ (basis i) u = 0) → u = 0)
  smooth : ∀ δ ∈ Ioc 0 V.δ₀, ∀ ζ : C(Ω,ℝ), ∀ r > 0, moment V.μ 1 ζ = 0 →
    (∀ t ≥ 0, V.S t ζ = exp (-r*t) • ζ) → b.BiasData ζ r δ
  positiveB : ∀ i w, w ∈ b.seeds i → ∀ t ∈ Ioo 0 (b.T i), ∀ z,
    0 ≤ 1 + w.2 * (b.fields i w).b t z
  tangentA : ∀ i w, w ∈ b.seeds i → TangentHeat V.μ V.L V.x (b.T i) (b.fields i w).a
  tangentB : ∀ i w, w ∈ b.seeds i → TangentHeat V.μ V.L V.y (b.T i) (b.fields i w).b

variable {ι : Type*}

theorem output_bound (h : b.Reflecting ι) (i : ℕ) {w : Initial Ω} (hw : w ∈ b.seeds i) :
    |b.output i w| ≤ exp (V.x*b.T i) * (‖V.ψ‖ * ‖V.ψ‖) := by
  have he := b.experiment i w hw
  have hs := b.mild i w hw
  let a := (b.fields i w).a (b.T i)
  have hm := total_mass_bound (b.time i) hs.contA hs.contB (h.tangentA i w hw)
    (h.tangentB i w hw) (fun t ht z => ⟨he.heat.positive t (Ioo_subset_Icc_self ht) z,
      (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact
        (((b.fields i w).c t).norm_coe_le_norm z).trans (he.heat.cap t (Ioo_subset_Icc_self ht)))⟩)
    (h.positiveB i w hw) he.eqn
  rw [he.traceA,he.traceB,show massNorm V.μ 0 = 0 by simp [massNorm],add_zero] at hm
  have ha : massNorm V.μ a ≤ ‖V.ψ‖ :=
    (le_add_of_nonneg_right (show 0 ≤ massNorm V.μ ((b.fields i w).b (b.T i)) from
      integral_nonneg (fun _ => abs_nonneg _))).trans (hm.trans (massNorm_bound V.μ _))
  unfold output reading
  rw [abs_mul,abs_of_pos (exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  change |∫ z, a z * V.ψ z ∂V.μ| ≤ _
  rw [← Real.norm_eq_abs]
  have hI := norm_integral_le_of_norm_le ((field_integrable V.μ a).abs.mul_const ‖V.ψ‖)
    (f := fun z => a z * V.ψ z) (Eventually.of_forall fun z => by
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (V.ψ.norm_coe_le_norm z) (abs_nonneg _))
  rw [integral_mul_const] at hI
  exact hI.trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))

variable [PreconnectedSpace Ω]

theorem obstruction (h : b.Reflecting ι) {δ : ℝ} (hδ : δ ∈ Ioc 0 V.δ₀) :
    BoundedMixingObstruction b.T b.k (b.fixed δ) b.output (Series.baseline V) := by
  rcases lt_or_ge V.x V.ν with hl|hg
  · obtain ⟨basis,ev,hmean,hev,heig,hcomplete⟩ := h.spectral
    exact b.slow_fixed hl hδ (h.first δ hδ) h.test basis ev hmean hev heig hcomplete
      (h.smooth δ hδ)
  · exact b.fast_obstruction hg hδ (h.first δ hδ)

theorem fixed_necessity (h : b.Reflecting ι) {δ : ℝ} (hδ : δ ∈ Ioc 0 V.δ₀)
    (hf : Forgets (b.fixed δ) b.output (Series.baseline V)) :
    SharpCondition (V.x-V.ν) b.T b.k := by
  apply sharp_of_forgets V.growth b.grows b.time b.rate b.uniform_expansion
    (b.obstruction h hδ) _ hf
  intro _
  obtain ⟨a,ha,hx⟩ := b.fixed_witness hδ
  refine ⟨a,ha,?_⟩
  filter_upwards [hx] with i hi
  obtain ⟨w,hw,hu⟩ := hi
  exact ⟨w,⟨hw,hw.1⟩,hu⟩

/-- The sharp boundary for the normalized spatial observation, uniform
in the capped seed and in arbitrarily small positive contrasts. -/
theorem sharp (h : b.Reflecting ι) :
    Tendsto (discrepancy b.seeds b.output (Series.baseline V)) atTop (𝓝 0) ↔
      SharpCondition (V.x-V.ν) b.T b.k := by
  have hd : V.δ₀ ∈ Ioc 0 V.δ₀ := ⟨V.contrast,le_rfl⟩
  have hw := b.fixed_witness hd
  apply sharp_boundary_sup V.growth b.grows b.time b.rate b.uniform_expansion
    b.uniform_overlap (b.obstruction h hd) (Eventually.of_forall fun _ _ hh => hh.1)
    (fun _ => hw)
  · obtain ⟨_,_,hh⟩ := hw
    filter_upwards [hh] with i hi
    obtain ⟨w,hw,_⟩ := hi
    exact ⟨w,hw.1⟩
  · refine Eventually.of_forall fun i => ⟨exp (V.x*b.T i) * (‖V.ψ‖ * ‖V.ψ‖) +
      |Series.baseline V|,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact (abs_sub _ _).trans (add_le_add (b.output_bound h i hw) le_rfl)

end Family
end PlacementProofs
