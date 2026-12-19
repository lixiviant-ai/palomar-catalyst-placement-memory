module
public import Placement.KernelTimeEnergy

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.SmoothVessel
open KernelOperator GaussianBound

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℝ → Kernel Ω}
  {n : ℕ} {A b σ r₀ t : ℝ} {U : Set Ω}

private lemma differentiable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (f : ℝ → X) (t : ℝ) (ht : 0 < t) (B : ℝ)
    (h : ∀ {h u v : ℝ}, 0 < h → h < t/2 → |u-t| ≤ h → u ≠ t → |v-t| ≤ h → v ≠ t →
      ‖slope f t u - slope f t v‖ ≤ 12*h*B/(t-h-t/2)^2) :
    DifferentiableAt ℝ f t := by
  suffices Cauchy (Filter.map (slope f t) (𝓝[≠] t)) by
    obtain ⟨d,hd⟩ := cauchy_map_iff_exists_tendsto.mp this
    exact (hasDerivAt_iff_tendsto_slope.mpr hd).differentiableAt
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε hε
  have hl : Tendsto (fun h : ℝ => 12*h*B/(t-h-t/2)^2) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun h : ℝ => 12*h*B/(t-h-t/2)^2) 0 := by
      have hd : t-0-t/2 ≠ 0 := by linarith
      fun_prop (disch := positivity)
    simpa using hc.continuousWithinAt (s := Ioi 0) |>.tendsto
  have he₁ : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have he₂ : ∀ᶠ r : ℝ in 𝓝[>] 0, r < t/2 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos ht))
  obtain ⟨h₀,hh,hh',he⟩ := (he₁.and (he₂.and (hl.eventually (gt_mem_nhds hε)))).exists
  have hp : 0 < h₀ := hh
  let D := {u : ℝ | |u-t| ≤ h₀ ∧ u ≠ t}
  have hd : D ∈ 𝓝[≠] t := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hp),
      self_mem_nhdsWithin] with u hu hx
    exact ⟨by simpa only [Real.dist_eq] using (Metric.mem_ball.mp hu).le,hx⟩
  refine ⟨slope f t '' D, image_mem_map hd,?_⟩
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  rw [dist_eq_norm]
  exact (h hp hh' hu.1 hu.2 hv.1 hv.2).trans_lt he


private lemma norm_diff {X : Type*} [NormedAddCommGroup X] (x : X) {y : X} {f : ℝ → X}
    {l : Filter ℝ} (hf : Tendsto f l (𝓝 y)) :
    Tendsto (fun u => ‖x - f u‖) l (𝓝 ‖x-y‖) :=
  (tendsto_const_nhds.sub hf).norm

namespace Data
variable (H : Data μ K U n A b σ r₀)
include H

private theorem slopes {t h u v : ℝ} (ht : 0 < t) (hh : 0 < h) (hl : h < t/2)
    (hu : |u-t| ≤ h) (hu' : u ≠ t) (hv : |v-t| ≤ h) (hv' : v ≠ t) :
    ‖slope K t u - slope K t v‖ ≤
      12*h*(cost n A b σ r₀ * (1+(t/2)^(-(n:ℝ)/2)))/(t-h-t/2)^2 := by
  let B := cost n A b σ r₀ * (1+(t/2)^(-(n:ℝ)/2))
  have hs := half_pos ht
  have hB : 0 ≤ B := by
    have hc : 1 ≤ cost n A b σ r₀ := le_max_left _ _
    unfold B
    positivity
  have hb (x y : Ω) : K (t/2) x y ≤ B :=
    GaussianBound.smooth H.toLocalEstimate (fun r hr x y => (H.pos r hr x y).le) H.mass H.restart
      _ hs x y
  have hx (x y : Ω) : |slope (pair K x y) t u - slope (pair K x y) t v| ≤
      16*h*B/(t-h-t/2)^2 := by
    apply ((H.pair_correlation x y).slopes hs (by linarith) hh hu hu' hv hv').trans
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hr : pair K x y (t/2) ≤ 4*B := by unfold pair; linarith [hb x x,hb x y,hb y y]
    linarith [mul_le_mul_of_nonneg_left hr hh.le]
  change _ ≤ 12*h*B/(t-h-t/2)^2
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro y
  have he : (slope K t u - slope K t v) x y =
      (4*(slope (pair K x y) t u - slope (pair K x y) t v) -
        (slope (pair K x x) t u - slope (pair K x x) t v) -
        (slope (pair K y y) t u - slope (pair K y y) t v))/8 := by
    simp only [slope,smul_eq_mul,vsub_eq_sub,ContinuousMap.smul_apply,ContinuousMap.sub_apply,pair]
    ring
  rw [Real.norm_eq_abs,he]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hx x y)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hx x x)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (hx y y)
  rw [show 12*h*B/(t-h-t/2)^2 = 3/4*(16*h*B/(t-h-t/2)^2) by ring]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The difference quotients are Cauchy in the uniform norm over
both spatial arguments. No time derivatives of the kernel are assumed. -/
theorem diff_kernel (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ K t := by
  apply differentiable K t ht (cost n A b σ r₀ * (1+(t/2)^(-(n:ℝ)/2)))
  exact fun hh hl hu hu' hv hv' => H.slopes ht hh hl hu hu' hv hv'

/-- Forward approximation error at positive time. -/
theorem slope_error (t : ℝ) (ht : 0 < t) (h : ℝ) (hh : 0 < h) (hu : h < t/2) :
    ‖slope K t (t+h) - deriv K t‖ ≤
      12*h*(cost n A b σ r₀ * (1+(t/2)^(-(n:ℝ)/2)))/(t-h-t/2)^2 := by
  have hl := HasDerivAt.tendsto_slope (f := K) (DifferentiableAt.hasDerivAt (f := K) (H.diff_kernel t ht))
  have hy : Tendsto (fun u => ‖slope K t (t+h) - slope K t u‖) (𝓝[≠] t)
      (𝓝 ‖slope K t (t+h) - deriv K t‖) := by
    exact norm_diff (X := Kernel Ω) (slope K t (t+h)) hl
  apply le_of_tendsto hy
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hh),
    self_mem_nhdsWithin] with u ha hb
  apply H.slopes ht hh hu (by simp [abs_of_pos hh]) (by linarith) _ hb
  simpa only [Real.dist_eq] using (Metric.mem_ball.mp ha).le

end Data
end PlacementProofs.SmoothVessel
end
