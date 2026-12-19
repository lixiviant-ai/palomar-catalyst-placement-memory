module
public import Placement.Extrema
public import Placement.Claims

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
open CatalystPlacement

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : Vessel Ω} {H : Heat V} (b : Trials H)

/-- At equal rates the worst discrepancy at a finite distance from the
Lambert threshold is determined by the squared peak of the measured mode. -/
theorem critical_error_result {W : ℝ → ℝ} (hW : ∀ t > 0, 0 < W t ∧ W t * exp (W t) = t)
    {f : ℝ → ℝ × ℝ} (hf : Reference V.ν (V.y-V.x) f)
    {p q : ℝ → ℝ} (h : Backward V.ν (V.y-V.x) p q)
    (hΔ : V.x = V.ν) {s : ℝ}
    (hs : Tendsto (fun i => b.k i*b.T i-W (b.T i)) atTop (𝓝 s)) :
    Tendsto (CatalystPlacement.error b (f 0).1) atTop
      (𝓝 (kernel V.ν V.x 0 p q * ‖V.ψ‖ ^ 2 * exp (-s))) := by
  have hd := sub_nonneg.mpr V.order
  rw [reference_unique V.growth hd hf.2 hf.1,kernel_eq hd h]
  let : Measure.IsOpenPosMeasure (system H).μ := V.support
  have hw (i) : W (b.T i) = clockRoot (b.T i) :=
    (lambert_exists_unique (b.time i)).unique (hW _ (b.time i)) (clockRoot_spec (b.time i))
  simp only [hw] at hs
  have ht := (((protocol b).family (extensionOp H)).critical_transition hΔ hs).2
  rw [Family.modePeak_eq_norm] at ht
  exact ht

/-- For a faster substrate, the limiting worst discrepancy contains the
early deposition factor 1/(2Δ) in addition to the shift and the kernel. -/
theorem supercritical_error_result {f : ℝ → ℝ × ℝ} (hf : Reference V.ν (V.y-V.x) f)
    {p q : ℝ → ℝ} (h : Backward V.ν (V.y-V.x) p q)
    (hΔ : V.ν < V.x) {s : ℝ}
    (hs : Tendsto (fun i => b.k i*b.T i-(V.x-V.ν)*b.T i) atTop (𝓝 s)) :
    Tendsto (CatalystPlacement.error b (f 0).1) atTop
      (𝓝 (kernel V.ν V.x (V.x-V.ν) p q * ‖V.ψ‖ ^ 2 * (exp (-s)/(2*(V.x-V.ν))))) := by
  have hd := sub_nonneg.mpr V.order
  rw [reference_unique V.growth hd hf.2 hf.1,kernel_eq hd h]
  let : Measure.IsOpenPosMeasure (system H).μ := V.support
  have ht := (((protocol b).family (extensionOp H)).supercritical_transition hΔ hs).2
  rw [Family.modePeak_eq_norm] at ht
  exact ht

end PlacementProofs
end
