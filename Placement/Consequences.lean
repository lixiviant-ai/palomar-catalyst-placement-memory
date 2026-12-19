module
public import Placement.Claims
public import Placement.Continuation
public import Placement.Detection
public import Placement.EqualRates

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
open CatalystPlacement
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : Vessel Ω} {H : Heat V} (b : Trials H)

theorem field_bounds (i : ℕ) (w : (Ω → ℝ) × ℝ) (hw : w ∈ seeds V (b.T i))
    (t : ℝ) (ht : t ∈ Ioc 0 (b.T i)) (z : Ω) :
    1+w.2*(b.u i w).a t z ∈ Icc 0 (1+w.2 * ‖V.ψ‖+t) ∧
    1+w.2*(b.u i w).b t z ∈ Icc 0 (1+w.2 * ‖V.ψ‖+t) ∧
    (b.u i w).c t z ∈ Icc (0:ℝ) 1 := by
  have hp := (protocol b).solves i w hw
  have hi (x : Ω) : 0 ≤ 1+w.2*V.ψ x := by
    rcases le_total 0 (V.ψ x) with hx|hx
    · exact add_nonneg zero_le_one (mul_nonneg hw.2.1.le hx)
    exact (V.initial x).trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right hw.2.2 hx))
  obtain ⟨ha,hb⟩ := hp.concentrations hi t ⟨ht.1.le,ht.2⟩ z
  rw [abs_of_pos hw.2.1] at ha hb
  exact ⟨ha,hb,hp.rangeC t ht z⟩

theorem physical_result [PreconnectedSpace Ω] {A C γ q μ : ℝ} (hq : 0 < q)
    (hx : V.x = μ*A/q) (hν : V.ν = γ/q) (hk : ∀ i, b.k i = μ*C/q)
    {f : ℝ → ℝ × ℝ} (hf : Reference V.ν (V.y-V.x) f) :
    Tendsto (CatalystPlacement.error b (f 0).1) atTop (𝓝 0) ↔ μ*(A-C) < γ := by
  let : Measure.IsOpenPosMeasure (system H).μ := V.support
  rw [reference_unique V.growth (sub_nonneg.mpr V.order) hf.2 hf.1]
  exact ((protocol b).family (extensionOp H)).physical_boundary
    ((protocol b).reflecting (extensionOp H) (extensionOp H).spectrum) hq hx hν hk

theorem exact_kernel {p q : ℝ → ℝ} (h : Backward 1 0 p q) (x : ℝ) :
    kernel 1 x (x-1) p q = log 2*(log 2-1/2) := by
  rw [kernel_eq le_rfl h,equal_kernel_unit]

theorem absolute_limit {k l : ℝ} (hk : ∀ i, b.k i = k) (hfast : V.ν+k < V.x)
    {w : ℕ → (Ω → ℝ) × ℝ} (hw : ∀ᶠ i in atTop, w i ∈ seeds V (b.T i))
    (hf : Tendsto (fun i => ∫ z, (w i).1 z * V.ψ z ∂V.μ) atTop (𝓝 l)) :
    Tendsto (fun i => (w i).2 * ∫ z, (b.u i (w i)).a (b.T i) z * V.ψ z ∂V.μ)
      atTop (𝓝 0) :=
  ((protocol b).family (extensionOp H)).absolute_vanishes (w := w) hk hfast hw hf

end PlacementProofs
