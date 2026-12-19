module
public import Placement.Link
public import Placement.Existence

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

open CatalystPlacement
variable {V : Vessel Ω} {H : Heat V}

theorem has_solution [NormalSpace Ω] [V.μ.WeaklyRegular]
    (hL : ∀ v w, HasDerivWithinAt (fun r => H.S r v) w (Ici 0) 0 → H.L v = w)
    {D : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)} {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ r > 0, HasDerivAt H.S (D r) r) (hD : ∀ r > 0, ‖D r‖ ≤ K/r)
    {T k : ℝ} (hT : 0 < T) (hk : 0 < k) {w : (Ω → ℝ) × ℝ} (hw : w ∈ seeds V T) :
    ∃ u, SolutionOn H T k w u := by
  let : (system H).μ.WeaklyRegular := inferInstanceAs (V.μ.WeaklyRegular)
  let : Measure.IsOpenPosMeasure (system H).μ := V.support
  have hi (z : Ω) : 0 ≤ 1+w.2*V.ψ z := by
    rcases le_total 0 (V.ψ z) with he|he
    · exact add_nonneg zero_le_one (mul_nonneg hw.2.1.le he)
    exact (V.initial z).trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right hw.2.2 he))
  let hs : HeatSmooth (flow H) := ⟨D,K,hK,hd,hD⟩
  obtain ⟨p,h⟩ := LocalMild.exists_path hs (extensionOp H) (w := w) hL hk hT hw hi
  refine ⟨⟨p.a,p.b,p.c⟩,h.a₀,h.b₀,h.dummy,h.trace,h.smoothTrace,h.ca,h.cb,h.cc,
    h.ra,h.rb,h.rc,?_,1,?_⟩
  · intro r hr
    have he := h.eqn r hr
    exact ⟨he.first,he.second,he.third⟩
  exact h.cap

end PlacementProofs
