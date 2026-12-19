module
public import Placement.Attraction
public import Placement.Saturation
public import Placement.Paths
public import Placement.Consequences


@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]
 {V : CatalystPlacement.Vessel Ω} {H : CatalystPlacement.Heat V}
open CatalystPlacement

theorem Continuation.extends_path {b : Trials H} {w : ℕ → (Ω → ℝ) × ℝ}
    {u : ℕ → CatalystPlacement.Fields Ω} (h : Continuation b w u) : Extends b w u := by
  intro i
  refine ⟨h.agrees i,?_⟩
  intro t ht
  have hh := h.path i (t+1) (by linarith)
  have hi : t ∈ Ioo 0 (t+1) := ⟨ht,by linarith⟩
  have he := hh.eqn t hi
  exact ⟨hh.ra t hi,hh.rb t hi,hh.rc t hi,he.first,he.second,he.third⟩

variable (b : Trials H)

theorem equilibrium_limit [NormalSpace Ω] [V.μ.WeaklyRegular]
    (w : ℕ → (Ω → ℝ) × ℝ)
    (hL : ∀ v w, HasDerivWithinAt (fun r => H.S r v) w (Ici 0) 0 → H.L v = w)
    {D : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)} {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ r > 0, HasDerivAt H.S (D r) r) (hD : ∀ r > 0, ‖D r‖ ≤ K/r)
    (hw : ∀ i, w i ∈ seeds V (b.T i)) :
    ∃ u, Extends b w u ∧ ∀ i,
      Tendsto (fun t => 1+(w i).2 • (u i).a t) atTop (𝓝 1) ∧
      Tendsto (fun t => 1+(w i).2 • (u i).b t) atTop (𝓝 1) ∧
      Tendsto (u i).c atTop (𝓝 1) := by
  obtain ⟨u,h⟩ := continuation_exists b w hL hK hd hD hw
  refine ⟨u,h.extends_path,fun i => ?_⟩
  have hc := h.catalyst i (hw i)
  obtain ⟨ha,hb⟩ := h.attraction i (hw i) hc
  exact ⟨ha,hb,hc⟩

theorem first_crossings [NormalSpace Ω] [V.μ.WeaklyRegular]
    (w : ℕ → (Ω → ℝ) × ℝ)
    (hL : ∀ v w, HasDerivWithinAt (fun r => H.S r v) w (Ici 0) 0 → H.L v = w)
    {D : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)} {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ r > 0, HasDerivAt H.S (D r) r) (hD : ∀ r > 0, ‖D r‖ ≤ K/r)
    (hw : ∀ i, w i ∈ seeds V (b.T i))
    (hm : Tendsto (fun i => b.k i*b.T i) atTop atTop)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    ∃ u, Extends b w u ∧ ∀ d : ℕ → ℝ → ℝ,
      d = (fun i t => ⨅ z, (u i).c t z) ∨ d = (fun i t => ∫ z, (u i).c t z ∂V.μ) →
      ∃ τ : ℕ → ℝ, (∀ᶠ i in atTop, IsLeast {t ∈ Ici (0:ℝ) | θ ≤ d i t} (τ i) ∧
        d i (τ i) = θ) ∧ Tendsto (fun i => τ i - b.T i) atTop
        (𝓝 (V.ν⁻¹ * log (θ/(1-θ)))) ∧
      TendstoUniformly (fun i => ⇑((u i).c (τ i))) (fun _ => θ) atTop := by
  obtain ⟨u,h⟩ := continuation_exists b w hL hK hd hD hw
  obtain ⟨f,hf,_⟩ := reference_exists V.growth (sub_nonneg.mpr V.order)
  refine ⟨u,h.extends_path,fun d hh => ?_⟩
  have he := Observation.crossing h hw hm hf hθ (d := d) hh
  exact ⟨fun i => crossingTime θ (d i),he.1,he.2.1,he.2.2.1⟩

theorem physical_asymptotic {k l : ℝ} (hk : ∀ i, b.k i = k) (hfast : V.ν+k < V.x)
    {w : ℕ → (Ω → ℝ) × ℝ} (hw : ∀ᶠ i in atTop, w i ∈ seeds V (b.T i))
    (hf : Tendsto (fun i => ∫ z, (w i).1 z * V.ψ z ∂V.μ) atTop (𝓝 l)) (hl : l ≠ 0)
    {p q : ℝ → ℝ} (h : Backward V.ν (V.y-V.x) p q)
    {f : ℝ → ℝ × ℝ} (href : Reference V.ν (V.y-V.x) f) :
    Tendsto (fun i => ((w i).2 * ∫ z, (b.u i (w i)).a (b.T i) z * V.ψ z ∂V.μ) /
      ((w i).2 * kernel V.ν V.x k p q * (∫ z, (w i).1 z * V.ψ z ∂V.μ)^2 /
        (V.x-V.ν+k) * (exp (-(V.ν*b.T i)) ^ (1+k/V.ν)))) atTop (𝓝 1) ∧
    Tendsto (fun i => output b i (w i) - (f 0).1) atTop atTop := by
  have hd := sub_nonneg.mpr V.order
  rw [kernel_eq hd h,reference_unique V.growth hd href.2 href.1]
  let g := (protocol b).family (extensionOp H)
  exact ⟨g.absolute_equivalent (w := w) hk hfast hw hf hl,
    g.relative_diverges (w := w) hk hfast hw hf hl⟩

end PlacementProofs
