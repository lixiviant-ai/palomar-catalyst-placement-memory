module
public import Placement.Link
public import Placement.Values
public import Placement.HeatSpectrum
public import Placement.Scaling

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
open CatalystPlacement

theorem reference_exists {ν d : ℝ} (hν : 0 < ν) (hd : 0 ≤ d) :
    ∃! f, Reference ν d f :=
  ⟨reference hν hd,⟨reference_atBot hν hd,reference_solves hν hd⟩,
    fun _ h => reference_unique hν hd h.2 h.1⟩

theorem kernel_eq {ν d : ℝ} {p q : ℝ → ℝ} (hd : 0 ≤ d) (h : Backward ν d p q) (x k : ℝ) :
    kernel ν x k p q = forwardKernel ν 0 x k hd := by
  rw [forwardKernel_eq hd (show Adjoint (fun t => gate ν (0-t)) p q d from h)]
  simp only [kernel,returnKernel,kernelDensity,coupling_eq,exposure,gate,logistic]

theorem kernel_positive {ν d x k : ℝ} {p q : ℝ → ℝ}
    (hν : 0 < ν) (hd : 0 ≤ d) (h : Backward ν d p q) (hk : k < x) :
    0 < kernel ν x k p q ∧ ContinuousAt (fun u => kernel ν x u p q) k := by
  simp only [kernel_eq hd h]
  exact ⟨forwardKernel_pos 0 hν hd hk,forwardKernel_continuousAt 0 hν hd hk⟩

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : Vessel Ω} {H : Heat V} (b : Trials H)

theorem expansion_result {f : ℝ → ℝ × ℝ} (hf : Reference V.ν (V.y-V.x) f)
    {p q : ℝ → ℝ} (h : Backward V.ν (V.y-V.x) p q) :
    Expansion b (f 0).1 p q := by
  have hd := sub_nonneg.mpr V.order
  rw [reference_unique V.growth hd hf.2 hf.1]
  have hx := (protocol b).expansion (extensionOp H)
  unfold Expansion
  dsimp only
  let Δ := V.x-V.ν
  intro hm ε he
  filter_upwards [hx hm ε he] with i hi
  intro w hw
  refine ⟨(hi w hw).1,?_⟩
  intro hΔ hk
  rw [kernel_eq hd h]
  have hh := (hi w hw).2 hΔ hk
  change |output b i w - _ - forwardKernel V.ν 0 (V.x-V.ν+V.ν) (b.k i) hd *
    (∫ z, w.1 z * V.ψ z ∂V.μ)^2 * scale Δ (b.T i) (b.k i)| ≤ _ at hh
  rw [sub_add_cancel] at hh
  exact hh

theorem boundary_result [PreconnectedSpace Ω]
    {W : ℝ → ℝ} (hW : ∀ t > 0, 0 < W t ∧ W t * exp (W t) = t)
    {f : ℝ → ℝ × ℝ} (hf : Reference V.ν (V.y-V.x) f) :
    Tendsto (CatalystPlacement.error b (f 0).1) atTop (𝓝 0) ↔
    threshold (V.x-V.ν) b.T b.k W := by
  rw [reference_unique V.growth (sub_nonneg.mpr V.order) hf.2 hf.1]
  let : Measure.IsOpenPosMeasure (system H).μ := V.support
  have h := (protocol b).sharp (extensionOp H) (extensionOp H).spectrum
  apply h.trans
  change SharpCondition (V.x-V.ν) b.T b.k ↔ _
  have hw : (fun i => W (b.T i)) = fun i => clockRoot (b.T i) := by
    funext i
    exact (lambert_exists_unique (b.time i)).unique (hW _ (b.time i)) (clockRoot_spec (b.time i))
  unfold threshold SharpCondition Mixing
  simp only [congrFun hw]

theorem slope (i : ℕ) (w : (Ω → ℝ) × ℝ) (hw : w ∈ seeds V (b.T i)) :
    HasDerivWithinAt (fun t => 1 + w.2 * ∫ z, (b.u i w).a t z ∂V.μ)
      (-w.2 * exp (-V.ν*b.T i) * (∫ z, w.1 z * V.ψ z ∂V.μ)) (Ici 0) 0 := by
  have h := ((protocol b).solves i w hw).initial_mean_derivative (b.time i) hw.1.1
  simp only [average_eq] at h
  exact h

theorem fixed_result [PreconnectedSpace Ω] {W : ℝ → ℝ}
    (hW : ∀ t > 0, 0 < W t ∧ W t * exp (W t) = t)
    {f : ℝ → ℝ × ℝ} (hf : Reference V.ν (V.y-V.x) f)
    {δ : ℝ} (hδ : δ ∈ Ioc 0 V.δ₀)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ w ∈ seeds V (b.T i), w.2 = δ →
      |output b i w - (f 0).1| < ε) :
    threshold (V.x-V.ν) b.T b.k W := by
  let : Measure.IsOpenPosMeasure (system H).μ := V.support
  rw [reference_unique V.growth (sub_nonneg.mpr V.order) hf.2 hf.1] at h
  have hsh := ((protocol b).family (extensionOp H)).fixed_necessity
    ((protocol b).reflecting (extensionOp H) (extensionOp H).spectrum) (δ := δ) hδ
  have hc : SharpCondition (V.x-V.ν) b.T b.k := by
    apply hsh
    intro ε he
    filter_upwards [h ε he] with i hi
    exact fun w hw => hi w hw.1 hw.2
  have hw : ∀ i, W (b.T i) = clockRoot (b.T i) :=
    fun i => (lambert_exists_unique (b.time i)).unique (hW _ (b.time i)) (clockRoot_spec (b.time i))
  unfold threshold
  simp only [hw]
  exact hc

theorem deposit_result (w : ℕ → (Ω → ℝ) × ℝ) (hw : ∀ i, w i ∈ seeds V (b.T i))
    (hm : Tendsto (fun i => b.k i * b.T i) atTop atTop)
    (hν : V.ν ≤ V.x) (hcut : ∀ i, b.k i ≤ V.x-V.ν+V.ν/2)
    {η : ℝ} (hη : 0 < η) (hr : ∀ᶠ i in atTop, η ≤ scale (V.x-V.ν) (b.T i) (b.k i)) :
    Tendsto (fun i =>
      (∫ z, (b.u i (w i)).a (b.T i) z ∂V.μ) /
      (exp (-(V.ν*b.T i)) * ∫ r in (0:ℝ)..b.T i, exp (-((V.x-V.ν+b.k i)*r))) +
      exp (-2*(log 2 / V.ν)) * (1+2*(log 2 / V.ν)) *
        (∫ z, (w i).1 z * V.ψ z ∂V.μ)) atTop (𝓝 0) := by
  let s := ((protocol b).family (extensionOp H)).trace hm (φ := id) strictMono_id (w := w) hw
  have h := s.signed_mean hν hcut hη hr
  have he : exposure (system H).ν 0 = log 2 / V.ν := by
    simp only [exposure,mul_zero,exp_zero,one_add_one_eq_two]
    rfl
  simp only [average_eq,he] at h
  exact h

end PlacementProofs
