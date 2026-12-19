module
public import Placement.KernelTrials

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter CatalystPlacement
open scoped Topology
namespace PlacementProofs
open KernelOperator

/-- Start only with spatial kernel data. Time regularity, the generator
and the family of solutions are conclusions. -/
theorem spatial_kernel {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (W : Vessel X) (G : ℝ → C(X,C(X,ℝ)))
    {U : Set X} (hu : Dense U) {n : ℕ} (hn : 0 < n)
    {A a B σ r₀ : ℝ} (hA : 0 < A) (ha : 0 < a) (hB : 0 < B) (hs : 0 < σ) (hr : 0 < r₀)
    (lo : ∀ x ∈ U, ∀ r ∈ Ioc 0 r₀, a*r^n ≤ W.μ.real (Metric.ball x r))
    (hi : ∀ x, ∀ r ∈ Ioc 0 r₀, W.μ.real (Metric.ball x r) ≤ B*r^n)
    (hg : ∀ t > 0, σ*t ≤ r₀^2 → ∀ x ∈ U, ∀ y ∈ U,
      G t x y ≤ A / √(W.μ.real (Metric.ball x (√(σ*t))) * W.μ.real (Metric.ball y (√(σ*t)))) *
        exp (-(dist x y)^2/(8*(σ*t))))
    (hp : ∀ t > 0, ∀ x y, 0 < G t x y)
    (hm : ∀ t > 0, ∀ x, (∫ y, G t x y ∂W.μ) = 1)
    (hy : ∀ t > 0, ∀ x y, G t x y = G t y x)
    (hc : ∀ s > 0, ∀ t > 0, ∀ x y,
      G (s+t) x y = ∫ z, G s x z * G t z y ∂W.μ)
    (hf : ∀ t > 0, ∀ x, (∫ y, W.ψ y * G t x y ∂W.μ) = exp (-t) * W.ψ x)
    (he : ∀ v : C(X,ℝ), v ≠ 0 → (∫ z, v z ∂W.μ) = 0 → ∀ r > 0,
      (∀ t > 0, ∀ x, (∫ y, v y * G t x y ∂W.μ) = exp (-r*t) * v x) → 1 ≤ r) :
    ∃ H : Heat W,
      (∀ t > 0, ∀ v x, H.S t v x = ∫ y, v y * G t x y ∂W.μ) ∧
      (∀ v w, HasDerivWithinAt (fun r => H.S r v) w (Ici 0) 0 → H.L v = w) ∧
      (∃ L : ℝ, 0 ≤ L ∧ ∀ t > 0, HasDerivAt H.S (deriv H.S t) t ∧ ‖deriv H.S t‖ ≤ L/t) ∧
      ∀ T k : ℕ → ℝ, (∀ i, 0 < T i) → (∀ i, 0 < k i) → Tendsto T atTop atTop →
        ∃ p : Trials H, p.T = T ∧ p.k = k := by
  have h : SmoothVessel.KernelData W G U n A a σ r₀ B := by
    refine ⟨⟨⟨hu,hA,ha,hs,hr,lo,hg⟩,hp,hm,hy,hc⟩,hn,hB,hi,?_,?_⟩
    · intro t ht
      ext x
      rw [KernelOperator.continuous_eval,ContinuousMap.smul_apply,smul_eq_mul,hf t ht]
    · intro v hv hv' r hpos hvv
      apply he v hv hv' r hpos
      intro t ht x
      rw [← KernelOperator.continuous_eval W.μ (G t) v x,hvv t ht,ContinuousMap.smul_apply,smul_eq_mul]
  refine ⟨h.heat,?_,h.inputs.core.generator,
    ⟨_,h.inputs.bound.trans (le_max_left _ ((system h.heat).M/2*h.control.choose)),?_⟩,fun _ _ ht hk ht' => h.trials ht hk ht'⟩
  · intro t ht v x
    rw [h.act t ht,KernelOperator.continuous_eval]
  · intro t ht
    exact h.inputs.derivative t ht

end PlacementProofs
