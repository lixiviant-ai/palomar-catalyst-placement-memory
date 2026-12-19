module
public import Placement.TiedFields

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter CatalystPlacement
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : Vessel Ω} {H : Heat V} (b : Trials H)
  {ζ : C(Ω,ℝ)} {p q : ℝ → ℝ}

/-- Test the first substrate along any first mode ζ. In the return term the
two integrals use the same seed. The bound holds simultaneously over all
allowed placements and contrasts, including when rates cross the cutoff. -/
theorem tied_result (eig : ∀ t ≥ 0, H.S t ζ = exp (-t) • ζ) {f : ℝ → ℝ × ℝ}
    (hf : Reference V.ν (V.y-V.x) f) (h : Backward V.ν (V.y-V.x) p q)
    (hν : V.ν ≤ V.x) (hm : Tendsto (fun i => b.k i * b.T i) atTop atTop)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ w ∈ seeds V (b.T i), b.k i ≤ V.x-V.ν+V.ν/2 →
      |exp (V.x*b.T i) * (∫ z, (b.u i w).a (b.T i) z * ζ z ∂V.μ) -
        (f 0).1 * (∫ z, V.ψ z * ζ z ∂V.μ) -
        kernel V.ν V.x (b.k i) p q *
          ((∫ z, w.1 z * ζ z ∂V.μ) * (∫ z, w.1 z * V.ψ z ∂V.μ)) *
          scale (V.x-V.ν) (b.T i) (b.k i)| ≤ ε * (1+scale (V.x-V.ν) (b.T i) (b.k i)) := by
  have hd := sub_nonneg.mpr V.order
  rw [reference_unique V.growth hd hf.2 hf.1]
  filter_upwards [TiedFields.uniform b eig hm hν he] with i hi
  intro w hw hcut
  rw [kernel_eq hd h]
  exact hi w hw hcut

/-- No direct contrast survives projection onto an orthogonal first mode.
The seed sequence need only be admissible eventually. -/
theorem tied_off_diagonal (eig : ∀ t ≥ 0, H.S t ζ = exp (-t) • ζ)
    (ho : (∫ z, V.ψ z * ζ z ∂V.μ) = 0) (h : Backward V.ν (V.y-V.x) p q)
    (hν : V.ν ≤ V.x) (hm : Tendsto (fun i => b.k i * b.T i) atTop atTop)
    (w : ℕ → (Ω → ℝ) × ℝ) (hw : ∀ᶠ i in atTop, w i ∈ seeds V (b.T i))
    (hcut : ∀ᶠ i in atTop, b.k i ≤ V.x-V.ν+V.ν/2) :
    Tendsto (fun i => (exp (V.x*b.T i) * (∫ z, (b.u i (w i)).a (b.T i) z * ζ z ∂V.μ) -
        kernel V.ν V.x (b.k i) p q *
          ((∫ z, (w i).1 z * ζ z ∂V.μ) * (∫ z, (w i).1 z * V.ψ z ∂V.μ)) *
          scale (V.x-V.ν) (b.T i) (b.k i)) /
          (1+scale (V.x-V.ν) (b.T i) (b.k i))) atTop (𝓝 0) := by
  obtain ⟨f,hf,_⟩ := reference_exists V.growth (sub_nonneg.mpr V.order)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [tied_result b eig hf h hν hm (half_pos he),hw,hcut] with i hi h₁ h₂
  have hp : 0 < 1 + scale (V.x-V.ν) (b.T i) (b.k i) :=
    add_pos zero_lt_one (returnScale_pos (sub_nonneg.mpr hν) (b.time _) (b.rate _))
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  have hi' := hi (w i) h₁ h₂
  rw [ho,mul_zero,sub_zero] at hi'
  exact hi'.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) hp)

end PlacementProofs
end
