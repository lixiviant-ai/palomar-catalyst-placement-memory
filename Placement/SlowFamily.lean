module

public import Placement.ShapeBridge
public import Placement.FastFamily

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology

namespace PlacementProofs

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

/-- Restoring the continuous catalyst trace has no effect on substrate mild
equations, since their time integrals use positive times only. -/
theorem SubstrateMild.restore {m : Measure Ω} [IsProbabilityMeasure m]
    {S : ℝ → C(Ω,ℝ) → C(Ω,ℝ)} {M x y δ T : ℝ} {ψ : C(Ω,ℝ)}
    {a b c c₁ : ℝ → C(Ω,ℝ)} (h : SubstrateMild m S M x y δ T ψ a b c)
    (hc : ∀ t ∈ Ioc 0 T, c t = c₁ t) : SubstrateMild m S M x y δ T ψ a b c₁ := by
  have he {t : ℝ} (ht : t ∈ Icc 0 T) (r : ℝ) (hr : r ∈ uIoc 0 t) : c r = c₁ r := by
    rw [uIoc_of_le ht.1] at hr
    exact hc r ⟨hr.1,hr.2.trans ht.2⟩
  refine ⟨h.contraction,h.gap,h.contA,h.contB,?_,?_,?_,?_⟩
  · intro t ht
    apply (h.intA t ht).congr
    intro r hr
    simp only [he ht r hr]
  · intro t ht
    apply (h.intB t ht).congr
    intro r hr
    simp only [he ht r hr]
  · intro t ht
    rw [h.first t ht]
    apply intervalIntegral.integral_congr_ae
    exact Eventually.of_forall fun r hr => by rw [he ht r hr]
  · intro t ht
    rw [h.second t ht]
    apply intervalIntegral.integral_congr_ae
    exact Eventually.of_forall fun r hr => by rw [he ht r hr]

namespace Family

variable {V : System Ω} (b : Family V) {δ μ : ℝ} {ζ : C(Ω,ℝ)}

/-- One positive-overlap eigenmode suffices. All readings and all substrate
trajectories below are those of the family, at the prescribed contrast δ. -/
theorem slow_from_mode (hslow : V.x < V.ν) (hδ : δ ∈ Ioc 0 V.δ₀)
    (hμ : 0 < μ) (hm : moment V.μ 1 ζ = 0) (hβ : 0 < moment V.μ V.ψ (ζ*V.ψ))
    (P : ℝ → C(Ω,ℝ) →ₗ[ℝ] C(Ω,ℝ)) (hP : ∀ s v, V.S s v = P s v)
    (hfirst : ∀ s ≥ 0, V.S s V.ψ = exp (-s) • V.ψ)
    (htest : ∀ s ≥ 0, ∀ v, moment V.μ V.ψ (V.S s v) = exp (-s)*moment V.μ V.ψ v)
    (hheat : ∀ (i : ℕ) (η : ℝ), ((fun w => 1+η*ζ w),δ) ∈ b.seeds i →
      ∃ c, BiasHeat P c ζ V.ν (b.T i) (b.k i) μ η ∧
        ∀ t ∈ Ioc 0 (b.T i), (b.fields i ((fun w => 1+η*ζ w),δ)).c t = c t) :
    BoundedMixingObstruction b.T b.k (b.fixed δ) b.output (Series.baseline V) := by
  let B := max 1 ‖ζ‖
  let L := max 4 (max ‖V.ψ‖ (V.δ₀*(3*(1+‖V.ψ‖)^2)))
  have hB : 1 ≤ B := le_max_left _ _
  have hp : ‖V.ψ‖ ≤ L := le_max_of_le_right (le_max_left _ _)
  have hB' := zero_lt_one.trans_le hB
  apply slow_obstruction V.growth (sub_nonneg.mpr V.order) hμ.le hβ b.time b.grows
    (fun i => (b.rate i).le)
  apply slowControl_of_runs V.growth (sub_nonneg.mpr V.order) V.slow hslow
    b.time b.grows (fun i => (b.rate i).le) hμ.le
    (show 4 ≤ L from le_max_left _ _) hB hp V.unit (le_max_right _ _)
    (by positivity : 0 < 1/B)
  intro η hη hη'
  have hbound : η * ‖ζ‖ ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hη.le).trans ((le_div_iff₀ hB').mp hη')
  filter_upwards [b.bias_admissible hm hδ hη hbound] with i hi
  let w : Initial Ω := ((fun x => 1+η*ζ x),δ)
  obtain ⟨c,hc,hc'⟩ := hheat i η hi.1
  have hsub := (b.mild i w hi.1).restore hc'
  have heq : V.S = fun s v => P s v := funext fun s => funext (hP s)
  rw [heq] at hsub
  refine ⟨w,hi,?_⟩
  exact shapeRun_of_heat V.growth (b.time i) V.slow.le V.order hc hsub
    (fun s hs => (hP s V.ψ).symm.trans (hfirst s hs))
    (fun s hs v => by rw [← hP]; exact htest s hs v)
    (le_trans (mul_le_mul_of_nonneg_right
      (show |w.2| ≤ V.δ₀ by change |δ| ≤ _; rw [abs_of_pos hδ.1]; exact hδ.2)
      (by positivity)) (le_max_of_le_right (le_max_right _ _)))

/-- The slow branch for the actual fixed-contrast family. Completeness
supplies the mode with positive triple overlap, while the heat input only
needs to admit the corresponding smooth seeds. -/
theorem slow_fixed [PreconnectedSpace Ω] {ι : Type*}
    (hslow : V.x < V.ν) (hδ : δ ∈ Ioc 0 V.δ₀)
    (heat : b.BiasData V.ψ 1 δ)
    (htest : ∀ s ≥ 0, ∀ v, moment V.μ V.ψ (V.S s v) = exp (-s)*moment V.μ V.ψ v)
    (basis : ι → C(Ω,ℝ)) (ev : ι → ℝ)
    (hmean : ∀ i, moment V.μ 1 (basis i) = 0) (hev : ∀ i, 0 < ev i)
    (heig : ∀ i, ∀ s ≥ 0, V.S s (basis i) = exp (-(ev i)*s) • basis i)
    (hcomplete : ∀ f, moment V.μ 1 f = 0 → (∀ i, moment V.μ (basis i) f = 0) → f = 0)
    (hregular : ∀ (ζ : C(Ω,ℝ)) (r : ℝ), 0 < r → moment V.μ 1 ζ = 0 →
      (∀ s ≥ 0, V.S s ζ = exp (-r*s) • ζ) → b.BiasData ζ r δ) :
    BoundedMixingObstruction b.T b.k (b.fixed δ) b.output (Series.baseline V) := by
  have hP := heat.choose_spec.1
  have hfirst (s : ℝ) (hs : 0 ≤ s) : V.S s V.ψ = exp (-s) • V.ψ := by
    rw [hP,heat.choose_spec.2.2.2.1 s hs]
    simp
  have hψ : moment V.μ 1 V.ψ = 0 := by
    simpa [moment] using V.centered
  obtain ⟨ζ,r,hr,hm,hmode,hβ⟩ := slow_witness (P := heat.choose) basis ev hψ V.unit
    hmean hev (fun i s hs => (hP s _).symm.trans (heig i s hs)) hcomplete
  have hz := hregular ζ r hr hm (fun s hs => (hP s ζ).trans (hmode s hs))
  apply b.slow_from_mode hslow hδ hr hm hβ hz.choose hz.choose_spec.1 hfirst htest
  intro i η hw
  obtain ⟨c,hc,he,_⟩ := hz.heat (i := i) (η := η) hw
  exact ⟨c,hc,he⟩

end Family
end PlacementProofs
end
