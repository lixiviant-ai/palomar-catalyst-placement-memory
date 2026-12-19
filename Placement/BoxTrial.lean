module
public import Placement.PublicUnique
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
open CatalystPlacement
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

/-- Data needed for a concrete heat flow. Agreement with the continuous
heat flow determines the L¹ action uniquely at every positive time. -/
structure HeatCore (V : Vessel Ω) (n : ℕ) (C₀ : ℝ)
    (S : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)) (P : ℝ → (Ω →₁[V.μ] ℝ) →L[ℝ] C(Ω,ℝ)) : Prop where
  dim : 0 < n
  smooth : 1 ≤ C₀
  zero : ∀ v, S 0 v = v
  evolution : ∀ u ≥ 0, ∀ t ≥ 0, ∀ v, S (t+u) v = S t (S u v)
  joint : ContinuousOn (fun p : ℝ × C(Ω,ℝ) => S p.1 p.2) (Ici 0 ×ˢ univ)
  positive : ∀ t ≥ 0, ∀ v, (∀ z, 0 ≤ v z) → ∀ z, 0 ≤ S t v z
  constants : ∀ t ≥ 0, S t 1 = 1
  mass : ∀ t ≥ 0, ∀ v, (∫ z, S t v z ∂V.μ) = ∫ z, v z ∂V.μ
  symmetric : ∀ t ≥ 0, ∀ u v : C(Ω,ℝ),
    (∫ z, S t v z * u z ∂V.μ) = ∫ z, v z * S t u z ∂V.μ
  first : ∀ t ≥ 0, S t V.ψ = exp (-t) • V.ψ
  fixed : ∀ v : C(Ω,ℝ), (∫ z, v z ∂V.μ) = 0 → (∀ t ≥ 0, S t v = v) → v = 0
  normalized : ∀ v : C(Ω,ℝ), v ≠ 0 → (∫ z, v z ∂V.μ) = 0 → ∀ r > 0,
    (∀ t ≥ 0, S t v = exp (-r*t) • v) → 1 ≤ r
  agrees : ∀ t > 0, ∀ v : C(Ω,ℝ), P t (inL1 V v) = S t v
  smoothing : ∀ t > 0, ∀ f : Ω → ℝ, ∀ hf : Integrable f V.μ,
    (∀ᵐ z ∂V.μ, 0 ≤ f z) → (∫ z, f z ∂V.μ) = 1 →
    ∀ z, P t (hf.toL1 f) z ≤ C₀*(1+t^(-(n:ℝ)/2))


namespace HeatCore
variable {V : Vessel Ω} {n : ℕ} {C₀ : ℝ}
  {S : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)} {P : ℝ → (Ω →₁[V.μ] ℝ) →L[ℝ] C(Ω,ℝ)}
  [NormalSpace Ω] [V.μ.WeaklyRegular]

theorem dense (V : Vessel Ω) [V.μ.WeaklyRegular] : DenseRange (inL1 V) :=
  ContinuousMap.toLp_denseRange ℝ V.μ ℝ (by simp : (1:ENNReal) ≠ ⊤)

variable (h : HeatCore V n C₀ S P)
include h

theorem restart : ∀ u > 0, ∀ t ≥ 0, ∀ v, P (t+u) v = S t (P u v) := by
  intro u hu t ht v
  refine (dense V).induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro f
  rw [h.agrees _ (add_pos_of_nonneg_of_pos ht hu),h.agrees u hu,h.evolution u hu.le t ht]

theorem preserves : ∀ t > 0, ∀ f : Ω → ℝ, ∀ hf : Integrable f V.μ,
    (∫ z, P t (hf.toL1 f) z ∂V.μ) = ∫ z, f z ∂V.μ := by
  intro t ht f hf
  have mass (v : Ω →₁[V.μ] ℝ) : testCLM V.μ 1 (P t v) = L1.integralCLM v := by
    refine (dense V).induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro g
    rw [h.agrees t ht,← L1.integral_eq]
    change moment V.μ 1 (S t g) = L1.integral ((field_integrable V.μ g).toL1 g)
    rw [← MeasureTheory.integral_eq g (field_integrable V.μ g)]
    simpa [moment] using h.mass t ht.le g
  rw [MeasureTheory.integral_eq f hf,L1.integral_eq,← mass]
  change _ = moment V.μ 1 _
  simp [moment]

theorem extension_unique {Q : ℝ → (Ω →₁[V.μ] ℝ) →L[ℝ] C(Ω,ℝ)}
    (hq : ∀ t > 0, ∀ v, Q t (inL1 V v) = S t v) {t : ℝ} (ht : 0 < t) : P t = Q t := by
  ext v x
  suffices P t v = Q t v from congrFun (congrArg DFunLike.coe this) x
  refine (dense V).induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro f
  rw [h.agrees _ ht, hq _ ht]

def heat : Heat V where
  n := n
  C₀ := C₀
  dim := h.dim
  smooth := h.smooth
  L v := derivWithin (fun t => S t v) (Ici 0) 0
  S := S
  P := P
  zero := h.zero
  evolution := h.evolution
  joint := h.joint
  positive := h.positive
  constants := h.constants
  mass := h.mass
  symmetric := h.symmetric
  first := h.first
  fixed := h.fixed
  normalized := h.normalized
  agrees := h.agrees
  restart := h.restart
  preserves := h.preserves
  smoothing := h.smoothing

theorem generator (v w : C(Ω,ℝ)) (hd : HasDerivWithinAt (fun r => S r v) w (Ici 0) 0) :
    h.heat.L v = w :=
  hd.derivWithin (uniqueDiffWithinAt_Ici 0)

theorem trials
    {D : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)} {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ r > 0, HasDerivAt S (D r) r) (hD : ∀ r > 0, ‖D r‖ ≤ K/r)
    {T k : ℕ → ℝ} (ht : ∀ i, 0 < T i) (hk : ∀ i, 0 < k i) (hg : Tendsto T atTop atTop) :
    ∃ p : Trials h.heat, p.T = T ∧ p.k = k :=
  has_trials (H := h.heat) h.generator hK hd hD ht hk hg

end HeatCore
end PlacementProofs
end
