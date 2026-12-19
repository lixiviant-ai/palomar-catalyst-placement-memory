module
public import Placement.SmoothKernel
public import Placement.BoxTrial

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.SmoothVessel
open KernelOperator GaussianBound CatalystPlacement

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : Vessel Ω} {K : ℝ → Kernel Ω}
  {n : ℕ} {A b σ r₀ D t : ℝ} {U : Set Ω}

private lemma comp_deriv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y)
    {f : ℝ → X} {d : X} {t : ℝ} (hd : HasDerivAt f d t) :
    HasDerivAt (fun s => L (f s)) (L d) t :=
  L.hasFDerivAt.comp_hasDerivAt t hd

/-- Classical inputs specific to the vessel. The first mode and normalization
refer only to individual eigenfunctions. No completeness assumption, uniform
decay estimate, or large-time derivative bound is needed. The heat time is
normalized to make the chosen first frequency equal to one. -/
structure Inputs (V : Vessel Ω) (K : ℝ → Kernel Ω) (U : Set Ω)
    (n : ℕ) (A b σ r₀ D : ℝ) : Prop extends Data V.μ K U n A b σ r₀ where
  dim : 0 < n
  first : ∀ t > 0, continuousOp V.μ (K t) V.ψ = exp (-t) • V.ψ
  normalized : ∀ v : C(Ω,ℝ), v ≠ 0 → (∫ z, v z ∂V.μ) = 0 → ∀ r > 0,
    (∀ t > 0, continuousOp V.μ (K t) v = exp (-r*t) • v) → 1 ≤ r
  bound : 0 ≤ D
  diff : ∀ t ∈ Ioc (0:ℝ) 1, DifferentiableAt ℝ K t
  slope : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x, (∫ y, |deriv K t x y| ∂V.μ) ≤ D/t

namespace Inputs
variable (H : Inputs V K U n A b σ r₀ D)
include H

theorem core : HeatCore V n (cost n A b σ r₀) (heatOperator V.μ K)
    (fun t => op V.μ (K t)) := by
  let : Measure.IsOpenPosMeasure V.μ := V.support
  refine ⟨H.dim,le_max_left _ _,fun v => by simp [heatOperator],
    H.toData.evolution,H.toData.joint,operator_pos H.pos,H.toData.constants,
    H.toData.preserves,H.toData.symmetric,?_,H.toData.fixed,?_,?_,?_⟩
  · intro t ht
    rcases ht.eq_or_lt with hh|hh
    · subst t
      simp [heatOperator]
    rw [heatOperator,ite_eq_left hh,H.first _ hh]
  · intro v hv hz r hr he
    apply H.normalized v hv hz r hr
    intro t ht
    simpa only [heatOperator,ite_eq_left ht] using he t ht.le
  · intro t ht v
    rw [heatOperator,ite_eq_left ht]
    ext x
    exact (KernelOperator.eval V.μ (K t) (field_integrable V.μ v) x).trans
      (KernelOperator.continuous_eval V.μ (K t) v x).symm
  · exact GaussianBound.profile H.toLocalEstimate (fun s hs x y => (H.pos s hs x y).le)
      H.mass H.restart

/-- The bounded-domain heat object is assembled from its continuous
kernel. Its L¹ restart law and mass conservation follow by density. -/
def heat (H : Inputs V K U n A b σ r₀ D) : Heat V := H.core.heat

theorem short (ht : t ∈ Ioc (0:ℝ) 1) :
    HasDerivAt H.heat.S (continuousOp V.μ (deriv K t)) t ∧ ‖continuousOp V.μ (deriv K t)‖ ≤ D/t := by
  constructor
  · have hd := DifferentiableAt.hasDerivAt (f := K) (H.diff t ht)
    apply (comp_deriv (Y := C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)) (continuousOp V.μ) (f := K) hd).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht.1] with s hs
    change heatOperator V.μ K s = _
    rw [heatOperator,ite_eq_left hs]
  · have hp := div_nonneg H.bound ht.1.le
    apply ContinuousLinearMap.opNorm_le_bound _ hp
    intro v
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    rw [KernelOperator.continuous_eval]
    have hi := (field_integrable V.μ (deriv K t x)).abs.const_mul ‖v‖
    apply (norm_integral_le_of_norm_le hi _).trans
    · rw [integral_const_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (H.slope _ ht x) (norm_nonneg _)
    · filter_upwards with y
      rw [norm_mul,Real.norm_eq_abs (deriv K t x y)]
      exact mul_le_mul_of_nonneg_right (v.norm_coe_le_norm y) (abs_nonneg _)

end Inputs

private lemma mean_zero (H : Heat V) {B : C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)}
    (hd : HasDerivAt H.S B 1) (v : C(Ω,ℝ)) :
    average V.μ (B v) = 0 := by
  let ev := ContinuousLinearMap.apply ℝ C(Ω,ℝ) v
  have hh := comp_deriv (Y := ℝ) ((testCLM V.μ 1).comp ev) (f := H.S) hd
  have hc : HasDerivAt (fun s => average V.μ (H.S s v)) 0 1 := by
    apply (hasDerivAt_const (1:ℝ) (average V.μ v)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (zero_lt_one (α := ℝ))] with s hs
    rw [average_eq,average_eq,H.mass _ hs.le]
  exact hh.unique hc

private lemma later (H : Heat V) {B : C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)}
    (hd : HasDerivAt H.S B 1) (ht : 1 < t) :
    HasDerivAt H.S ((H.S (t-1)).comp B) t := by
  let s := t-1
  have hs : 0 ≤ s := (sub_pos.mpr ht).le
  have hd' : HasDerivAt H.S B (t-s) := by rw [show t-s = 1 by unfold s; ring]; exact hd
  have hh : HasDerivAt (fun u => H.S (u-s)) B t := by
    simpa only [Function.comp_def,one_smul] using!
      HasDerivAt.scomp (g₁ := H.S) t hd' ((hasDerivAt_id' t).sub_const s)
  let F := ContinuousLinearMap.compL ℝ C(Ω,ℝ) C(Ω,ℝ) C(Ω,ℝ) (H.S s)
  apply (comp_deriv (Y := C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)) F (f := fun u => H.S (u-s)) hh).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show s < t by unfold s; linarith)] with u hu
  ext v z
  have he := H.evolution _ (sub_nonneg.mpr hu.le) _ hs v
  rw [add_sub_cancel] at he
  exact congrArg (fun f : C(Ω,ℝ) => f z) he

/-- After time one, differentiate only the first unit of heat flow.
Its derivative has mean zero, so the normalized spectral gap applies to
the remaining time. -/
private theorem continue_estimate (H : Heat V) {B : C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)}
    (hd : HasDerivAt H.S B 1) (hb : ‖B‖ ≤ D) (ht : 1 < t) :
    ‖(H.S (t-1)).comp B‖ ≤ (system H).M/2*D/t := by
  have hM := (system H).gap
  have hD := (norm_nonneg B).trans hb
  have ht' := zero_lt_one.trans ht
  have h1 : exp (-(t-1)) ≤ 1/t := by
    rw [exp_neg,one_div]
    exact inv_anti₀ ht' (by linarith [add_one_le_exp (t-1)])
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hg : ‖H.S (t-1) (B v)‖ ≤ (system H).M/2 * exp (-(t-1)) * ‖B v‖ :=
    (flow H).gap _ (sub_pos.mpr ht).le _ (mean_zero H hd v)
  apply hg.trans
  have hB := (B.le_opNorm v).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg v))
  apply (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (system H).M/2))
    hB (norm_nonneg _) (by positivity)).trans_eq
  ring

namespace Inputs
variable (H : Inputs V K U n A b σ r₀ D)
include H

/-- Uniform operator estimate used in differentiating the mild solutions.
The input derivative estimate only concerns 0 < t ≤ 1. -/
theorem derivative (t : ℝ) (ht : 0 < t) :
    HasDerivAt H.heat.S (deriv H.heat.S t) t ∧
      ‖deriv H.heat.S t‖ ≤ max D ((system H.heat).M/2*D)/t := by
  rcases le_or_gt t 1 with hs | hs
  · obtain ⟨hd,hb⟩ := H.short (t := t) ⟨ht,hs⟩
    rw [HasDerivAt.deriv (f := H.heat.S) hd]
    exact ⟨hd,hb.trans (div_le_div_of_nonneg_right (le_max_left _ _) ht.le)⟩
  obtain ⟨hd,hb⟩ := H.short (t := 1) ⟨zero_lt_one,le_rfl⟩
  rw [div_one] at hb
  have hh := later H.heat hd hs
  rw [HasDerivAt.deriv (f := H.heat.S) hh]
  exact ⟨hh,(continue_estimate H.heat hd hb hs).trans
    (div_le_div_of_nonneg_right (le_max_right _ _) ht.le)⟩

/-- Existence for every prescribed sequence of positive diffusion rates
and diverging positive observation times, conditional on the classical
kernel and spectral inputs stated above. -/
theorem trials {T k : ℕ → ℝ} (ht : ∀ i, 0 < T i) (hk : ∀ i, 0 < k i)
    (hg : Tendsto T atTop atTop) :
    ∃ p : Trials H.heat, p.T = T ∧ p.k = k :=
  H.core.trials (D := deriv H.heat.S) (H.bound.trans (le_max_left _ _))
    (fun t h => (H.derivative t h).1) (fun t h => (H.derivative t h).2) ht hk hg

end Inputs
end PlacementProofs.SmoothVessel
end
