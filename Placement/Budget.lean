module
public import Placement.Catalyst
public import Placement.Comparison

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {n : ℕ} {C ν T k t D : ℝ}

def budget (n : ℕ) (C ν T k D u : ℝ) :=
  D * ∫ r in (0:ℝ)..u, heatDecay n C ν T k r

theorem budget_cont (hC : 0 ≤ C) (hk : 0 ≤ k) :
    Continuous (budget n C ν T k D) :=
  continuous_const.mul
    (intervalIntegral.continuous_primitive (heatDecay_integrable n hC ν T hk) 0)

theorem budget_deriv (hC : 0 ≤ C) (hk : 0 < k) (ht : 0 < t) :
    HasDerivAt (budget n C ν T k D) (D * heatDecay n C ν T k t) t := by
  have hc : ContinuousOn (heatDecay n C ν T k) (Ioi 0) := by
    intro r hr
    have hr' : 0 < r := hr
    have hkr : 0 < k*r := mul_pos hk hr'
    apply ContinuousAt.continuousWithinAt
    unfold heatDecay
    apply ContinuousAt.mul _ (by fun_prop)
    have he : heatCap n C ν T k =ᶠ[𝓝 r] fun x =>
        min 1 (C * exp (ν * (x - T)) * (1 + (k*x) ^ (-(n : ℝ)/2))) := by
      filter_upwards [Ioi_mem_nhds hr'] with x hx
      simp [heatCap, show 0 < x from hx]
    apply ContinuousAt.congr _ he.symm
    fun_prop (disch := exact Or.inl (ne_of_gt hkr))
  exact (intervalIntegral.integral_hasDerivAt_right (heatDecay_integrable n hC ν T hk.le 0 t)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hc.continuousAt (Ioi_mem_nhds ht))).const_mul D

theorem budget_nonneg (hC : 0 ≤ C) (hk : 0 ≤ k) (hD : 0 ≤ D) (ht : 0 ≤ t) :
    0 ≤ budget n C ν T k D t :=
  mul_nonneg hD (intervalIntegral.integral_nonneg ht fun r _ =>
    mul_nonneg (heatCap_range n hC ν T hk r).1 (exp_pos _).le)

/-- Every observation time up to activation has the same vanishing error
bound; the observation sequence is arbitrary. -/
theorem budget_zero (hn : 0 < n) (hC : 0 ≤ C) (hν : 0 < ν) (hD : 0 ≤ D)
    {time rate obs : ℕ → ℝ} (hk : ∀ i, 0 < rate i)
    (hT : Tendsto time atTop atTop) (hξ : Tendsto (fun i => rate i * time i) atTop atTop)
    (ho : ∀ i, obs i ∈ Icc 0 (time i)) :
    Tendsto (fun i => budget n C ν (time i) (rate i) D (obs i)) atTop (𝓝 0) := by
  have h := (heatDecay_zero hn hC hν hk hT hξ).const_mul D
  rw [mul_zero] at h
  refine squeeze_zero (fun i => budget_nonneg hC (hk i).le hD (ho i).1) (fun i => ?_) h
  apply mul_le_mul_of_nonneg_left _ hD
  exact intervalIntegral.integral_mono_interval le_rfl (ho i).1 (ho i).2
    (Eventually.of_forall fun r => mul_nonneg
      (heatCap_range n hC ν (time i) (hk i).le r).1 (exp_pos _).le)
    (heatDecay_integrable n hC ν _ (hk i).le _ _)

/-- Test the quadratic fluctuation against any bounded mode. Neither an L²
estimate nor a pointwise lower bound for the catalyst is required. -/
theorem variance_test {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {z ψ : Ω → ℝ} {U L P : ℝ}
    (hz : Integrable z μ) (hψ : AEStronglyMeasurable ψ μ)
    (hu : ∀ᵐ x ∂μ, |z x| ≤ U) (hp : ∀ᵐ x ∂μ, |ψ x| ≤ P)
    (hU : 0 ≤ U) (hP : 0 ≤ P) (hL : ∫ x, |z x| ∂μ ≤ L) :
    |∫ x, z x ^ 2 * ψ x ∂μ| ≤ U * P * L := by
  have ht : ∀ᵐ x ∂μ, ‖z x ^ 2 * ψ x‖ ≤ U * P * |z x| := by
    filter_upwards [hu,hp] with x hx hy
    rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_two, mul_right_comm, mul_assoc]
    calc
      _ ≤ U * (P * |z x|) := by gcongr
      _ = _ := by ring
  have hi := hz.abs.const_mul (U * P)
  have hj : Integrable (fun x => z x ^ 2 * ψ x) μ :=
    hi.mono' (by simp only [pow_two]; exact (hz.aestronglyMeasurable.mul hz.aestronglyMeasurable).mul hψ) ht
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hj.norm hi ht).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hL (mul_nonneg hU hP)

/-- Cancel exactly one diffusive exponential against the normalization.
The remaining one is part of the integrable heat envelope. -/
theorem variance_scaled {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {z ψ : Ω → ℝ} {U L P E : ℝ} (hE : 0 < E) (hν : 0 ≤ ν)
    (hC : 0 ≤ C) (hk : 0 ≤ k) (hU : 0 ≤ U) (hP : 0 ≤ P)
    (hz : Integrable z μ) (hψ : AEStronglyMeasurable ψ μ)
    (hu : ∀ᵐ x ∂μ, |z x| ≤ U * heatDecay n C ν T k t)
    (hp : ∀ᵐ x ∂μ, |ψ x| ≤ P)
    (hL : ∫ x, |z x| ∂μ ≤ L * E * exp (-(k*t))) :
    |ν * (exp (k*t) / E) * (∫ x, z x ^ 2 * ψ x ∂μ)| ≤
      (ν * U * P * L) * heatDecay n C ν T k t := by
  have hn : 0 ≤ U * heatDecay n C ν T k t := mul_nonneg hU
    (mul_nonneg (heatCap_range n hC ν T hk t).1 (exp_pos _).le)
  have h := variance_test hz hψ hu hp hn hP hL
  have hs : 0 ≤ ν * (exp (k*t) / E) := by positivity
  rw [abs_mul, abs_of_nonneg hs]
  apply le_trans (mul_le_mul_of_nonneg_left h hs)
  rw [exp_neg]
  apply le_of_eq
  field_simp

end PlacementProofs



