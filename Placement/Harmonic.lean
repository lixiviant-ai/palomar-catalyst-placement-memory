module
public import Placement.Budget

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs

/-- The integrating factor for a catalyst harmonic. -/
def scaleMode (ν T k r : ℝ) := exp (k*r) / exp (ν*(r-T))

theorem scaleMode_deriv (ν T k r : ℝ) :
    HasDerivAt (scaleMode ν T k) ((k-ν)*scaleMode ν T k r) r := by
  unfold scaleMode
  simp only [← exp_sub]
  have h := (((hasDerivAt_id' r).const_mul k).sub
    (((hasDerivAt_id' r).sub_const T).const_mul ν)).exp
  simpa only [Pi.sub_apply,mul_one,mul_comm (k-ν)] using h

variable {n : ℕ} {C ν T k t D P f₁ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Quantitative form of (7), from the tested reaction equation and the
two fluctuation norms. All times in the interval share the same constant. -/
theorem harmonic_bound {χ : ℝ → Ω → ℝ} {ψ : Ω → ℝ} {c z : ℝ → ℝ}
    (ht : 0 ≤ t) (hC : 0 ≤ C) (hν : 0 < ν) (hk : 0 < k) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (cc : ContinuousOn c (Icc 0 t)) (cz : ContinuousOn z (Icc 0 t))
    (hc : ∀ r ∈ Ioo 0 t, 0 ≤ c r) (hz : z 0 = exp (-ν*T)*f₁)
    (hd : ∀ r ∈ Ioo 0 t, HasDerivAt z ((ν-k-2*ν*c r)*z r -
      ν*(∫ x, χ r x ^ 2 * ψ x ∂μ)) r)
    (hψ : AEStronglyMeasurable ψ μ) (hp : ∀ᵐ x ∂μ, |ψ x| ≤ P)
    (hi : ∀ r ∈ Ioo 0 t, Integrable (χ r) μ)
    (hu : ∀ r ∈ Ioo 0 t, ∀ᵐ x ∂μ, |χ r x| ≤ D * heatDecay n C ν T k r)
    (hL : ∀ r ∈ Ioo 0 t, ∫ x, |χ r x| ∂μ ≤ D * exp (ν*(r-T)) * exp (-(k*r))) :
    |scaleMode ν T k t * z t - f₁ * exp (-(2*ν * ∫ r in (0:ℝ)..t, c r))| ≤
      budget n C ν T k (ν*D*P*D) t := by
  let A := fun u => 2*ν * ∫ r in (0:ℝ)..u, c r
  have ca : ContinuousOn A (Icc 0 t) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (cc.intervalIntegrable_of_Icc (μ := volume) ht) left_mem_uIcc
    rw [uIcc_of_le ht] at h
    exact continuousOn_const.mul h
  have da : ∀ r ∈ Ioo 0 t, HasDerivAt A (2*ν*c r) r := by
    intro r hr
    have h := cc.mono Ioo_subset_Icc_self
    exact (intervalIntegral.integral_hasDerivAt_right
      ((cc.mono (Icc_subset_Icc le_rfl hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
      (h.stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (h.continuousAt (isOpen_Ioo.mem_nhds hr))).const_mul _
  have ch : Continuous (scaleMode ν T k) :=
    continuous_iff_continuousAt.mpr (fun r => (scaleMode_deriv ν T k r).continuousAt)
  refine mode_loss ht hν.le cz ch.continuousOn ca (budget_cont hC hk.le).continuousOn
    ?_ ?_ ?_ hd (fun r _ => scaleMode_deriv ν T k r) da
    (fun r hr => budget_deriv hC hk hr.1) ?_ ?_
  · rw [hz]
    simp [scaleMode, neg_mul, exp_neg]

  · simp [budget]
  · simp [A]
  · exact fun r hr => ⟨hc r hr, budget_nonneg hC hk.le (by positivity) hr.1.le⟩
  · exact fun r hr => variance_scaled (exp_pos _) hν.le hC hk.le hD hP
      (hi r hr) hψ (hu r hr) hp (hL r hr)

/-- Loss relative to the uniform logistic solution, on the same scale as
the initial growth. The constant is independent of the observation time. -/
theorem mean_bound {χ : ℝ → Ω → ℝ} {c f : ℝ → ℝ}
    (ht : 0 ≤ t) (hC : 0 ≤ C) (hν : 0 < ν) (hk : 0 < k) (hD : 0 ≤ D)
    (cc : ContinuousOn c (Icc 0 t)) (cf : ContinuousOn f (Icc 0 t))
    (hc : ∀ r ∈ Ioo 0 t, 0 ≤ f r + c r) (hz : f 0 = c 0)
    (hd : ∀ r ∈ Ioo 0 t, HasDerivAt c (ν*(c r*(1-c r) -
      (∫ x, χ r x ^ 2 ∂μ))) r)
    (hf : ∀ r ∈ Ioo 0 t, HasDerivAt f (ν*f r*(1-f r)) r)
    (hi : ∀ r ∈ Ioo 0 t, Integrable (χ r) μ)
    (hu : ∀ r ∈ Ioo 0 t, ∀ᵐ x ∂μ, |χ r x| ≤ D * heatDecay n C ν T k r)
    (hL : ∀ r ∈ Ioo 0 t, ∫ x, |χ r x| ∂μ ≤ D * exp (ν*(r-T)) * exp (-(k*r))) :
    0 ≤ scaleMode ν T 0 t * (f t - c t) ∧
    scaleMode ν T 0 t * (f t - c t) ≤ budget n C ν T k (ν*D*1*D) t := by
  let A := fun u => ν * ∫ r in (0:ℝ)..u, f r + c r
  have cs : ContinuousOn (fun r => f r + c r) (Icc 0 t) := cf.add cc
  have ca : ContinuousOn A (Icc 0 t) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (cs.intervalIntegrable_of_Icc (μ := volume) ht) left_mem_uIcc
    rw [uIcc_of_le ht] at h
    exact continuousOn_const.mul h
  have da : ∀ r ∈ Ioo 0 t, HasDerivAt A (ν*(f r+c r)) r := by
    intro r hr
    have h := cs.mono Ioo_subset_Icc_self
    exact (intervalIntegral.integral_hasDerivAt_right
      ((cs.mono (Icc_subset_Icc le_rfl hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
      (h.stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (h.continuousAt (isOpen_Ioo.mem_nhds hr))).const_mul _
  have ch : Continuous (scaleMode ν T 0) :=
    continuous_iff_continuousAt.mpr (fun r => (scaleMode_deriv ν T 0 r).continuousAt)
  refine mean_loss ht hν.le cc cf ch.continuousOn ca (budget_cont hC hk.le).continuousOn
    hz (by simp [budget]) hd hf (fun r _ => ?_) da
    (fun r hr => budget_deriv hC hk hr.1) ?_ ?_
  · simpa only [zero_sub] using scaleMode_deriv ν T 0 r
  · exact fun r hr => ⟨hc r hr, budget_nonneg hC hk.le (by positivity) hr.1.le⟩
  · intro r hr
    have hv : 0 ≤ ∫ x, χ r x ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
    have hl : 0 ≤ scaleMode ν T 0 r := by unfold scaleMode; positivity
    refine ⟨mul_nonneg (mul_nonneg hν.le hl) hv, ?_⟩
    have hm : scaleMode ν T 0 r ≤ scaleMode ν T k r := by
      unfold scaleMode
      exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by
        rw [zero_mul]; exact mul_nonneg hk.le hr.1.le)) (exp_pos _).le
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hν.le) hv)
    apply le_trans (le_abs_self _)
    have h := variance_scaled (exp_pos _) hν.le hC hk.le hD zero_le_one
      (hi r hr) (ψ := fun _ => 1) aestronglyMeasurable_const
      (hu r hr) (Eventually.of_forall fun _ => by simp) (hL r hr)
    simpa only [mul_one,scaleMode] using h

end PlacementProofs


