module
public import Placement.Claims
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.Certificate
open CatalystPlacement

def weight (t : ℝ) := 2 * logistic 1 (0-t)

def density (p q : ℝ → ℝ) (t : ℝ) :=
  4 * (logistic 1 (0-t))^2 * (1-logistic 1 (0-t))^2 *
    (q t + log (1 + exp (-t)) * (p t-q t))

private lemma weight_le (t : ℝ) : weight t ≤ 2*exp (-t) := by
  simp only [weight,logistic,zero_sub,neg_one_mul,neg_neg,exp_neg,one_div]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (exp_pos t) (le_add_of_nonneg_left zero_le_one))
    zero_le_two

/-- Integrate an approximate antiderivative with its prescribed value at
infinity. The integrable error envelope also gives integrability of F'. -/
private theorem residual {F g : ℝ → ℝ} {ε L : ℝ}
    (he : 0 ≤ ε) (hlim : Tendsto F atTop (𝓝 L)) (hg : IntegrableOn g (Ioi 0))
    (h : ∀ t ≥ 0, ∃ d, HasDerivAt F d t ∧ |d + g t| ≤ ε * weight t) :
    |F 0 - (L + ∫ t in Ioi (0:ℝ), g t)| ≤ 2*ε := by
  have hd (t : ℝ) (ht : t ∈ Ici (0:ℝ)) : HasDerivAt F (deriv F t) t := by
    obtain ⟨d,hd,_⟩ := h t ht
    rwa [hd.deriv]
  have hb : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      ‖deriv F t + g t‖ ≤ (2*ε)*exp (-t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    obtain ⟨d,hh,he'⟩ := h t (le_of_lt ht)
    rw [hh.deriv,Real.norm_eq_abs]
    exact (he'.trans (mul_le_mul_of_nonneg_left (weight_le t) he)).trans_eq (by ring)
  have hi := (integrableOn_exp_neg_Ioi 0).const_mul (2*ε)
  have hj : IntegrableOn (fun t => deriv F t + g t) (Ioi 0) :=
    hi.mono' ((measurable_deriv F).aestronglyMeasurable.add hg.aestronglyMeasurable) hb
  have hk : IntegrableOn (deriv F) (Ioi 0) := by
    simpa only [IntegrableOn,Pi.sub_def,add_sub_cancel_right] using hj.sub hg
  have hs := norm_integral_le_of_norm_le hi hb
  rw [integral_add hk hg,integral_Ioi_of_hasDerivAt_of_tendsto' hd hk hlim,
    integral_const_mul,integral_exp_neg_Ioi_zero,mul_one,Real.norm_eq_abs] at hs
  rw [abs_sub_comm,show L + (∫ t in Ioi (0:ℝ), g t) - F 0 =
    L - F 0 + (∫ t in Ioi (0:ℝ), g t) by ring]
  exact hs

variable {p q : ℝ → ℝ}

private lemma density_eq (p q : ℝ → ℝ) : density p q = kernelDensity 1 0 2 1 p q := by
  funext t
  have hl : exp (-2 * log (1 + exp (-t))) = (1-logistic 1 (0-t))^2 := by
    rw [show -2 * log (1 + exp (-t)) = -(log (1 + exp (-t)) + log (1 + exp (-t))) by ring,
      exp_neg,exp_add,exp_log (by positivity),logistic]
    simp only [zero_sub,neg_one_mul,neg_neg,exp_neg]
    have h₀ := exp_pos t
    field_simp
    ring
  have ha : exp (-t) = logistic 1 (0-t)/(1-logistic 1 (0-t)) := by
    simp only [logistic,zero_sub,neg_one_mul,neg_neg,exp_neg]
    have hb : 1-1/(1+exp t) = exp t/(1+exp t) := by field_simp; ring
    rw [hb]
    field_simp
  have hb : 0 < 1-logistic 1 (0-t) := sub_pos.mpr (gate_bounds 1 (0-t)).2
  unfold density kernelDensity
  rw [coupling_eq,show exposure 1 (0-t) = log (1+exp (-t)) by simp [exposure],
    show -(2-1)*t = -t by ring,hl]
  change _ = exp (-t) * logistic 1 (0-t) * (1-logistic 1 (0-t)) * _
  conv_rhs => lhs; lhs; lhs; rw [ha]
  field_simp
  ring

theorem integral_error (b : Backward 1 2 p q) {F : ℝ → ℝ} {ε : ℝ}
    (he : 0 ≤ ε) (hlim : Tendsto F atTop (𝓝 0))
    (h : ∀ t ≥ 0, ∃ d, HasDerivAt F d t ∧ |d + density p q t| ≤ ε * weight t) :
    |F 0 - kernel 1 2 1 p q| ≤ 2*ε := by
  have ha : Adjoint (fun t => gate 1 (0-t)) p q 2 := b
  have hi : IntegrableOn (density p q) (Ioi 0) := by
    rw [density_eq]
    exact density_integrable zero_lt_one zero_le_two ha (by norm_num)
  have hr := residual he hlim hi h
  rw [zero_add,density_eq] at hr
  rw [kernel_eq zero_le_two b,forwardKernel_eq _ ha]
  exact hr

theorem reference_error (b : Backward 1 2 p q) {f : ℝ → ℝ × ℝ} (hf : Reference 1 2 f)
    {F : ℝ → ℝ} {ε : ℝ} (he : 0 ≤ ε)
    (hlim : Tendsto (fun t => F t - p t) atTop (𝓝 0))
    (h : ∀ t ≥ 0, ∃ d, HasDerivAt F d t ∧ |d| ≤ ε * weight t) :
    |F 0 - (f 0).1| ≤ 2*ε := by
  have ha : Adjoint (fun t => gate 1 (0-t)) p q 2 := b
  have hp : Tendsto p atTop (𝓝 (f 0).1) := by
    rw [reference_unique zero_lt_one zero_le_two hf.2 hf.1]
    apply (continuous_fst.continuousAt.tendsto.comp ((trajectory_limit zero_lt_one zero_le_two 0).comp tendsto_neg_atTop_atBot)).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have hx := adjoint_pairing ht ha (propagate_solves 1 (0-t) zero_le_two (1,0))
    simpa [trajectory] using hx
  have hl : Tendsto F atTop (𝓝 (f 0).1) := by
    simpa using hlim.add hp
  have hh : ∀ t ≥ 0, ∃ d, HasDerivAt F d t ∧ |d + (0:ℝ)| ≤ ε*weight t := by
    simpa using h
  simpa using residual (g := fun _ => 0) he hl integrableOn_zero hh

end PlacementProofs.Certificate
end
