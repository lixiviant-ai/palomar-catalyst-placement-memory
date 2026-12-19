module
public import Placement.Kernel
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace PlacementProofs

def flat (ν T t : ℝ) :=
  exp (ν*(t-T)) / (1 - exp (-ν*T) + exp (ν*(t-T)))

theorem flat_initial (ν T : ℝ) : flat ν T 0 = exp (-ν*T) := by
  simp [flat,neg_mul]

theorem flat_center (ν T : ℝ) : flat ν T T = 1 / (2 - exp (-ν*T)) := by
  simp only [flat,sub_self,mul_zero,exp_zero]
  congr 1
  ring

variable {ν T : ℝ}

theorem flat_denom (hν : 0 < ν) (ht : 0 < T) : 0 < 1 - exp (-ν*T) := by
  rw [sub_pos,exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (by linarith) ht

theorem flat_deriv (hν : 0 < ν) (ht : 0 < T) (t : ℝ) :
    HasDerivAt (flat ν T) (ν * flat ν T t * (1-flat ν T t)) t := by
  have hp := flat_denom hν ht
  have H := (((hasDerivAt_id' t).sub_const T).const_mul ν).exp
  have d := H.div (H.const_add (1 - exp (-ν*T))) (by positivity)
  unfold flat
  simp only [mul_one] at d
  convert d using 1
  have hne : 1 - exp (-ν*T) + exp (ν*(t-T)) ≠ 0 := (add_pos hp (exp_pos _)).ne'
  generalize 1 - exp (-ν*T) + exp (ν*(t-T)) = a at hne ⊢
  field_simp


theorem flat_primitive (hν : 0 < ν) (ht : 0 < T) (t : ℝ) :
    (∫ r in (0:ℝ)..t, flat ν T r) = log (1 - exp (-ν*T) + exp (ν*(t-T))) / ν := by
  have hp := flat_denom hν ht
  let F := fun r => log (1-exp (-ν*T)+exp (ν*(r-T))) / ν
  have hd : ∀ r, HasDerivAt F (flat ν T r) r := by
    intro r
    have H := (((hasDerivAt_id' r).sub_const T).const_mul ν).exp
    have d := ((H.const_add (1-exp (-ν*T))).log (by positivity)).div_const ν
    unfold F flat
    simp only [mul_one] at d
    convert d using 1
    all_goals field_simp
  have hc : Continuous (flat ν T) :=
    continuous_iff_continuousAt.mpr (fun r => (flat_deriv hν ht r).continuousAt)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun r _ => hd r)
    (hc.intervalIntegrable _ _)]
  simp [F,neg_mul]

theorem centered_flat_limit (hν : 0 < ν) {time shift : ℕ → ℝ} {s : ℝ}
    (ht : ∀ i, 0 < time i) (hT : Tendsto time atTop atTop)
    (hs : Tendsto shift atTop (𝓝 s)) :
    Tendsto (fun i => ∫ r in (0:ℝ)..time i + shift i, flat ν (time i) r)
      atTop (𝓝 (exposure ν s)) := by
  have he : Tendsto (fun i => exp (-ν*time i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp (hT.const_mul_atTop hν)
  have hh := ((tendsto_const_nhds (x := (1:ℝ))).sub he).add ((continuous_exp.tendsto _).comp (hs.const_mul ν))
  simp only [sub_zero] at hh
  simp only [flat_primitive hν (ht _),add_sub_cancel_left,exposure]
  exact (hh.log (show 1 + exp (ν*s) ≠ 0 by positivity)).div_const ν


/-- The cost of integrating the normalized mean loss stays bounded as
activation recedes. The factor is 1/ν rather than the observation time. -/
theorem exposure_deficit {t B : ℝ} {c : ℝ → ℝ}
    (hν : 0 < ν) (ht : 0 < T) (ho : t ∈ Icc 0 T) (hb : 0 ≤ B)
    (hc : ContinuousOn c (Icc 0 t))
    (hl : ∀ r ∈ Icc 0 t, 0 ≤ flat ν T r - c r ∧ flat ν T r - c r ≤ B * exp (ν*(r-T))) :
    0 ≤ (∫ r in (0:ℝ)..t, flat ν T r) - (∫ r in (0:ℝ)..t, c r) ∧
      (∫ r in (0:ℝ)..t, flat ν T r) - (∫ r in (0:ℝ)..t, c r) ≤ B / ν := by
  have hf : Continuous (flat ν T) :=
    continuous_iff_continuousAt.mpr (fun r => (flat_deriv hν ht r).continuousAt)
  have hi := hf.intervalIntegrable (μ := volume) 0 t
  have hj := hc.intervalIntegrable_of_Icc (μ := volume) ho.1
  rw [← intervalIntegral.integral_sub hi hj]
  refine ⟨intervalIntegral.integral_nonneg ho.1 (fun r hr => (hl r hr).1), ?_⟩
  let F := fun r => B / ν * exp (ν*(r-T))
  have hd : ∀ r, HasDerivAt F (B * exp (ν*(r-T))) r := by
    intro r
    have hh := ((((hasDerivAt_id' r).sub_const T).const_mul ν).exp).const_mul (B / ν)
    unfold F
    convert hh using 1
    field_simp
  have he : Continuous (fun r => B * exp (ν*(r-T))) := by fun_prop
  refine (intervalIntegral.integral_mono_on ho.1 (hi.sub hj)
    (he.intervalIntegrable _ _) (fun r hr => (hl r hr).2)).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun r _ => hd r)
    (he.intervalIntegrable _ _)]
  exact (sub_le_self _ (show 0 ≤ F 0 by unfold F; positivity)).trans
    (mul_le_of_le_one_right (div_nonneg hb hν.le)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hν.le (sub_nonpos.mpr ho.2))))


theorem gate_product (hν : 0 < ν) (s : ℝ) :
    exp (ν*s) * exp (-(2*ν*exposure ν s)) = gate ν s * (1-gate ν s) := by
  have hx : 0 < 1 + exp (ν*s) := by positivity
  rw [show 2*ν*exposure ν s = log (1 + exp (ν*s)) + log (1 + exp (ν*s)) by
    unfold exposure; field_simp; ring]
  rw [exp_neg, exp_add, exp_log hx]
  unfold gate
  rw [neg_mul, exp_neg]
  have h := exp_pos (ν*s)
  generalize exp (ν*s) = a at *
  field_simp
  ring

/-- The overlap need not converge. Keeping the same coefficient on both
sides is essential when the initial profile varies with seed size. -/
theorem centered_mode_limit {shift z a m err : ℕ → ℝ} {s P : ℝ}
    (hν : 0 < ν) (hs : Tendsto shift atTop (𝓝 s))
    (hm : Tendsto m atTop (𝓝 (exposure ν s))) (he : Tendsto err atTop (𝓝 0))
    (ha : ∀ i, |a i| ≤ P)
    (hz : ∀ i, |z i - a i * exp (-(2*ν*m i))| ≤ err i) :
    Tendsto (fun i => exp (ν*shift i) * z i - a i * (gate ν s * (1-gate ν s)))
      atTop (𝓝 0) := by
  have hs' := (continuous_exp.tendsto _).comp (hs.const_mul ν)
  have hm' := (continuous_exp.tendsto _).comp (hm.const_mul (2*ν)).neg
  have h1 := hs'.mul he
  have h2 := ((hs'.mul hm').sub_const (exp (ν*s)*exp (-(2*ν*exposure ν s)))).abs.const_mul P
  have h := h1.add h2
  simp only [mul_zero, sub_self, abs_zero, add_zero] at h
  refine squeeze_zero_norm (fun i => ?_) h
  rw [Real.norm_eq_abs]
  rw [← gate_product hν]
  have haux := abs_add_le
    (exp (ν*shift i) * (z i - a i*exp (-(2*ν*m i))))
    (a i * (exp (ν*shift i)*exp (-(2*ν*m i)) - exp (ν*s)*exp (-(2*ν*exposure ν s))))
  rw [show exp (ν*shift i) * z i - a i * (exp (ν*s)*exp (-(2*ν*exposure ν s))) =
    exp (ν*shift i) * (z i - a i*exp (-(2*ν*m i))) +
    a i * (exp (ν*shift i)*exp (-(2*ν*m i)) - exp (ν*s)*exp (-(2*ν*exposure ν s))) by ring]
  refine haux.trans ?_
  rw [abs_mul, abs_of_pos (exp_pos _),abs_mul (a i)]
  exact add_le_add (mul_le_mul_of_nonneg_left (hz i) (exp_pos _).le)
    (mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _))

end PlacementProofs








