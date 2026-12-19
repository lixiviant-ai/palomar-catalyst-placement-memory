module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open Real Filter MeasureTheory Set
open scoped Topology

namespace PlacementProofs

/-- Capped Neumann heat majorant from §4. Use the physical cap before time zero and
at zero so the totalized real power at zero does not suppress a concentrated seed. -/
noncomputable def heatCap (n : ℕ) (C ν T b t : ℝ) : ℝ :=
  if 0 < t then min 1 (C * exp (ν * (t - T)) * (1 + (b*t) ^ (-(n : ℝ)/2))) else 1

/-- Size of the mean-zero part of the envelope after the spectral gap decay. -/
noncomputable def heatDecay (n : ℕ) (C ν T b t : ℝ) : ℝ :=
  heatCap n C ν T b t * exp (-(b*t))

variable {n : ℕ} {C ν T b t : ℝ}

theorem heatCap_range (n : ℕ) (hC : 0 ≤ C) (ν T : ℝ) (hb : 0 ≤ b) (t : ℝ) :
    heatCap n C ν T b t ∈ Icc (0 : ℝ) 1 := by
  unfold heatCap
  split
  · refine ⟨le_min zero_le_one ?_, min_le_left _ _⟩
    positivity
  · exact ⟨zero_le_one, le_rfl⟩

theorem heatCap_integrable (n : ℕ) (hC : 0 ≤ C) (ν T : ℝ) (hb : 0 ≤ b) (a z : ℝ) :
    IntervalIntegrable (heatCap n C ν T b) volume a z := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ?_ ?_
  · have hm : Measurable (heatCap n C ν T b) := by
      unfold heatCap
      exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
    exact hm.aestronglyMeasurable
  · filter_upwards with x
    obtain ⟨h₁,h₂⟩ := heatCap_range n hC ν T hb x
    simpa only [Real.norm_eq_abs, abs_of_nonneg h₁] using h₂

theorem heatDecay_integrable (n : ℕ) (hC : 0 ≤ C) (ν T : ℝ) (hb : 0 ≤ b) (a z : ℝ) :
    IntervalIntegrable (heatDecay n C ν T b) volume a z :=
  (heatCap_integrable n hC ν T hb a z).mul_continuousOn (by fun_prop)

/-- Away from the cap layer the singular heat factor costs at most an exponential
with exponent νT/4. -/
theorem heatCap_early (hn : 0 < n) (hC : 0 ≤ C) (hν : 0 < ν)
    (hT : 0 < T) (hb : 0 < b) (hξ : 1 ≤ b*T)
    (hl : T * exp (-(ν / (2*n)) * T) ≤ t) (hu : t ≤ T / 2) :
    heatCap n C ν T b t ≤ 2*C*exp (-(ν/4)*T) := by
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hl
  have h₁ : exp (-(ν / (2*n)) * T) ≤ b*t := by
    calc
      _ ≤ b*T * exp (-(ν / (2*n)) * T) := le_mul_of_one_le_left (exp_pos _).le hξ
      _ ≤ b*t := by rw [mul_assoc]; gcongr
  have h₂ : (b*t)^(-(n:ℝ)/2) ≤ exp (ν*T/4) := by
    refine (rpow_le_rpow_of_nonpos (exp_pos _) h₁ (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity : 0 ≤ (n:ℝ))) (by norm_num))).trans_eq ?_
    rw [← Real.exp_mul]
    congr 1
    have hn' : (n:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [heatCap, ite_eq_left ht]
  refine (min_le_right _ _).trans ?_
  calc
    _ ≤ C * exp (-(ν*T)/2) * (exp (ν*T/4) + exp (ν*T/4)) := by
      have h₃ : 1 ≤ exp (ν*T/4) := Real.one_le_exp_iff.mpr (by positivity)
      have h₄ : ν * (t - T) ≤ -(ν*T)/2 := by nlinarith
      gcongr
    _ = _ := by
      rw [← two_mul, show -(ν/4)*T = -(ν*T)/2 + ν*T/4 by ring, exp_add]
      ring

theorem heatCap_late (n : ℕ) (hC : 0 ≤ C) (ν : ℝ)
    (hT : 0 < T) (hb : 0 < b) (hξ : 1 ≤ b*T) (ht : T/2 ≤ t) :
    heatCap n C ν T b t ≤ C * (1 + (1/2 : ℝ)^(-(n:ℝ)/2)) * exp (ν*(t-T)) := by
  rw [heatCap, ite_eq_left (lt_of_lt_of_le (half_pos hT) ht)]
  refine (min_le_right _ _).trans ?_
  rw [mul_right_comm C]
  have h : 1/2 ≤ b*t := by nlinarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (rpow_le_rpow_of_nonpos (by norm_num) h (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity : 0 ≤ (n:ℝ))) (by norm_num)))) hC) (exp_pos _).le

/-- Size of the cap layer plus a bound for the remaining early integral. -/
noncomputable def heatRemainder (n : ℕ) (C ν T : ℝ) : ℝ :=
  T * exp (-(ν / (2*n)) * T) + T * (2*C*exp (-(ν/4)*T))

theorem heatCap_early_integral (hn : 0 < n) (hC : 0 ≤ C) (hν : 0 < ν)
    (hT : 0 < T) (hb : 0 < b) (hξ : 1 ≤ b*T) :
    (∫ t in (0 : ℝ)..T/2, heatCap n C ν T b t) ≤ heatRemainder n C ν T := by
  let z := T * exp (-(ν / (2*n)) * T)
  let v := 2*C*exp (-(ν/4)*T)
  have hz : 0 ≤ z := by unfold z; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hi := heatCap_integrable n hC ν T hb.le
  have head : ∀ u, 0 ≤ u → (∫ t in (0 : ℝ)..u, heatCap n C ν T b t) ≤ u := by
    intro u hu
    have h := intervalIntegral.integral_mono_on hu (hi 0 u)
      (intervalIntegrable_const (c := (1:ℝ))) (fun t _ => (heatCap_range n hC ν T hb.le t).2)
    simpa using h
  change _ ≤ z + T * v
  by_cases he : z ≤ T/2
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 z) (hi z (T/2))]
    refine add_le_add (head z hz) ?_
    have h := intervalIntegral.integral_mono_on he (hi z (T/2))
      (intervalIntegrable_const (c := v))
      (fun _ ht => heatCap_early hn hC hν hT hb hξ ht.1 ht.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hv)
  · exact (head _ (half_pos hT).le).trans ((le_of_not_ge he).trans
      (le_add_of_nonneg_right (mul_nonneg hT.le hv)))

theorem heatRemainder_zero (hn : 0 < n) (C : ℝ) (hν : 0 < ν) :
    Tendsto (heatRemainder n C ν) atTop (𝓝 0) := by
  have h (a : ℝ) (ha : 0 < a) :
      Tendsto (fun z : ℝ => z * exp (-a*z)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha
  have ha := h (ν / (2*n)) (by positivity)
  have hb := (h (ν/4) (by positivity)).const_mul (2*C)
  have hc := ha.add hb
  simp only [mul_zero, add_zero] at hc
  exact hc.congr (fun z => by simp only [heatRemainder]; ring)

private theorem exp_segment (hν : 0 < ν) (T a z : ℝ) :
    (∫ t in a..z, exp (ν * (t - T))) ≤ exp (ν*(z-T))/ν := by
  have hd : ∀ t : ℝ, HasDerivAt (fun r => exp (ν*(r-T))/ν) (exp (ν*(t-T))) t := by
    intro t
    convert ((((hasDerivAt_id' t).sub_const T).const_mul ν).exp.div_const ν) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  exact sub_le_self _ (by positivity)

private theorem exp_window (hν : 0 < ν) (T : ℝ) :
    (∫ t in T/2..T, exp (ν * (t - T))) ≤ 1/ν := by
  simpa using exp_segment hν T (T/2) T

theorem heatWeighted_integral (hn : 0 < n) (hC : 0 ≤ C) (hν : 0 < ν)
    (hT : 0 < T) (hb : 0 < b) {a : ℝ} (ha : 0 ≤ a) (hξ : 1 ≤ b*T) :
    (∫ t in (0:ℝ)..T, heatCap n C ν T b t * exp (-(a*t))) ≤
      heatRemainder n C ν T + C * (1 + (1/2 : ℝ)^(-(n:ℝ)/2)) * exp (-(a*T/2)) * (1/ν) := by
  have hi (x y : ℝ) : IntervalIntegrable (fun t => heatCap n C ν T b t * exp (-(a*t))) volume x y :=
    (heatCap_integrable n hC ν T hb.le x y).mul_continuousOn (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (T/2)) (hi (T/2) T)]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (heatCap_early_integral hn hC hν hT hb hξ)
    apply intervalIntegral.integral_mono_on (half_pos hT).le (hi 0 (T/2))
      (heatCap_integrable n hC ν T hb.le _ _)
    intro t ht
    exact mul_le_of_le_one_right (heatCap_range n hC ν T hb.le t).1
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha ht.1)))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_window hν T) (by positivity))
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith) (hi _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro t ht
    rw [mul_right_comm (C * _)]
    exact mul_le_mul (heatCap_late n hC ν hT hb hξ ht.1)
      (exp_le_exp.mpr (by nlinarith [ht.1])) (exp_pos _).le (by positivity)

theorem heatWeighted_zero (hn : 0 < n) (hC : 0 ≤ C) (hν : 0 < ν)
    {time rate weight : ℕ → ℝ} (hb : ∀ i, 0 < rate i) (ha : ∀ i, 0 ≤ weight i)
    (hT : Tendsto time atTop atTop) (hξ : Tendsto (fun i => rate i * time i) atTop atTop)
    (hη : Tendsto (fun i => weight i * time i) atTop atTop) :
    Tendsto (fun i => ∫ t in (0:ℝ)..time i, heatCap n C ν (time i) (rate i) t *
      exp (-(weight i*t)))
      atTop (𝓝 0) := by
  have he := tendsto_exp_neg_atTop_nhds_zero.comp (hη.atTop_div_const (by norm_num : (0:ℝ) < 2))
  have hm := ((heatRemainder_zero hn C hν).comp hT).add
    ((he.const_mul (C * (1 + (1/2 : ℝ)^(-(n:ℝ)/2)))).mul_const (1/ν))
  simp only [mul_zero, zero_mul, add_zero] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm ?_ ?_
  · filter_upwards [hT.eventually (eventually_ge_atTop 0)] with i hi
    exact intervalIntegral.integral_nonneg hi (fun t _ => mul_nonneg
      (heatCap_range n hC ν _ (hb i).le t).1 (exp_pos _).le)
  · filter_upwards [hT.eventually (eventually_gt_atTop 0),
      hξ.eventually (eventually_ge_atTop 1)] with i ht hx
    exact heatWeighted_integral hn hC hν ht (hb i) (ha i) hx


theorem heatDecay_integral (hn : 0 < n) (hC : 0 ≤ C) (hν : 0 < ν)
    (hT : 0 < T) (hb : 0 < b) (hξ : 1 ≤ b*T) :
    (∫ t in (0:ℝ)..T, heatDecay n C ν T b t) ≤
      heatRemainder n C ν T + C * (1 + (1/2 : ℝ)^(-(n:ℝ)/2)) * exp (-(b*T/2)) * (1/ν) :=
  heatWeighted_integral hn hC hν hT hb hb.le hξ

theorem heatDecay_zero (hn : 0 < n) (hC : 0 ≤ C) (hν : 0 < ν)
    {time rate : ℕ → ℝ} (hb : ∀ i, 0 < rate i)
    (hT : Tendsto time atTop atTop) (hξ : Tendsto (fun i => rate i * time i) atTop atTop) :
    Tendsto (fun i => ∫ t in (0:ℝ)..time i, heatDecay n C ν (time i) (rate i) t)
      atTop (𝓝 0) :=
  heatWeighted_zero hn hC hν hb (fun i => (hb i).le) hT hξ hξ

/-- The primitive Γ₀ accumulating exposure up to time t. -/
noncomputable def heatExposure (n : ℕ) (C ν T b t : ℝ) : ℝ :=
  ∫ r in (0:ℝ)..t, heatCap n C ν T b r

theorem heatExposure_le (hn : 0 < n) (hC : 0 ≤ C) (hν : 0 < ν)
    (hT : 0 < T) (hb : 0 < b) (hξ : 1 ≤ b*T) {t : ℝ} (ht : 0 ≤ t) :
    heatExposure n C ν T b t ≤ heatRemainder n C ν T +
      C * (1 + (1/2 : ℝ)^(-(n:ℝ)/2)) * (exp (ν*(t-T))/ν) := by
  have hi := heatCap_integrable n hC ν T hb.le
  have head := heatCap_early_integral hn hC hν hT hb hξ
  unfold heatExposure
  rcases le_total t (T/2) with he | he
  · apply le_trans _ (le_add_of_le_of_nonneg head (by positivity))
    exact intervalIntegral.integral_mono_interval le_rfl ht he
      (Eventually.of_forall fun r => (heatCap_range n hC ν T hb.le r).1) (hi _ _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (T/2)) (hi (T/2) t)]
  refine add_le_add head ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_segment hν T (T/2) t) (by positivity))
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on he (hi _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun _ h => heatCap_late n hC ν hT hb hξ h.1)

theorem heatExposure_integrable (n : ℕ) (hC : 0 ≤ C) (ν T : ℝ) (hb : 0 ≤ b) (a z : ℝ) :
    IntervalIntegrable (heatExposure n C ν T b) volume a z :=
  (intervalIntegral.continuous_primitive (heatCap_integrable n hC ν T hb) 0).intervalIntegrable a z

theorem heatExposure_integral (hn : 0 < n) (hC : 0 ≤ C) (hν : 0 < ν)
    (hT : 0 < T) (hb : 0 < b) (hξ : 1 ≤ b*T) :
    (∫ t in (0:ℝ)..T, heatExposure n C ν T b t) ≤ T * heatRemainder n C ν T +
      C * (1 + (1/2 : ℝ)^(-(n:ℝ)/2)) * ((1/ν)/ν) := by
  have h := intervalIntegral.integral_mono_on hT.le
    (heatExposure_integrable n hC ν T hb.le 0 T)
    (Continuous.intervalIntegrable (u := fun t => heatRemainder n C ν T +
      C * (1 + (1/2 : ℝ)^(-(n:ℝ)/2)) * (exp (ν*(t-T))/ν)) (by fun_prop) _ _)
    (fun _ h => heatExposure_le hn hC hν hT hb hξ h.1)
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div] at h
  have e := exp_segment hν T 0 T
  simp only [sub_self, mul_zero, exp_zero] at e
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right e hν.le) (by positivity)))

theorem heatRemainder_weighted_zero (hn : 0 < n) (C : ℝ) (hν : 0 < ν) :
    Tendsto (fun T => T * heatRemainder n C ν T) atTop (𝓝 0) := by
  have h (a : ℝ) (ha : 0 < a) :
      Tendsto (fun z : ℝ => z^2 * exp (-a*z)) atTop (𝓝 0) := by
    simpa [Real.rpow_two] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 a ha
  have ha := h (ν / (2*n)) (by positivity)
  have hb := (h (ν/4) (by positivity)).const_mul (2*C)
  have hc := ha.add hb
  simp only [mul_zero, add_zero] at hc
  exact hc.congr (fun z => by simp only [heatRemainder]; ring)

theorem heatCap_exposure_bounded (hn : 0 < n) (hC : 0 ≤ C) (hν : 0 < ν)
    {time rate : ℕ → ℝ} (hb : ∀ i, 0 < rate i)
    (hT : Tendsto time atTop atTop) (hξ : Tendsto (fun i => rate i * time i) atTop atTop) :
    ∀ᶠ i in atTop, (∫ t in (0:ℝ)..time i, heatCap n C ν (time i) (rate i) t +
      heatExposure n C ν (time i) (rate i) t) ∈
      Icc (0:ℝ) (2 + C * (1 + (1/2 : ℝ)^(-(n:ℝ)/2)) * (1/ν + (1/ν)/ν)) := by
  filter_upwards [hT.eventually (eventually_gt_atTop 0), hξ.eventually (eventually_ge_atTop 1),
    ((heatRemainder_zero hn C hν).comp hT).eventually (ge_mem_nhds zero_lt_one),
    ((heatRemainder_weighted_zero hn C hν).comp hT).eventually (ge_mem_nhds zero_lt_one)]
      with i ht hx h₁ h₂
  constructor
  · apply intervalIntegral.integral_nonneg ht.le
    intro t h
    exact add_nonneg (heatCap_range n hC ν _ (hb i).le t).1
      (intervalIntegral.integral_nonneg h.1 fun r _ => (heatCap_range n hC ν _ (hb i).le r).1)
  · rw [intervalIntegral.integral_add (heatCap_integrable n hC ν _ (hb i).le _ _)
      (heatExposure_integrable n hC ν _ (hb i).le _ _)]
    have e := heatExposure_le hn hC hν ht (hb i) hx ht.le
    simp only [sub_self, mul_zero, exp_zero, heatExposure] at e
    apply le_trans (add_le_add e (heatExposure_integral hn hC hν ht (hb i) hx))
    change heatRemainder n C ν (time i) ≤ 1 at h₁
    change time i * heatRemainder n C ν (time i) ≤ 1 at h₂
    linarith only [h₁, h₂]

end PlacementProofs







