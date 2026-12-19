module
public import Placement.Bias
public import Placement.Fast
public import Placement.Readout

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace PlacementProofs

variable {ν T k η B t L d : ℝ}

/-- Replacing the flat denominator by its infinite-past limit costs one
initial seed fraction per reciprocal factor. -/
private theorem denom_cost {a b ε : ℝ} (ha : 1 ≤ a) (h : b = a+ε) (he : 0 ≤ ε) :
    |1/a-1/b| ≤ ε ∧ |1/a^2-1/b^2| ≤ 2*ε := by
  have hb : 1 ≤ b := by linarith
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have h₁ : |1/a-1/b| ≤ ε := by
    rw [div_sub_div _ _ ha'.ne' hb'.ne',one_mul,mul_one,
      show b-a=ε by linarith,abs_of_nonneg (by positivity : 0 ≤ ε/(a*b))]
    exact div_le_self he (one_le_mul_of_one_le_of_one_le ha hb)
  refine ⟨h₁,?_⟩
  have h₂ : |1/a+1/b| ≤ 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ 1/a+1/b)]
    linarith [div_le_self zero_le_one ha,div_le_self zero_le_one hb]
  rw [show 1/a^2-1/b^2 = (1/a+1/b)*(1/a-1/b) by field_simp; ring,abs_mul]
  exact mul_le_mul h₂ h₁ (abs_nonneg _) (by norm_num)

theorem flat_bias_cost (hν : 0 < ν) (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    |flat ν T t-gate ν (t-T)| ≤ exp (-ν*T) ∧
    |biasWeight ν T t-gate ν (t-T)*(1-gate ν (t-T))| ≤ 2*exp (-ν*T) := by
  let E := exp (ν*(t-T))
  have hp : 0 < E := exp_pos _
  have hE : E ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos hν.le (sub_nonpos.mpr ht.2))
  have he : exp (-ν*T) ≤ E := exp_le_exp.mpr (by nlinarith [ht.1])
  obtain ⟨h₁,h₂⟩ := denom_cost (a := 1-exp (-ν*T)+E) (b := 1+E)
    (by linarith) (by ring) (exp_pos (-ν*T)).le
  have hg : gate ν (t-T) = E/(1+E) := by
    unfold gate
    rw [neg_mul,exp_neg]
    change 1 / (1+E⁻¹) = _
    field_simp
    ring
  have hgg : gate ν (t-T)*(1-gate ν (t-T)) = E/(1+E)^2 := by
    rw [hg]
    field_simp
    ring
  rw [hgg,hg,biasWeight_eq hν hT]
  constructor
  · change |E/(1-exp (-ν*T)+E)-E/(1+E)| ≤ _
    rw [← mul_one_div E,← mul_one_div E (1+E),← mul_sub,abs_mul,abs_of_pos hp]
    exact (mul_le_of_le_one_left (abs_nonneg _) hE).trans h₁
  · change |E/(1-exp (-ν*T)+E)^2-E/(1+E)^2| ≤ _
    rw [← mul_one_div E,← mul_one_div E ((1+E)^2),← mul_sub,abs_mul,abs_of_pos hp]
    exact (mul_le_of_le_one_left (abs_nonneg _) hE).trans h₂

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {m : Measure Ω} [IsProbabilityMeasure m]
  {P : ℝ → C(Ω,ℝ) →ₗ[ℝ] C(Ω,ℝ)} {c : ℝ → C(Ω,ℝ)} {ψ : C(Ω,ℝ)}

/-- A unit first harmonic and a small positive bias. -/
structure BiasRun (m : Measure Ω) [IsProbabilityMeasure m] (P : ℝ → C(Ω,ℝ) →ₗ[ℝ] C(Ω,ℝ))
    (c : ℝ → C(Ω,ℝ)) (ψ : C(Ω,ℝ)) (ν T k η B L : ℝ) : Prop where
  heat : BiasHeat P c ψ ν T k 1 η
  nu : 0 < ν
  time : 0 < T
  rate : 0 ≤ k
  mix : k*T ≤ L
  bias : 0 < η
  norm : ‖ψ‖ ≤ B
  large : 1 ≤ B
  small : 4*(η*B) < 1
  center : moment m 1 ψ = 0
  orth : moment m ψ 1 = 0
  unit : moment m ψ ψ = 1

def biasCost (B L : ℝ) := 4*B^3*exp L

theorem BiasRun.modes (h : BiasRun m P c ψ ν T k η B L) (ht : t ∈ Icc 0 T) :
    |average m (c t)-flat ν T t| ≤ 4*B^2*η^2*exp (ν*(t-T))^2 ∧
    |exp (k*t)*moment m ψ (c t)-η*biasWeight ν T t| ≤
      biasCost B L * η^2*exp (ν*(t-T))^2 := by
  have hB := zero_lt_one.trans_le h.large
  have hη := h.bias
  obtain ⟨h₁,h₂⟩ := bias_moments m h.heat h.nu h.time h.rate zero_le_one h.norm
    (by positivity) (by rw [abs_of_pos hη]; exact h.small) ht h.center h.orth h.unit
  refine ⟨h₁,?_⟩
  have he : exp (k*t)*seedDerivative ν T 1 k t = biasWeight ν T t := by
    rw [seedDerivative_weight,neg_one_mul,neg_mul,exp_neg]
    field_simp
  rw [show exp (k*t)*moment m ψ (c t)-η*biasWeight ν T t =
    exp (k*t)*(moment m ψ (c t)-η*seedDerivative ν T 1 k t) by rw [← he];ring,
    abs_mul,abs_of_pos (exp_pos _)]
  exact (mul_le_mul (exp_le_exp.mpr ((mul_le_mul_of_nonneg_left ht.2 h.rate).trans h.mix))
    h₂ (abs_nonneg _) (exp_pos _).le).trans_eq (by unfold biasCost;ring)

/-- Centered catalyst and harmonic errors in the normalization of FastSample. -/
theorem BiasRun.centered (h : BiasRun m P c ψ ν T k η B L) (ht : t ∈ Icc 0 T) :
    |average m (c t)-gate ν (t-T)| ≤ 4*B^2*η^2+exp (-ν*T) ∧
    |exp (k*t)*moment m ψ (c t)/η-gate ν (t-T)*(1-gate ν (t-T))| ≤
      biasCost B L * η+2*exp (-ν*T) := by
  have he : exp (ν*(t-T))^2 ≤ 1 := pow_le_one₀ (exp_pos _).le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos h.nu.le (sub_nonpos.mpr ht.2)))
  obtain ⟨h₁,h₂⟩ := h.modes ht
  obtain ⟨h₃,h₄⟩ := flat_bias_cost h.nu h.time ht
  have hη := h.bias
  have hB := zero_lt_one.trans_le h.large
  refine ⟨(abs_sub_le _ (flat ν T t) _).trans
    (add_le_add (h₁.trans (mul_le_of_le_one_right (by positivity) he)) h₃),?_⟩
  apply (abs_sub_le _ (biasWeight ν T t) _).trans
  refine add_le_add ?_ h₄
  rw [div_sub' hη.ne', abs_div,abs_of_pos hη,div_le_iff₀ hη]
  exact (h₂.trans (mul_le_of_le_one_right (by unfold biasCost;positivity) he)).trans_eq (by ring)

/-- Error of the injection factor from its early value. The additional
factor E makes the normalized integral small even at Δ=0. -/
theorem BiasRun.early (h : BiasRun m P c ψ ν T k η B L) (ht : t ∈ Icc 0 T) :
    |scaleMode ν T k t * moment m ψ (c t)-η| ≤
      (biasCost B L*η^2 + 2*η)*exp (ν*(t-T)) := by
  let E := exp (ν*(t-T))
  let D := 1-exp (-ν*T)+E
  have hp : 0 < E := exp_pos _
  have he : exp (-ν*T) ≤ E := exp_le_exp.mpr (by nlinarith [ht.1,h.nu])
  have hd : 1 ≤ D := by unfold D; linarith
  have hx := (denom_cost (a := 1) (b := D) (ε := D-1) le_rfl
    (by ring) (sub_nonneg.mpr hd)).2
  have hy : |1/D^2-1| ≤ 2*E := by
    rw [abs_sub_comm]
    simp only [one_pow,div_one] at hx
    exact hx.trans (by unfold D;linarith [exp_pos (-ν*T)])
  apply (abs_sub_le _ (η*(1/D^2)) _).trans
  rw [add_mul]
  apply add_le_add
  · have h₂ := (h.modes ht).2
    rw [biasWeight_eq h.nu h.time] at h₂
    have heq : scaleMode ν T k t * moment m ψ (c t)-η*(1/D^2) =
        (exp (k*t)*moment m ψ (c t)-η*(E/D^2))/E := by
      unfold scaleMode
      change exp (k*t)/E * _ - _ = _
      field_simp
    rw [heq,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact h₂.trans_eq (by unfold E;ring)
  · rw [← mul_sub_one,abs_mul,abs_of_pos h.bias]
    exact (mul_le_mul_of_nonneg_left hy h.bias.le).trans_eq (by ring)

/-- Uniform comparison of accumulated exposure with the reference in
centered time. Integrating E instead of its supremum avoids a factor T. -/
theorem BiasRun.exposure_error (h : BiasRun m P c ψ ν T k η B L) (ht : t ∈ Icc 0 T) :
    |(∫ r in (0:ℝ)..t, average m (c r)) - exposure ν (t-T)| ≤
      4*B^2*η^2/ν + exp (-ν*T)/ν := by
  have hν := h.nu
  have h₁ : |(∫ r in (0:ℝ)..t, average m (c r)) - (∫ r in (0:ℝ)..t, flat ν T r)| ≤
      4*B^2*η^2/ν := by
    have hc : Continuous (fun r => average m (c r)) := (testCLM m 1).continuous.comp h.heat.cont
    have hf : Continuous (flat ν T) := continuous_iff_continuousAt.mpr fun r =>
      (flat_deriv hν h.time r).continuousAt
    rw [← intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
      ← Real.norm_eq_abs]
    have he (r : ℝ) : HasDerivAt (fun s => (4*B^2*η^2/ν)*exp (ν*(s-T)))
        (4*B^2*η^2*exp (ν*(r-T))) r := by
      convert ((((hasDerivAt_id' r).sub_const T).const_mul ν).exp.const_mul (4*B^2*η^2/ν)) using 1
      field_simp
    have hi : (∫ r in (0:ℝ)..t, 4*B^2*η^2*exp (ν*(r-T))) ≤ 4*B^2*η^2/ν := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => he r)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      exact (sub_le_self _ (by positivity)).trans (mul_le_of_le_one_right (by positivity)
        (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hν.le (sub_nonpos.mpr ht.2))))
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_
      (Continuous.intervalIntegrable (by fun_prop) _ _)) hi
    filter_upwards with r hr
    have hx := hr.2.trans ht.2
    rw [Real.norm_eq_abs]
    exact (h.modes (t := r) ⟨hr.1.le,hx⟩).1.trans
      (mul_le_mul_of_nonneg_left (pow_le_of_le_one (exp_pos _).le
        (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hν.le (sub_nonpos.mpr hx)))
        (by norm_num)) (by positivity))
  apply (abs_sub_le _ (∫ r in (0:ℝ)..t, flat ν T r) _).trans
  refine add_le_add h₁ ?_
  rw [flat_primitive hν h.time,PlacementProofs.exposure,← sub_div,abs_div,
    abs_of_pos hν,abs_sub_comm]
  let E := exp (ν*(t-T))
  let D := 1-exp (-ν*T)+E
  have he : exp (-ν*T) ≤ E := exp_le_exp.mpr (by nlinarith [ht.1])
  have hd : 1 ≤ D := by unfold D; linarith
  have hp : 0 < D := by linarith
  have hm : D ≤ 1+E := by unfold D;linarith [exp_pos (-ν*T)]
  change |log (1+E)-log D|/ν ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hp hm)),← log_div (hp.trans_le hm).ne' hp.ne']
  apply div_le_div_of_nonneg_right _ hν.le
  apply (log_le_sub_one_of_pos (div_pos (hp.trans_le hm) hp)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  have he' := mul_le_mul_of_nonneg_left hd (exp_pos (-ν*T)).le
  unfold D at *
  linarith

variable {X D U Z e q a : ℝ → ℝ} {σ J : ℝ}

private theorem prefix_identity (ht : 0 ≤ t) (htT : t ≤ T)
    (h : ForcedDeposit X D U Z e q a σ ν d T) :
    X t = ∫ r in (0:ℝ)..t, depositFactor σ (U t-U r)*(exp (-(ν*T))*exp (-(d*r))*Z r) +
      exp (-2*(U t-U r))*(e r+(U t-U r)*q r) := by
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) htT
  have hx := h.contX.mono sub
  have hd := h.contD.mono sub
  have hu := h.contU.mono sub
  have hz := h.contZ.mono sub
  have he := h.contE.mono sub
  have hq := h.contQ.mono sub
  have hi := Ioo_subset_Ioo (le_refl (0:ℝ)) htT
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (show ContinuousOn (depositRow U X D t) (Icc 0 t) by unfold depositRow; fun_prop)
    (fun r hr => depositRow_deriv (h.exposure r (hi hr)) (h.coordinate r (hi hr))
      (h.difference r (hi hr)) t)
    (ContinuousOn.intervalIntegrable_of_Icc ht (by unfold depositFactor; fun_prop))]
  simp [depositRow, h.zero.1, h.zero.2]

def earlyCost (ν J η : ℝ) := (1+2/ν)*J+(4+4/ν)*η/ν

/-- Prefix estimate retaining the original normalization at T. In particular
no factor growing exponentially with the final window length is introduced. -/
theorem bias_deposit_bound (hν : 0 < ν) (hd : 0 ≤ d) (ht : 0 < t) (htT : t ≤ T)
    (hη : 0 < η) (hσ : |σ| ≤ 1) (hJ : 0 ≤ J)
    (h : ForcedDeposit X D U Z e q a σ ν d T)
    (hu : ∀ r ∈ Icc 0 t, 0 ≤ U r ∧ U r ≤ U t ∧ U r ≤ exp (ν*(r-T))/ν)
    (hz : ∀ r ∈ Icc 0 t, |Z r-η| ≤ J*exp (ν*(r-T))) :
    |X t / meanMass ν d T - depositFactor σ (U t)*η| ≤
      earlyCost ν J η*(2/ν/T) + depositResidual (1/ν) t e q / meanMass ν d T +
      (T-t)/t*((1+2/ν)*η) := by
  let W := fun r => exp (-(d*r))
  let E := fun r => exp (ν*(r-T))
  let H := earlyCost ν J η
  let F := depositFactor σ (U t)*η
  let ε := exp (-(ν*T))
  let R := fun r => |e r| + (1/ν)*|q r|
  let Y := fun r => depositFactor σ (U t-U r)*(ε*W r*Z r) +
      exp (-2*(U t-U r))*(e r+(U t-U r)*q r)
  have hT := ht.trans_le htT
  have hW : Continuous W := by unfold W; fun_prop
  have hE : Continuous E := by unfold E; fun_prop
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) htT
  have he := h.contE.mono sub
  have hq := h.contQ.mono sub
  have hU := h.contU.mono sub
  have hZ := h.contZ.mono sub
  have hY : ContinuousOn Y (Icc 0 t) := by unfold Y depositFactor; fun_prop
  have hR : ContinuousOn R (Icc 0 t) := by unfold R; fun_prop
  have hε : 0 < ε := exp_pos _
  have hH : 0 ≤ H := by unfold H earlyCost; positivity
  have hm : 0 < meanMass ν d T := mul_pos hε (deposit_positive hd hT)
  have hb := hu t (right_mem_Icc.mpr ht.le)
  have hB : U t ≤ 1/ν := hb.2.2.trans (div_le_div_of_nonneg_right
    (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hν.le (sub_nonpos.mpr htT))) hν.le)
  have hy : X t - ε*depositLength d t * F = ∫ r in (0:ℝ)..t, Y r - (ε*F)*W r := by
    rw [intervalIntegral.integral_sub (hY.intervalIntegrable_of_Icc ht.le)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      prefix_identity ht.le htT h]
    rw [mul_right_comm ε]
    rfl
  have hi : |X t - ε*depositLength d t*F| ≤
      ∫ r in (0:ℝ)..t, ε*H*(W r*E r) + R r := by
    rw [hy, ← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le ht.le
    · filter_upwards with r hr
      have hx : r ∈ Icc 0 t := ⟨hr.1.le,hr.2⟩
      obtain ⟨hr0,hr1,hr2⟩ := hu r hx
      have hv := sub_nonneg.mpr hr1
      have hv' : U t-U r ≤ U t := sub_le_self _ hr0
      have hmode : |depositFactor σ (U t-U r)*Z r-F| ≤ H*E r := by
        rw [show depositFactor σ (U t-U r)*Z r-F =
          depositFactor σ (U t-U r)*(Z r-η)+(depositFactor σ (U t-U r)-depositFactor σ (U t))*η
          by unfold F;ring]
        apply (abs_add_le _ _).trans
        rw [abs_mul,abs_mul (_ - _),abs_of_pos hη]
        have h₁ := mul_le_mul (depositFactor_bound hσ hv (hv'.trans hB)) (hz r hx)
          (abs_nonneg _) (by positivity)
        have h₂ := depositFactor_lipschitz hσ hv hv' hB
        rw [sub_sub_cancel] at h₂
        have h₃ := h₂.trans (mul_le_mul_of_nonneg_left hr2 (by positivity))
        exact (add_le_add h₁ (mul_le_mul_of_nonneg_right h₃ hη.le)).trans_eq
          (by unfold H earlyCost E;ring)
      rw [Real.norm_eq_abs]
      change |Y r - (ε*F)*W r| ≤ _
      rw [show Y r - (ε*F)*W r =
        ε * W r * (depositFactor σ (U t-U r)*Z r-F) +
          exp (-2*(U t-U r))*(e r + (U t-U r)*q r) by unfold Y;ring]
      apply (abs_add_le _ _).trans
      apply add_le_add
      · rw [abs_mul,abs_of_nonneg (mul_nonneg hε.le (exp_pos _).le)]
        exact (mul_le_mul_of_nonneg_left hmode (mul_nonneg hε.le (exp_pos _).le)).trans_eq
          (by ring)
      · rw [abs_mul, abs_of_pos (exp_pos _)]
        apply (mul_le_of_le_one_left (abs_nonneg _)
          (exp_le_one_iff.mpr (by linarith : -2*(U t-U r) ≤ 0))).trans
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_of_nonneg hv]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hv'.trans hB) (abs_nonneg _))
    · exact ContinuousOn.intervalIntegrable_of_Icc ht.le (by fun_prop)
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (hR.intervalIntegrable_of_Icc ht.le),intervalIntegral.integral_const_mul] at hi
  have hearly : (∫ r in (0:ℝ)..t, W r*E r) ≤ (2/ν/T)*depositLength d T :=
    (intervalIntegral.integral_mono_interval le_rfl ht.le htT
      (Eventually.of_forall fun r => mul_nonneg (exp_pos _).le (exp_pos _).le)
      (Continuous.intervalIntegrable (by fun_prop) _ _)).trans
      (early_injection hd hT hν)
  rw [show X t / meanMass ν d T - depositFactor σ (U t)*η =
    (X t - ε*depositLength d t*F)/meanMass ν d T +
      (depositLength d t/depositLength d T-1)*F by
        have hp := deposit_positive hd hT
        change X t / (ε*depositLength d T) - F = _ / (ε*depositLength d T) + _
        field_simp
        ring]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_div,abs_of_pos hm,div_le_iff₀ hm,add_mul,div_mul_cancel₀ _ hm.ne']
    exact hi.trans (add_le_add ((mul_le_mul_of_nonneg_left hearly
      (mul_nonneg hε.le hH)).trans_eq (by unfold meanMass H ε;ring)) le_rfl)
  · rw [abs_mul]
    apply mul_le_mul (omitted_length hd ht htT) _ (abs_nonneg _) (by
      exact div_nonneg (sub_nonneg.mpr htT) ht.le)
    unfold F
    rw [abs_mul,abs_of_pos hη]
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right
      (depositFactor_bound hσ hb.1 hB) hη.le

/-- First-order mean profile with a quantitative error. The residual term
requires the integrated forcing error, not a profile bound on the mean. -/
theorem BiasRun.mean_profile (h : BiasRun m P c ψ ν T k η B L)
    (hd : 0 ≤ d) (ht : 0 < t) (htT : t ≤ T) (hσ : |σ| ≤ 1)
    (hX : ForcedDeposit X D U (fun r => scaleMode ν T k r * moment m ψ (c r))
      e q a σ ν d T)
    (hU : U t = ∫ r in (0:ℝ)..t, average m (c r))
    (hu : ∀ r ∈ Icc 0 t, 0 ≤ U r ∧ U r ≤ U t ∧ U r ≤ exp (ν*(r-T))/ν) :
    |X t / meanMass ν d T / η - depositFactor σ (exposure ν (t-T))| ≤
      (earlyCost ν (biasCost B L*η^2 + 2*η) η*(2/ν/T) +
       depositResidual (1/ν) t e q / meanMass ν d T +
       (T-t)/t*((1+2/ν)*η))/η +
       (4+4*(1/ν))*(4*B^2*η^2/ν+exp (-ν*T)/ν) := by
  have hν := h.nu
  have hη := h.bias
  have hB := zero_lt_one.trans_le h.large
  have hJ : 0 ≤ biasCost B L*η^2 + 2*η := by unfold biasCost; positivity
  have H := bias_deposit_bound hν hd ht htT hη hσ hJ hX hu
    (fun r hr => h.early ⟨hr.1,hr.2.trans htT⟩)
  apply (abs_sub_le _ (depositFactor σ (U t)) _).trans
  apply add_le_add
  · rw [div_sub' hη.ne', abs_div,abs_of_pos hη,mul_comm η]
    exact div_le_div_of_nonneg_right H hη.le
  · have hh := h.exposure_error (t := t) ⟨ht.le,htT⟩
    rw [← hU] at hh
    have hp := hu t (right_mem_Icc.mpr ht.le)
    have hexp : exp (ν*(t-T)) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hν.le (sub_nonpos.mpr htT))
    have hb := hp.2.2.trans (div_le_div_of_nonneg_right hexp hν.le)
    have hb' : exposure ν (t-T) ≤ 1/ν := by
      apply div_le_div_of_nonneg_right _ hν.le
      linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+exp (ν*(t-T)))]
    rcases le_total (U t) (exposure ν (t-T)) with hu'|hu'
    · refine (depositFactor_lipschitz hσ hp.1 hu' hb').trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hh).1]) (by positivity)
    · rw [abs_sub_comm]
      refine (depositFactor_lipschitz hσ (exposure_pos hν _).le hu' hb).trans ?_
      exact mul_le_mul_of_nonneg_left (abs_le.mp hh).2 (by positivity)

/-- Absorbing the linear feedback in the mean budget and reinserting the
result gives one additional power of the bias in the forcing residual. -/
theorem bias_absorption {M A J I H K N R err : ℝ}
    (hM : 0 ≤ M) (hm : M ≤ A + err)
    (he : err ≤ K * (N * J + M * (N*B*I + H)))
    (hη : 0 < η) (hR : 0 ≤ R) (hC : 0 ≤ L)
    (ha : A ≤ L*η*R) (hj : K*N*J ≤ L*η^2*R)
    (hs : K*(N*B*I+H) ≤ L*η) (hsmall : L*η ≤ 1/2) (hb : η ≤ 1) :
    M ≤ 4*L*η*R ∧ err ≤ (L + 4*L^2)*η^2*R := by
  have hm' := mean_absorption hM hm he (hs.trans hsmall)
  have hw : η^2 ≤ η := by nlinarith
  have hle : M ≤ 4*L*η*R := by
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC) hR]
  refine ⟨hle,?_⟩
  linarith only [he,hj,mul_le_mul_of_nonneg_left hs hM,
    mul_le_mul_of_nonneg_right hle (mul_nonneg hC hη.le)]

/-- The integrated projected residual is cubic in η on the return scale.
The hypotheses retain the separate mean, fluctuation and quadratic costs. -/
theorem bias_readout {G g V : ℝ → ℝ} {x D₀ M K δ R N : ℝ}
    (ht : 0 ≤ T) (hG : ContinuousOn G (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hv : ContinuousOn V (Icc 0 T))
    (hη : 0 < η) (_hR : 0 ≤ R) (hN : 0 ≤ N) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hD : 0 ≤ D₀) (hd : D₀ ≤ N*η^2*R)
    (hi : (∫ r in (0:ℝ)..T, G r) ≤ N*η)
    (hb : M^2 * returnHistory x G T ≤ N*η^3*R)
    (hj : (∫ r in (0:ℝ)..T, g r * V r) ≤ N*η) :
    (∫ r in (0:ℝ)..T, readoutCost x D₀ M K δ G g V r) ≤
      K*(6*N^2+4*δ*(N+2*N^2))*η^3*R := by
  rw [readoutCost_integral ht hG hg hv]
  calc
    _ ≤ K * (6*(N*η^2*R)*(N*η) + 4*δ*(N*η^3*R+2*(N*η^2*R)*(N*η))) := by
      have hi' := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 6*D₀)
      have hj' := mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 2*D₀)
      exact mul_le_mul_of_nonneg_left (add_le_add
        (hi'.trans (by gcongr))
        (mul_le_mul_of_nonneg_left (add_le_add hb (hj'.trans (by gcongr))) (by positivity))) hK
    _ = _ := by ring



/-- A small bias contributes a factor η to the nonconstant part of c. -/
theorem BiasRun.fluctuation (h : BiasRun m P c ψ ν T k η B L) (ht : t ∈ Icc 0 T) :
    ‖removeMean m (c t)‖ ≤ 4*B*η*exp (ν*(t-T)) := by
  have hη := h.bias
  have hB := zero_lt_one.trans_le h.large
  have hh := (bias_shape h.heat h.nu h.time h.rate zero_le_one h.norm (by positivity)
    (by rw [abs_of_pos hη]; exact h.small) ht).1
  have hz : removeMean m (flat ν T t • (1:C(Ω,ℝ))) = 0 := by
    simp [removeMean,moment_one]
  have he := (removeMean_bound m _).trans (mul_le_mul_of_nonneg_left hh (by norm_num))
  rw [map_sub,hz,sub_zero,abs_of_pos hη] at he
  exact he.trans_eq (by ring)

theorem bias_mass {G : ℝ → ℝ} {N : ℝ} (hν : 0 < ν) (ht : 0 ≤ T)
    (hη : 0 ≤ η) (hN : 0 ≤ N) (hc : ContinuousOn G (Icc 0 T))
    (hb : ∀ r ∈ Icc 0 T, G r ≤ N*η*exp (ν*(r-T))) :
    (∫ r in (0:ℝ)..T, G r) ≤ (N/ν)*η := by
  have hd (r : ℝ) : HasDerivAt (fun s => (N/ν*η)*exp (ν*(s-T)))
      (N*η*exp (ν*(r-T))) r := by
    convert ((((hasDerivAt_id' r).sub_const T).const_mul ν).exp.const_mul (N/ν*η)) using 1
    field_simp
  apply (intervalIntegral.integral_mono_on ht (hc.intervalIntegrable_of_Icc ht)
    (Continuous.intervalIntegrable (by fun_prop) _ _) hb).trans
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [sub_self,mul_zero,exp_zero,mul_one]
  exact sub_le_self _ (by positivity)

/-- Multiplying the mean bound by the integrated fluctuation supplies a
second bias factor. Applying that bound to the quadratic mean yields three. -/
theorem bias_history {G : ℝ → ℝ} {x M N : ℝ}
    (hν : 0 < ν) (hx : ν ≤ x) (ht : 0 < T) (hk : 0 < k) (hl : k*T ≤ L)
    (hη : 0 < η) (hN : 0 ≤ N) (hc : ContinuousOn G (Icc 0 T))
    (hp : ∀ r ∈ Icc 0 T, 0 ≤ G r) (hi : (∫ r in (0:ℝ)..T, G r) ≤ N*η)
    (hm : 0 ≤ M) (hM : M ≤ N*η*meanMass ν (x-ν+k) T)
    (hsmall : meanMass ν (x-ν+k) T ≤ 1) :
    M * returnHistory x G T ≤ N^2*exp L*η^2*returnScale (x-ν) T k ∧
    M^2 * returnHistory x G T ≤ N^3*exp L*η^3*returnScale (x-ν) T k := by
  have hf : returnHistory x G T ≤ exp (x*T)*(N*η) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (exp_pos (x*T)).le)
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht.le
      (((show ContinuousOn (fun r => exp (x*r)) (Icc 0 T) by fun_prop).mul hc
        ).intervalIntegrable_of_Icc ht.le)
      ((continuousOn_const.mul hc).intervalIntegrable_of_Icc ht.le)
      (fun r hr => mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 (hν.le.trans hx))) (hp r hr))
  have hu : exp (x*T) ≤ exp L*exp ((x-k)*T) := by
    rw [← exp_add,exp_le_exp]
    linarith
  have he := hf.trans (mul_le_mul_of_nonneg_right hu (by positivity))
  have hF : 0 ≤ returnHistory x G T := intervalIntegral.integral_nonneg ht.le
    (fun r hr => mul_nonneg (exp_pos _).le (hp r hr))
  have h₁ : M*returnHistory x G T ≤ N^2*exp L*η^2*returnScale (x-ν) T k := by
    apply (mul_le_mul hM he hF (hm.trans hM)).trans_eq
    rw [← depositLength_scale hx hk T]
    unfold meanMass
    ring
  refine ⟨h₁,?_⟩
  rw [pow_two M,mul_assoc]
  exact (mul_le_mul (hM.trans (mul_le_of_le_one_right (by positivity) hsmall))
    h₁ (mul_nonneg hm hF) (by positivity)).trans_eq (by ring)

end PlacementProofs
end

