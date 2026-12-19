module
public import Placement.MeanLimit

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.After

/-- The unforced part has an observation time that tends to infinity.
Use the exponential bound on the reversed histories only up to that time. -/
theorem shifted_direct {ν d s B : ℝ} (hsB : s ≤ B) {T : ℕ → ℝ} {A p q : ℕ → ℝ → ℝ}
    (hν : 0 < ν) (hd : 0 ≤ d) (ht : ∀ i, 0 ≤ T i) (hT : Tendsto T atTop atTop)
    (ha : ∀ i, Continuous (A i))
    (hb : ∀ i t, t ∈ Icc 0 (T i) → A i t ∈ Icc 0 (exp (ν*B)*exp (-ν*t)))
    (hl : ∀ t > 0, Tendsto (fun i => A i t) atTop (𝓝 (gate ν (s-t))))
    (h : ∀ i, Adjoint (A i) (p i) (q i) d) :
    Tendsto (fun i => p i (T i)) atTop (𝓝 (reference hν hd s).1) := by
  obtain ⟨P,Q,H⟩ := adjoint_exists ν s hd
  let E := fun i t => |A i t - gate ν (s-t)|
  have hc (i) : Continuous (E i) := by
    unfold E gate
    fun_prop (disch := intros; positivity)
  let F := fun i => (Ioc 0 (T i)).indicator (E i)
  have hi : Tendsto (fun i => ∫ t in (0:ℝ)..T i, E i t) atTop (𝓝 0) := by
    have hx (i) : (∫ t in (0:ℝ)..T i, E i t) = ∫ t in Ioi (0:ℝ), F i t := by
      rw [intervalIntegral.integral_of_le (ht i)]
      unfold F
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (show Ioc 0 (T i) ⊆ Ioi 0 from fun _ ht' => ht'.1)]
    simp_rw [hx]
    conv_rhs => rw [show (0:ℝ) = ∫ _ in Ioi (0:ℝ), (0:ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun t => exp (ν*B)*exp (-ν*t))
      (fun i => ((hc i).measurable.indicator measurableSet_Ioc).aestronglyMeasurable)
      ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hν) 0).const_mul (exp (ν*B))) ?_ ?_
    · intro i
      filter_upwards with t
      by_cases hs : t ∈ Ioc 0 (T i)
      · have hg : gate ν (s-t) ≤ exp (ν*B)*exp (-ν*t) := by
          unfold gate
          apply (one_div_le_one_div_of_le (exp_pos (-ν*(s-t)))
            (le_add_of_nonneg_left zero_le_one)).trans
          rw [one_div,← exp_neg,← exp_add]
          exact exp_le_exp.mpr (by nlinarith)
        have hu := hb i t ⟨hs.1.le,hs.2⟩
        simp only [F,indicator_of_mem hs,E,Real.norm_eq_abs,abs_abs]
        exact abs_sub_le_iff.mpr ⟨by linarith [hu.2,(gate_bounds ν (s-t)).1],
          by linarith [hu.1]⟩
      · simpa [F,hs] using (mul_pos (exp_pos (ν*B)) (exp_pos (-ν*t))).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
      have hlim : Tendsto (fun i => E i t) atTop (𝓝 0) := by
        simpa [E] using ((hl t ht').sub_const (gate ν (s-t))).abs
      refine hlim.congr' ?_
      filter_upwards [hT.eventually (eventually_ge_atTop t)] with i hi'
      exact (indicator_of_mem (show t ∈ Ioc 0 (T i) from ⟨ht',hi'⟩) (E i)).symm
  have hs : Tendsto (fun i => (p i (T i),q i (T i)) - (P (T i),Q (T i))) atTop (𝓝 0) := by
    have hi' := hi.const_mul 4
    rw [mul_zero] at hi'
    refine squeeze_zero_norm (fun i => ?_) hi'
    rw [← dist_eq_norm]
    apply (dist_le_amplitude _ _).trans
    have hm := history_stability (ht i) hd (fun t ht' => (hb i t ht').1)
      (fun t _ => (gate_bounds ν (s-t)).1.le) (hc i)
      (f := fun r => (p i r,q i r)) (k := fun r => (P r,Q r))
      (fun t ht' => ((h i).2.2.1 t ht'.1).prodMk ((h i).2.2.2 t ht'.1))
      (fun t ht' => (H.2.2.1 t ht'.1).prodMk (H.2.2.2 t ht'.1))
      (by norm_num) reaction_bound (by simp [amplitude,H.1,H.2.1])
    simpa [E,(h i).1,(h i).2.1,H.1,H.2.1,show amplitude 0 = 0 by simp [amplitude]] using hm
  have hP : Tendsto (fun i => P (T i)) atTop (𝓝 (reference hν hd s).1) := by
    have hn : Tendsto (fun i => s - T i) atTop atBot := by
      refine tendsto_atBot.2 fun z => ?_
      filter_upwards [hT.eventually (eventually_ge_atTop (s-z))] with i hi
      linarith
    refine ((continuous_fst.tendsto _).comp ((trajectory_limit hν hd s).comp hn)).congr' (Eventually.of_forall fun i => ?_)
    simpa [trajectory, Function.comp_def] using
      adjoint_pairing (ht i) H (propagate_solves ν (s-T i) hd (1,0))
  simpa [Function.comp_def] using ((continuous_fst.tendsto _).comp hs).add hP

variable {ν T t S s d x b C : ℝ} {n : ℕ}

/-- Raising the cap prefactor is enough to use all the original uniform
integral bounds at a shifted horizon. The physical center stays T. -/
theorem cap_enlargement (n : ℕ) (hC : 0 ≤ C) (hν : 0 < ν) (hb : 0 < b)
    (hs : s ≤ S) (t T : ℝ) :
    heatCap n C ν T b t ≤ heatCap n (C * exp (ν*S)) ν (T+s) b t := by
  unfold heatCap
  split
  · next ht =>
    refine min_le_min le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [mul_assoc C, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hC
  · exact le_rfl

theorem shifted_cap_mass {time rate : ℕ → ℝ}
    (hn : 0 < n) (hC : 0 ≤ C) (hν : 0 < ν) (hS : 0 ≤ S)
    (hb : ∀ i, 0 < rate i) (hT : Tendsto time atTop atTop)
    (hξ : Tendsto (fun i => rate i*time i) atTop atTop) :
    let A := C * exp (ν*S)
    ∀ᶠ i in atTop, ∀ s ∈ Icc 0 S,
      (∫ t in (0:ℝ)..time i+s, heatCap n C ν (time i) (rate i) t +
        heatExposure n C ν (time i) (rate i) t) ≤
        2 + A * (1+(1/2:ℝ)^(-(n:ℝ)/2)) * (1/ν+(1/ν)/ν) := by
  intro A
  have ha : 0 ≤ A := by unfold A; positivity
  have hξ' : Tendsto (fun i => rate i*(time i+S)) atTop atTop :=
    tendsto_atTop_mono (fun i => mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hS) (hb i).le) hξ
  filter_upwards [hT.eventually (eventually_ge_atTop 0),
    heatCap_exposure_bounded hn ha hν hb (hT.atTop_add (tendsto_const_nhds (x := S))) hξ']
    with i ht hi
  intro s hs
  have he (z : ℝ) (hz : 0 ≤ z) : 0 ≤ heatExposure n A ν (time i+S) (rate i) z :=
    intervalIntegral.integral_nonneg hz
      (fun r _ => (heatCap_range n ha ν _ (hb i).le r).1)
  have hj (D y z : ℝ) (hD : 0 ≤ D) := (heatCap_integrable n hD ν y (hb i).le 0 z).add
    (heatExposure_integrable n hD ν y (hb i).le 0 z)
  have ht' := add_nonneg ht hs.1
  refine le_trans (b := ∫ t in (0:ℝ)..time i+s, heatCap n A ν (time i+S) (rate i) t +
    heatExposure n A ν (time i+S) (rate i) t) ?_ (le_trans ?_ hi.2)
  · refine intervalIntegral.integral_mono_on ht' (hj C (time i) _ hC) (hj A (time i+S) _ ha) ?_
    intro r hr
    exact add_le_add (cap_enlargement n hC hν (hb i) le_rfl r _)
      (intervalIntegral.integral_mono_on hr.1 (heatCap_integrable n hC ν _ (hb i).le _ _)
        (heatCap_integrable n ha ν _ (hb i).le _ _)
        (fun u _ => cap_enlargement n hC hν (hb i) le_rfl u _))
  · exact intervalIntegral.integral_mono_interval le_rfl ht' (by linarith [hs.2])
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          exact add_nonneg (heatCap_range n ha ν _ (hb i).le r).1 (he r hr.1.le))
      (hj A (time i+S) _ ha)

theorem added_injection (hd : 0 ≤ d) (hT : 0 < T) (hs : 0 ≤ s) :
    (depositLength d (T+s)-depositLength d T) / depositLength d T ∈ Icc 0 (s/T) := by
  have hp := deposit_positive hd hT
  have he : depositLength d (T+s)-depositLength d T =
      ∫ r in T..T+s, exp (-(d*r)) := by
    unfold depositLength
    rw [← intervalIntegral.integral_add_adjacent_intervals (Continuous.intervalIntegrable
      (by fun_prop) 0 T) (Continuous.intervalIntegrable (by fun_prop) T (T+s)),add_sub_cancel_left]
  rw [he]
  have h := le_add_of_nonneg_right hs (a := T)
  refine ⟨div_nonneg (intervalIntegral.integral_nonneg h (fun _ _ => (exp_pos _).le)) hp.le,?_⟩
  have ht := intervalIntegral.integral_mono_on (μ := volume) h
    (Continuous.intervalIntegrable (u := fun r => exp (-(d*r))) (by fun_prop) _ _)
    (intervalIntegrable_const (c := exp (-(d*T))))
    (fun r hr => exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hr.1 hd)))
  rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left] at ht
  rw [div_le_div_iff₀ hp hT]
  apply (mul_le_mul_of_nonneg_right ht hT.le).trans
  rw [mul_assoc,mul_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (deposit_weight hd (right_mem_Icc.mpr hT.le)) hs

theorem shifted_feedback {u v p q z : ℝ → ℝ}
    (hν : ν ≤ x) (hk : 0 < b) (hT : 0 < T) (hs : 0 ≤ T+s) :
    (∫ t in (0:ℝ)..T+s, feedback x (T+s) z p q u v t) =
      returnScale (x-ν) T b * exp ((x-b)*s) * finiteReturn x b (T+s)
        (fun r => exp (b*(T+s-r))*z (T+s-r)) p q
        (fun r => (u (T+s-r)/meanMass ν (x-ν+b) T, v (T+s-r)/meanMass ν (x-ν+b) T)) := by
  have hm : 0 < meanMass ν (x-ν+b) T := mul_pos (exp_pos _)
    (deposit_positive (add_nonneg (sub_nonneg.mpr hν) hk.le) hT)
  have hrev := intervalIntegral.integral_comp_sub_left (a := 0) (b := T+s)
    (feedback x (T+s) z p q u v) (T+s)
  rw [sub_self,sub_zero] at hrev
  rw [← hrev, finiteReturn,← intervalIntegral.integral_of_le hs,
    ← intervalIntegral.integral_const_mul, ← depositLength_scale hν hk T]
  apply intervalIntegral.integral_congr
  intro r _
  change feedback _ _ _ _ _ _ _ _ = meanMass ν (x-ν+b) T * exp ((x-b)*T) * exp ((x-b)*s) * _
  have he : exp (x*(T+s-r)) = exp ((x-b)*T)*exp ((x-b)*s)*exp (-(x-b)*r)*exp (b*(T+s-r)) := by
    rw [← exp_add,← exp_add,← exp_add]
    congr 1
    ring
  simp only [feedback,returnTerm,reaction,sub_sub_cancel,he]
  field_simp


def multiplier (x b s R : ℝ) := R*exp ((x-b)*s)/(1+R)

theorem return_linear (x b T w : ℝ) (Z p q : ℝ → ℝ) (M : ℝ → ℝ × ℝ) :
    finiteReturn x b T Z p q (fun r => w • M r) = w*finiteReturn x b T Z p q M := by
  unfold finiteReturn
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  simp only [returnTerm,reaction, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Replacing a varying centered shift by its limit does not require the
diffusion rates to converge. Only continuity at fixed shift in the rate
variable is needed, since the row limit already evaluates at that shift. -/
theorem coefficient_limit {shift rate f R : ℕ → ℝ}
    (hν : 0 < ν) (hd : 0 ≤ d) (hs : Tendsto shift atTop (𝓝 s))
    (hR : ∀ i, 0 ≤ R i) (hf : ∀ i, |f i| ≤ C)
    (hk : ∀ i, rate i ∈ Icc 0 (x-ν/2)) :
    Tendsto (fun i => (multiplier x (rate i) (shift i) (R i) -
      multiplier x (rate i) s (R i)) * (f i)^2 * forwardKernel ν s x (rate i) hd)
      atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  have hb (i : ℕ) : R i/(1+R i) * (f i)^2 ∈ Icc 0 (C^2) := by
    have hr := hR i
    refine ⟨by positivity,(mul_le_of_le_one_left (sq_nonneg _)
      (div_le_one_of_le₀ (by linarith) (by positivity))).trans ?_⟩
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf i) _
  have hcompact : IsCompact ((Icc 0 (x-ν/2)) ×ˢ (Icc (0:ℝ) (C^2))) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨k,w⟩, hkw, j, hj, hlim⟩ := hcompact.tendsto_subseq
    (x := fun i => (rate (φ i),R (φ i)/(1+R (φ i))*(f (φ i))^2))
    (fun i => ⟨hk _,hb _⟩)
  refine ⟨j,?_⟩
  have hkb : k < x := by linarith [show k ≤ x-ν/2 from hkw.1.2]
  have hr := hlim.fst_nhds
  have h1 := (continuous_exp.tendsto _).comp
    ((hr.const_sub x).mul (hs.comp (hφ.comp hj.tendsto_atTop)))
  have h2 := (continuous_exp.tendsto _).comp ((hr.const_sub x).mul_const s)
  have h3 := ((h1.sub h2).mul hlim.snd_nhds).mul
    ((forwardKernel_continuousAt s hν hd hkb).tendsto.comp hr)
  simp only [sub_self, zero_mul] at h3
  refine h3.congr fun i => ?_
  simp only [Function.comp_apply,multiplier]
  ring

/-- Positive or negative convergent shifts. The hypotheses are the reversed
scalar histories and the normalized remainder from projection. M is the mean
divided by the original, unshifted injection mass. Only the weighted version
of its limit is required, so sequences with vanishing return are included. -/
theorem moving_readout {time shift rate f R U : ℕ → ℝ}
    {Z p q A : ℕ → ℝ → ℝ} {M : ℕ → ℝ → ℝ × ℝ}
    (hν : 0 < ν) (hd : 0 ≤ d) (hS : s ≤ S) (hs : Tendsto shift atTop (𝓝 s))
    (hT : Tendsto time atTop atTop) (ht : ∀ i, 0 ≤ time i+shift i)
    (hR : ∀ i, 0 ≤ R i) (hk : ∀ i, rate i ∈ Icc 0 (x-ν/2))
    (ha : ∀ i, Continuous (A i)) (hab : ∀ i t, 0 ≤ t → A i t ∈ Icc 0 1)
    (he : ∀ i r, r ∈ Icc 0 (time i+shift i) → A i r ∈ Icc 0 (exp (ν*S)*exp (-ν*r)))
    (hl : ∀ r > 0, Tendsto (fun i => A i r) atTop (𝓝 (gate ν (s-r))))
    (h : ∀ i, Adjoint (A i) (p i) (q i) d)
    (hf : ∀ i, |f i| ≤ C ∧ |multiplier x (rate i) (shift i) (R i)*f i| ≤ C)
    (hc : ∀ i, ContinuousOn (Z i) (Ioc 0 (time i+shift i)) ∧
      ContinuousOn (M i) (Ioc 0 (time i+shift i)))
    (hB : ∀ i r, r ∈ Ioc 0 (time i+shift i) → |Z i r| ≤ C ∧
      amplitude (multiplier x (rate i) (shift i) (R i) • M i r) ≤ C)
    (hz : ∀ r > 0, Tendsto (fun i =>
      Z i r - f i*(gate ν (s-r)*(1-gate ν (s-r)))) atTop (𝓝 0))
    (hm : ∀ r > 0, Tendsto (fun i =>
      multiplier x (rate i) (shift i) (R i) • M i r -
      (multiplier x (rate i) (shift i) (R i)*f i) • reactionFlow (exposure ν (s-r)) (reaction (1,0)))
      atTop (𝓝 0))
    (herr : Tendsto (fun i => (U i-p i (time i+shift i) -
      R i*exp ((x-rate i)*shift i) * finiteReturn x (rate i) (time i+shift i)
        (Z i) (p i) (q i) (M i))/(1+R i)) atTop (𝓝 0)) :
    Tendsto (fun i => (U i - (reference hν hd s).1 -
      exp ((x-rate i)*s)*forwardKernel ν s x (rate i) hd * f i ^ 2 * R i)/(1+R i))
      atTop (𝓝 0) := by
  let w := fun i => multiplier x (rate i) (shift i) (R i)
  let T := fun i => time i + shift i
  have hg : Tendsto T atTop atTop := hT.atTop_add hs
  have hp := shifted_direct hS hν hd ht hg ha he hl h
  have hf' := return_limit (x := x) (C := C) (f := f) (g := fun i => w i * f i)
    (M := fun i r => w i • M i r) hν hd (half_pos hν) hg hk hf ha hab hl h
    (fun i => ⟨(hc i).1, (continuousOn_const (c := w i)).smul (hc i).2⟩) hB hz hm
  have hδ := coefficient_limit hν hd hs hR (fun i => (hf i).1) hk
  have hp' : Tendsto (fun i => (p i (T i)-(reference hν hd s).1)/(1+R i)) atTop (𝓝 0) := by
    have h' := (hp.sub_const (reference hν hd s).1).abs
    rw [sub_self,abs_zero] at h'
    refine squeeze_zero_norm (fun i => ?_) h'
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (hR i))]
    exact div_le_self (abs_nonneg _) (le_add_of_nonneg_right (hR i))
  have hj := ((herr.add hp').add hf').add hδ
  simp only [zero_add] at hj
  refine hj.congr fun i => ?_
  rw [return_linear]
  unfold T w multiplier
  ring


theorem cap_shift (n : ℕ) (C ν T S b t : ℝ) :
    heatCap n (C*exp (ν*S)) ν (T+S) b t = heatCap n C ν T b t := by
  unfold heatCap
  rw [mul_assoc C, ← exp_add,show ν*S+ν*(t-(T+S)) = ν*(t-T) by ring]

theorem decay_shift (n : ℕ) (C ν T S b : ℝ) :
    heatDecay n (C*exp (ν*S)) ν (T+S) b = heatDecay n C ν T b := by
  funext t
  rw [heatDecay,heatDecay,cap_shift]

theorem shifted_decay_zero {time rate weight : ℕ → ℝ}
    (hn : 0 < n) (hC : 0 ≤ C) (hν : 0 < ν) (hS : 0 ≤ S)
    (hb : ∀ i, 0 < rate i) (ha : ∀ i, 0 ≤ weight i)
    (hT : Tendsto time atTop atTop)
    (hξ : Tendsto (fun i => rate i*time i) atTop atTop)
    (hα : Tendsto (fun i => weight i*time i) atTop atTop) :
    Tendsto (fun i => ∫ r in (0:ℝ)..time i+S, heatCap n C ν (time i) (rate i) r *
      exp (-(weight i*r))) atTop (𝓝 0) := by
  have h := heatWeighted_zero hn (mul_nonneg hC (exp_pos (ν*S)).le) hν hb ha
    (hT.atTop_add (tendsto_const_nhds (x := S)))
    (tendsto_atTop_mono (fun i => mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hS) (hb i).le) hξ)
    (tendsto_atTop_mono (fun i => mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hS) (ha i)) hα)
  simpa only [cap_shift] using h

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The mean-zero equation continues past activation with the original
normalization z=χ/E. The majorant cost grows only by a fixed shift factor. -/
theorem extended_fluctuation {z q : ℝ → X} {P : ℝ → X → X} {L : ℝ → ℝ} {B M : ℝ}
    (hC : 1 ≤ C) (hν : 0 < ν) (hb : 0 < b) (hM : 0 ≤ M) (hS : 0 ≤ S)
    (hB : (∫ r in (0:ℝ)..T+S, heatCap n C ν T b r) ≤ B)
    (hz : ContinuousOn z (Icc (1/b) (T+S)))
    (hP : ∀ s, 0 ≤ s → ∀ v, ‖P s v‖ ≤ M * exp (-s) * ‖v‖)
    (hq : ∀ r ∈ Icc (1/b) (T+S), ‖q r‖ ≤ 4*ν * heatCap n C ν T b r * ‖z r‖)
    (hmild : ∀ x ∈ Icc (1/b) (T+S),
      z x = P (b*(x-1/b)) (z (1/b)) - ∫ r in (1/b)..x, P (b*(x-r)) (q r))
    (hs : ∀ r ∈ Icc 0 (T+S), exp (ν*(r-T)) * ‖z r‖ ≤ 2 * heatCap n C ν T b r)
    (hL : ∀ r ∈ Icc 0 (T+S), L r ≤ 2 * exp (ν*(r-T)) ∧ L r ≤ exp (ν*(r-T)) * ‖z r‖)
    (ht : t ∈ Icc 0 (T+S)) :
    let K := exp (ν*S) * fluctuationCost (C*exp (ν*S)) ν M B
    exp (ν*(t-T)) * ‖z t‖ ≤ K * heatDecay n C ν T b t ∧
    L t ≤ K * (exp (ν*(t-T))*exp (-(b*t))) := by
  intro K
  have h1 := one_le_exp_iff.mpr (mul_nonneg hν.le hS)
  have hc := one_le_mul_of_one_le_of_one_le hC h1
  have hE (r : ℝ) : exp (ν*(r-(T+S))) * exp (ν*S) = exp (ν*(r-T)) := by
    rw [← exp_add]; congr 1; ring
  have he := fluctuation_bounds (L := fun r => L r / exp (ν*S)) hc hν hb hM
    (T := T+S) (n := n) (B := B) (by simp_rw [cap_shift]; exact hB) hz hP
    (by simp_rw [cap_shift]; exact hq) hmild
    (fun r hr => by
      rw [cap_shift]
      exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith :
        ν*(r-(T+S)) ≤ ν*(r-T))) (norm_nonneg _)).trans (hs r hr))
    (fun r hr => by
      constructor
      · rw [div_le_iff₀ (exp_pos _),mul_assoc,hE]; exact (hL r hr).1
      · rw [div_le_iff₀ (exp_pos _),mul_right_comm,hE]; exact (hL r hr).2) ht
  rw [decay_shift] at he
  constructor
  · have hi := mul_le_mul_of_nonneg_left he.1 (exp_pos (ν*S)).le
    rw [← mul_assoc,mul_comm (exp (ν*S)),hE,← mul_assoc] at hi
    exact hi
  · have hi := (div_le_iff₀ (exp_pos _)).mp he.2
    rw [mul_comm _ (exp (ν*S)), ← mul_assoc] at hi
    apply hi.trans
    have hC' := zero_le_one.trans hc
    have hk : 0 ≤ K := by unfold K fluctuationCost; positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (by nlinarith : ν*(t-(T+S)) ≤ ν*(t-T))) (exp_pos _).le) hk

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {D P : ℝ}

/-- Data for the two scalar tests. The spatial bounds are the conclusions
of the fluctuation estimate. The tested evolution holds only at positive times. -/
structure WindowCatalyst (μ : Measure Ω) (n : ℕ) (C ν D P T k a S : ℝ)
    (c z : ℝ → ℝ) (χ : ℝ → Ω → ℝ) (ψ : Ω → ℝ) : Prop where
  meanCont : ContinuousOn c (Icc 0 (T+S))
  modeCont : ContinuousOn z (Icc 0 (T+S))
  meanNonneg : ∀ r ∈ Ioo 0 (T+S), 0 ≤ c r
  initialMean : c 0 = exp (-ν*T)
  initialMode : z 0 = exp (-ν*T)*a
  meanRate : ∀ r ∈ Ioo 0 (T+S), HasDerivAt c (ν*(c r*(1-c r) - (∫ x, χ r x ^ 2 ∂μ))) r
  modeRate : ∀ r ∈ Ioo 0 (T+S), HasDerivAt z ((ν-k-2*ν*c r)*z r -
      ν*(∫ x, χ r x ^ 2 * ψ x ∂μ)) r
  testMeas : AEStronglyMeasurable ψ μ
  testBound : ∀ᵐ x ∂μ, |ψ x| ≤ P
  integrable : ∀ r ∈ Ioo 0 (T+S), Integrable (χ r) μ
  peak : ∀ r ∈ Ioo 0 (T+S), ∀ᵐ x ∂μ, |χ r x| ≤ D * heatDecay n C ν T k r
  mass : ∀ r ∈ Ioo 0 (T+S), ∫ x, |χ r x| ∂μ ≤ D * exp (ν*(r-T)) * exp (-(k*r))


theorem window_loss {k a : ℝ} {c z : ℝ → ℝ} {χ : ℝ → Ω → ℝ} {ψ : Ω → ℝ}
    (hC : 0 ≤ C) (hν : 0 < ν) (hD : 0 ≤ D) (hk : 0 < k) (ht : 0 < T)
    (h : WindowCatalyst μ n C ν D P T k a S c z χ ψ)
    {r : ℝ} (hr : r ∈ Icc 0 (T+S)) :
    0 ≤ flat ν T r - c r ∧ flat ν T r - c r ≤
      budget n C ν T k (ν*D*1*D) (T+S) * exp (ν*(r-T)) := by
  have hd : 0 ≤ ν*D*1*D := by positivity
  have sub : Ioo 0 r ⊆ Ioo 0 (T+S) := Ioo_subset_Ioo le_rfl hr.2
  have cf : Continuous (flat ν T) :=
    continuous_iff_continuousAt.mpr (fun u => (flat_deriv hν ht u).continuousAt)
  have hx := mean_bound hr.1 hC hν hk hD (h.meanCont.mono (Icc_subset_Icc le_rfl hr.2))
    cf.continuousOn (fun u hu => add_nonneg
      (div_nonneg (exp_pos _).le (add_pos (flat_denom hν ht) (exp_pos _)).le)
      (h.meanNonneg u (sub hu))) ((flat_initial ν T).trans h.initialMean.symm)
    (fun u hu => h.meanRate u (sub hu)) (fun u _ => flat_deriv hν ht u)
    (fun u hu => h.integrable u (sub hu)) (fun u hu => h.peak u (sub hu))
    (fun u hu => h.mass u (sub hu))
  simp only [scaleMode,zero_mul,exp_zero,one_div,inv_mul_eq_div] at hx
  refine ⟨by simpa only [zero_mul] using (le_div_iff₀ (exp_pos _)).mp hx.1, (div_le_iff₀ (exp_pos _)).mp
    (hx.2.trans ?_)⟩
  apply mul_le_mul_of_nonneg_left _ hd
  exact intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
    (Eventually.of_forall fun u => mul_nonneg
      (heatCap_range n hC ν T hk.le u).1 (exp_pos _).le)
    (heatDecay_integrable n hC ν T hk.le _ _)



theorem window_exposure {k a : ℝ} {c z : ℝ → ℝ} {χ : ℝ → Ω → ℝ} {ψ : Ω → ℝ}
    (hC : 0 ≤ C) (hν : 0 < ν) (hD : 0 ≤ D) (hk : 0 < k) (ht : 0 < T)
    (h : WindowCatalyst μ n C ν D P T k a S c z χ ψ)
    {r : ℝ} (hr : r ∈ Icc 0 (T+S)) :
    0 ≤ (∫ u in (0:ℝ)..r, flat ν T u) - (∫ u in (0:ℝ)..r, c u) ∧
      (∫ u in (0:ℝ)..r, flat ν T u) - (∫ u in (0:ℝ)..r, c u) ≤
      budget n C ν T k (ν*D*1*D) (T+S) * (exp (ν*S)/ν) := by
  have hb := budget_nonneg (n := n) (ν := ν) (T := T) hC hk.le
    (by positivity : 0 ≤ ν*D*1*D) (hr.1.trans hr.2)
  have cf : Continuous (flat ν T) :=
    continuous_iff_continuousAt.mpr (fun u => (flat_deriv hν ht u).continuousAt)
  have hs := Icc_subset_Icc (le_refl (0:ℝ)) hr.2
  have hj := (h.meanCont.mono hs).intervalIntegrable_of_Icc (μ := volume) hr.1
  rw [← intervalIntegral.integral_sub (cf.intervalIntegrable _ _) hj]
  refine ⟨intervalIntegral.integral_nonneg hr.1 (fun u hu =>
    (window_loss hC hν hD hk ht h (hs hu)).1), ?_⟩
  have he : (∫ u in (0:ℝ)..r, exp (ν*(u-T))) ≤ exp (ν*S)/ν := by
    have hf (u : ℝ) : HasDerivAt (fun y => exp (ν*(y-T))/ν) (exp (ν*(u-T))) u := by
      convert ((((hasDerivAt_id' u).sub_const T).const_mul ν).exp.div_const ν) using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hf u)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact (sub_le_self _ (by positivity)).trans (div_le_div_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hr.2]) hν.le)) hν.le)
  apply le_trans _ (mul_le_mul_of_nonneg_left he hb)
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hr.1 ((cf.intervalIntegrable _ _).sub hj)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun u hu => (window_loss hC hν hD hk ht h (hs hu)).2)

theorem window_budget_zero {time rate obs : ℕ → ℝ}
    (hn : 0 < n) (hC : 0 ≤ C) (hν : 0 < ν) (hS : 0 ≤ S)
    (hD : 0 ≤ D) (hk : ∀ i, 0 < rate i) (hT : Tendsto time atTop atTop)
    (hξ : Tendsto (fun i => rate i*time i) atTop atTop)
    (ho : ∀ i, obs i ∈ Icc 0 (time i+S)) :
    Tendsto (fun i => budget n C ν (time i) (rate i) D (obs i)) atTop (𝓝 0) := by
  have h := budget_zero hn (mul_nonneg hC (exp_pos (ν*S)).le) hν hD hk
    (hT.atTop_add (tendsto_const_nhds (x := S))) (tendsto_atTop_mono
      (fun i => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hS) (hk i).le) hξ) ho
  simpa only [budget,decay_shift] using h

theorem window_activation {T k a s : ℕ → ℝ} {u : ℝ} {c z : ℕ → ℝ → ℝ}
    {χ : ℕ → ℝ → Ω → ℝ} {ψ : Ω → ℝ}
    (hS : 0 ≤ S) (hn : 0 < n) (hC : 0 ≤ C) (hν : 0 < ν) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (hk : ∀ i, 0 < k i) (ht : ∀ i, 0 < T i)
    (hT : Tendsto T atTop atTop) (hξ : Tendsto (fun i => k i*T i) atTop atTop)
    (ho : ∀ i, T i + s i ∈ Icc 0 (T i + S)) (hs : Tendsto s atTop (𝓝 u))
    (ha : ∀ i, |a i| ≤ P)
    (h : ∀ i, WindowCatalyst μ n C ν D P (T i) (k i) (a i) S (c i) (z i) (χ i) ψ) :
    Tendsto (fun i => ∫ r in (0:ℝ)..T i+s i, c i r) atTop (𝓝 (exposure ν u)) ∧
    Tendsto (fun i => exp (k i * (T i+s i))*z i (T i+s i) -
      a i*(gate ν u*(1-gate ν u))) atTop (𝓝 0) := by
  have hb := (window_budget_zero hn hC hν hS (D := ν*D*1*D) (by positivity) hk hT hξ
    (obs := fun i => T i + S) (fun i => right_mem_Icc.mpr (add_nonneg (ht i).le hS))).mul_const (exp (ν*S)/ν)
  rw [zero_mul] at hb
  have hd := fun i => window_exposure hC hν hD (hk i) (ht i) (h i) (ho i)
  have hm := (centered_flat_limit hν ht hT hs).sub
    (squeeze_zero (fun i => (hd i).1) (fun i => (hd i).2) hb)
  simp only [sub_sub_cancel, sub_zero] at hm
  refine ⟨hm, ?_⟩
  let w := fun i => scaleMode ν (T i) (k i) (T i+s i) * z i (T i+s i)
  have he := window_budget_zero hn hC hν hS (D := ν*D*P*D) (by positivity) hk hT hξ ho
  have hw := centered_mode_limit (z := w) hν hs hm he ha (by
    intro i
    have sub := Ioo_subset_Ioo (le_refl (0:ℝ)) (ho i).2
    have sub' := Icc_subset_Icc (le_refl (0:ℝ)) (ho i).2
    exact harmonic_bound (ho i).1 hC hν (hk i) hD hP
      ((h i).meanCont.mono sub') ((h i).modeCont.mono sub')
      (fun r hr => (h i).meanNonneg r (sub hr)) (h i).initialMode
      (fun r hr => (h i).modeRate r (sub hr)) (h i).testMeas (h i).testBound
      (fun r hr => (h i).integrable r (sub hr)) (fun r hr => (h i).peak r (sub hr))
      (fun r hr => (h i).mass r (sub hr)))
  refine hw.congr' (Eventually.of_forall fun i => ?_)
  simp only [w, scaleMode, add_sub_cancel_left]
  field_simp


theorem window_gate {time rate shift a : ℕ → ℝ} {c z : ℕ → ℝ → ℝ}
    {χ : ℕ → ℝ → Ω → ℝ} {ψ : Ω → ℝ}
    (hS : 0 ≤ S) (hn : 0 < n) (hC : 0 ≤ C) (hν : 0 < ν) (hD : 0 ≤ D)
    (hk : ∀ i, 0 < rate i) (ht : ∀ i, 0 < time i)
    (hT : Tendsto time atTop atTop) (hξ : Tendsto (fun i => rate i*time i) atTop atTop)
    (ho : ∀ i, time i + shift i ∈ Icc 0 (time i + S)) (hs : Tendsto shift atTop (𝓝 s))
    (h : ∀ i, WindowCatalyst μ n C ν D P (time i) (rate i) (a i) S
      (c i) (z i) (χ i) ψ) :
    Tendsto (fun i => c i (time i+shift i)) atTop (𝓝 (gate ν s)) := by
  have he : Tendsto (fun i => exp (-ν*time i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (hT.const_mul_atTop hν)
  have hg : gate ν s = exp (ν*s) / (1 + exp (ν*s)) := by
    unfold gate
    rw [neg_mul,exp_neg]
    field_simp
    ring
  have hshift := (continuous_exp.tendsto _).comp (hs.const_mul ν)
  have hden := ((tendsto_const_nhds (x := (1:ℝ))).sub he).add hshift
  rw [sub_zero] at hden
  have hflat : Tendsto (fun i => flat ν (time i) (time i+shift i)) atTop (𝓝 (gate ν s)) := by
    simp only [hg,flat,add_sub_cancel_left]
    exact hshift.div hden (by positivity)
  have hb := (window_budget_zero hn hC hν hS (D := ν*D*1*D) (by positivity) hk hT hξ
    (obs := fun i => time i + S) (fun i => right_mem_Icc.mpr (add_nonneg (ht i).le hS))).mul hshift
  rw [zero_mul] at hb
  have hl := fun i => window_loss hC hν hD (hk i) (ht i) (h i) (ho i)
  simp only [add_sub_cancel_left] at hl
  simpa only [sub_sub_cancel,sub_zero] using hflat.sub
    (squeeze_zero (fun i => (hl i).1) (fun i => (hl i).2) hb)

omit [MeasurableSpace Ω] in
theorem window_uniform {time rate shift : ℕ → ℝ} {c : ℕ → ℝ → ℝ}
    {v : ℕ → ℝ → Ω → ℝ}
    (hD : 0 ≤ D) (hk : ∀ i, 0 < rate i)
    (hT : Tendsto time atTop atTop) (hξ : Tendsto (fun i => rate i*time i) atTop atTop)
    (hs : Tendsto shift atTop (𝓝 s))
    (hm : Tendsto (fun i => c i (time i+shift i)) atTop (𝓝 (gate ν s)))
    (hχ : ∀ i u, |v i (time i+shift i) u - c i (time i+shift i)| ≤
      D * heatDecay n C ν (time i) (rate i) (time i+shift i)) :
    TendstoUniformly (fun i => v i (time i+shift i)) (fun _ => gate ν s) atTop := by
  have ht : Tendsto (fun i => rate i*(time i+shift i)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hξ.atTop_div_const (by norm_num : (0:ℝ) < 2))
    filter_upwards [hs.eventually (le_mem_nhds (show s-1 < s by linarith)),
      hT.eventually (eventually_ge_atTop (2-2*s))] with i hi ht
    change s-1 ≤ shift i at hi
    nlinarith [mul_nonneg (hk i).le (show 0 ≤ time i/2+shift i by linarith)]
  have he := ((tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul D).add
    (hm.sub_const (gate ν s)).abs
  rw [mul_zero,sub_self,abs_zero,zero_add] at he
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds hε)] with i hi
  intro u
  rw [dist_comm,Real.dist_eq]
  apply lt_of_le_of_lt _ hi
  apply (abs_sub_le _ (c i (time i+shift i)) _).trans
  refine add_le_add ((hχ i u).trans (mul_le_mul_of_nonneg_left ?_ hD)) le_rfl
  exact mul_le_of_le_one_left (exp_pos _).le (by unfold heatCap; split; exact min_le_left _ _; exact le_rfl)

end PlacementProofs.After
end




