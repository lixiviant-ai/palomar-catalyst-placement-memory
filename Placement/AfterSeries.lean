module
public import Placement.AfterMean

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.After
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

/-- T is the observation horizon and T−shift is the physical activation
center. C, Λ and D can be increased for a fixed compact interval of shifts.
W controls the harmonic normalized at observation time. -/
structure System (Ω : Type*) [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] extends PlacementProofs.System Ω where
  Λ : ℝ
  D : ℝ
  W : ℝ
  lag : ℝ
  bound : 1 ≤ Λ
  fluct : 0 ≤ D
  mode : 0 ≤ W

structure Run (V : System Ω) where
  T : ℕ → ℝ
  shift : ℕ → ℝ
  k : ℕ → ℝ
  δ : ℕ → ℝ
  f : ℕ → ℝ
  a : ℕ → ℝ → C(Ω,ℝ)
  b : ℕ → ℝ → C(Ω,ℝ)
  c : ℕ → ℝ → C(Ω,ℝ)
  m : ℕ → ℝ → ℝ
  z : ℕ → ℝ → ℝ
  time : ∀ i, 0 < T i
  start : ∀ i, 0 < T i-shift i
  rate : ∀ i, 0 < k i
  size : ∀ i, |δ i| ≤ V.δ₀
  overlap : ∀ i, |f i| ≤ ‖V.ψ‖
  grows : Tendsto T atTop atTop
  hshift : ∀ i, exp (V.ν*shift i) ≤ V.Λ
  shifts : Tendsto shift atTop (𝓝 V.lag)
  mixing : Tendsto (fun i => k i*T i) atTop atTop
  experiment : ∀ i, Observation V.μ V.ν V.x V.y (T i) (k i) (δ i) V.Λ
    V.L V.ψ (a i) (b i) (c i) (m i) (z i)
  mild : ∀ i, SubstrateMild V.μ V.S V.M V.x V.y (δ i) (T i) V.ψ (a i) (b i) (c i)
  regular : ∀ i, ContinuousOn (c i) (Ioc 0 (T i))
  peak : ∀ i t, t ∈ Icc 0 (T i) → ‖c i t‖ ≤ heatCap V.n V.C V.ν (T i) (k i) t
  deviation : ∀ i t, t ∈ Icc 0 (T i) →
    ‖removeMean V.μ (c i t)‖ ≤ V.D * heatDecay V.n V.C V.ν (T i) (k i) t
  modeBound : ∀ i t, t ∈ Ioo 0 (T i) → |scaleMode V.ν (T i) (k i) t * z i t| ≤ V.W
  tests : ∀ i, WindowCatalyst V.μ V.n (V.C/exp (V.ν*shift i)) V.ν V.D ‖V.ψ‖
    (T i-shift i) (k i) (f i) (shift i) (m i) (z i) (fun t q => c i t q - m i t) V.ψ

namespace Run
variable {V : System Ω} (s : Run V)
def g (i : ℕ) := heatCap V.n V.C V.ν (s.T i) (s.k i)
def G (i : ℕ) := heatDecay V.n V.C V.ν (s.T i) (s.k i)
def peakMean (i : ℕ) := meanSup V.μ (s.a i) (s.b i) (s.T i)
def mass (i : ℕ) := meanMass V.ν (V.x-V.ν+s.k i) (s.T i)
def R (i : ℕ) := returnScale (V.x-V.ν) (s.T i) (s.k i)
def J (i : ℕ) := depositError (s.g i) V.ν V.x (s.T i)
def I (i : ℕ) := ∫ r in (0:ℝ)..s.T i, s.G i r
def F (i : ℕ) := returnHistory V.x (s.G i) (s.T i)
def U (i : ℕ) := reading V.μ V.ψ V.x (s.a i) (s.T i)
def e (i : ℕ) (t : ℝ) := errorA V.μ (s.δ i) (s.a i t) (s.b i t) (s.c i t) (freeField V.x V.ψ t)
def q (i : ℕ) (t : ℝ) := errorB V.μ (s.δ i) (s.a i t) (s.b i t) (s.c i t) (freeField V.x V.ψ t)
def err (i : ℕ) := ∫ t in (0:ℝ)..s.T i, residualSize (V.ν/V.Λ) (s.e i) (s.q i) t

def capBound (V : System Ω) :=
  2 + V.C * (1 + (1/2 : ℝ)^(-(V.n:ℝ)/2)) * (1/V.ν + (1/V.ν)/V.ν)
def Wcost (V : System Ω) := ‖V.ψ‖ + V.M * (2+V.D) * sourceCost V.δ₀ (1+‖V.ψ‖)
def Ecost (V : System Ω) := meanCost (V.ν/V.Λ) V.δ₀ ‖V.ψ‖ * V.Λ
def Jcost (V : System Ω) := reinsertionCost (Wcost V) (capBound V)
def K (V : System Ω) := 2 * ((1+2*(1/(V.ν/V.Λ)))*V.W + Ecost V * Jcost V)
def physical (i : ℕ) := physicalBudget (s.g i) V.δ₀ ‖V.ψ‖ (capBound V) V.x (s.T i)

theorem decay : Tendsto s.I atTop (𝓝 0) :=
  heatDecay_zero V.dim (zero_le_one.trans V.smooth) V.growth s.rate s.grows s.mixing

theorem free_zero : Tendsto (fun i => freeCost (s.g i) V.x
    (freeConstant V.δ₀ ‖V.ψ‖) (capBound V) (s.T i)) atTop (𝓝 0) :=
  freeCost_zero V.dim (zero_le_one.trans V.smooth) V.growth _ _ s.rate
    (fun _ => V.slow.le) s.grows s.mixing (s.grows.const_mul_atTop V.slow)

theorem physical_zero : Tendsto s.physical atTop (𝓝 0) := by
  have hw := heatWeighted_zero V.dim (zero_le_one.trans V.smooth) V.growth s.rate
    (fun _ => V.slow.le) s.grows s.mixing (s.grows.const_mul_atTop V.slow)
  simpa only [mul_zero,add_zero] using!
    ((hw.add (s.free_zero.const_mul (capBound V))).const_mul (freeConstant V.δ₀ ‖V.ψ‖))

theorem feedback_zero : Tendsto (fun i =>
    Ecost V * (Jcost V * capBound V * s.I i + s.physical i))
    atTop (𝓝 0) := by
  simpa only [mul_zero,add_zero] using!
    (((s.decay.const_mul (Jcost V * capBound V)).add s.physical_zero).const_mul
      (Ecost V))


theorem g_cont (i) : ContinuousOn (s.g i) (Icc 0 (s.T i)) :=
  heatCap_continuous V.dim (zero_lt_one.trans_le V.smooth) V.growth (s.rate i) (s.T i)

theorem g_pos (i t) : 0 ≤ s.g i t :=
  (heatCap_range V.n (zero_le_one.trans V.smooth) V.ν (s.T i) (s.rate i).le t).1

theorem mean_pos (i) : 0 ≤ s.peakMean i :=
  (abs_nonneg _).trans ((s.mild i).meanMajorizes (left_mem_Icc.mpr (s.time i).le)).1

theorem error_cont (i) : ContinuousOn (s.e i) (Icc 0 (s.T i)) ∧
    ContinuousOn (s.q i) (Icc 0 (s.T i)) :=
  (s.experiment i).error_continuity V.centered (s.mild i).contA (s.mild i).contB (s.regular i)

structure Ready (i : ℕ) : Prop where
  time : 1 ≤ s.T i
  mix : 1 ≤ s.k i * s.T i
  rem : heatRemainder V.n V.C V.ν (s.T i) ≤ 1
  cap : (∫ t in (0:ℝ)..s.T i, s.g i t) ≤ capBound V
  exp : (∫ t in (0:ℝ)..s.T i, ∫ r in (0:ℝ)..t, s.g i r) ≤ capBound V
  tube : freeCost (s.g i) V.x (freeConstant V.δ₀ ‖V.ψ‖) (capBound V) (s.T i) < 1
  small : Ecost V * (Jcost V * capBound V * s.I i + s.physical i) ≤ 1/2

theorem ready : ∀ᶠ i in atTop, s.Ready i := by
  filter_upwards [s.grows.eventually (eventually_ge_atTop 1),
    s.mixing.eventually (eventually_ge_atTop 1),
    ((heatRemainder_zero V.dim V.C V.growth).comp s.grows).eventually (ge_mem_nhds zero_lt_one),
    heatCap_exposure_bounded V.dim (zero_le_one.trans V.smooth) V.growth s.rate s.grows s.mixing,
    s.free_zero.eventually (gt_mem_nhds zero_lt_one),
    s.feedback_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with i ht hx hr hh hf hs
  have hi := hh.2
  rw [intervalIntegral.integral_add (heatCap_integrable _ (zero_le_one.trans V.smooth) _ _
    (s.rate i).le _ _) (heatExposure_integrable _ (zero_le_one.trans V.smooth) _ _
    (s.rate i).le _ _)] at hi
  have h₁ : 0 ≤ ∫ t in (0:ℝ)..s.T i, s.g i t :=
    intervalIntegral.integral_nonneg (s.time i).le (fun t _ => s.g_pos i t)
  have h₂ : 0 ≤ ∫ t in (0:ℝ)..s.T i, heatExposure V.n V.C V.ν (s.T i) (s.k i) t :=
    intervalIntegral.integral_nonneg (s.time i).le (fun _ h =>
      intervalIntegral.integral_nonneg h.1 (fun t _ => s.g_pos i t))
  exact ⟨ht,hx,hr,(le_add_of_nonneg_right h₂).trans hi,(le_add_of_nonneg_left h₁).trans hi,hf,hs⟩


theorem G_cont (i) : ContinuousOn (s.G i) (Icc 0 (s.T i)) :=
  (s.g_cont i).mul (show ContinuousOn (fun r => exp (-(s.k i*r))) _ by fun_prop)

theorem G_pos (i t) : 0 ≤ s.G i t := mul_nonneg (s.g_pos i t) (exp_pos _).le

theorem I_pos (i) : 0 ≤ s.I i :=
  intervalIntegral.integral_nonneg (s.time i).le (fun t _ => s.G_pos i t)

theorem F_pos (i) : 0 ≤ s.F i :=
  intervalIntegral.integral_nonneg (s.time i).le
    (fun r _ => mul_nonneg (exp_pos _).le (s.G_pos i r))

theorem Jcost_pos (V : System Ω) : 0 ≤ Jcost V := by
  have hm := V.gap
  have hd := V.fluct
  have hc := V.contrast
  have hC := V.smooth
  have hx := V.growth
  unfold Jcost reinsertionCost Wcost sourceCost capBound
  positivity

theorem Ecost_pos (V : System Ω) : 0 ≤ Ecost V := by
  have hx := V.growth
  have hc := V.contrast
  have hl := V.bound
  unfold Ecost meanCost
  positivity

theorem K_pos (V : System Ω) : 0 ≤ K V := by
  have hx := V.growth
  have hW := V.mode
  have hl := V.bound
  have hj := Jcost_pos V
  have he := Ecost_pos V
  unfold K
  positivity

theorem absorbed {i : ℕ} (h : s.Ready i) :
    s.err i ≤ Ecost V * (Jcost V * s.J i +
      s.peakMean i * (Jcost V * capBound V * s.I i + s.physical i)) ∧
    s.peakMean i ≤ K V * (s.mass i + s.J i) := by
  have hx := (s.experiment i).absorb_of_peak (s.mild i) (zero_lt_one.trans_le V.bound)
    V.growth V.gap V.slow.le V.order (s.size i) (s.time i) V.mode (s.modeBound i)
    (s.g_cont i) (s.peak i) (fun t ht => heatCap_dominates V.n V.smooth V.growth.le
      (s.rate i) ht.2) (s.G_cont i) (fun t _ => s.G_pos i t) V.fluct (s.deviation i)
    V.centered (s.error_cont i).1 (s.error_cont i).2 h.cap h.tube h.small
  refine ⟨hx.1,hx.2.trans ?_⟩
  have hm : 0 ≤ s.mass i := mul_nonneg (exp_pos _).le
    (intervalIntegral.integral_nonneg (s.time i).le (fun _ _ => (exp_pos _).le))
  have hj : 0 ≤ s.J i := mul_nonneg (exp_pos _).le
    (intervalIntegral.integral_nonneg (s.time i).le (fun t ht => mul_nonneg (exp_pos _).le
      (intervalIntegral.integral_nonneg ht.1 (fun u _ => s.g_pos i u))))
  have hl := V.bound
  have hw := V.mode
  have hn := V.growth
  have hz : 0 ≤ (1+2*(1/(V.ν/V.Λ)))*V.W := by positivity
  change 2 * ((1+2*(1/(V.ν/V.Λ)))*V.W*s.mass i + Ecost V * Jcost V * s.J i) ≤ _
  unfold K
  linarith only [mul_nonneg hz hj,mul_nonneg (mul_nonneg (Ecost_pos V) (Jcost_pos V)) hm]

def meanConstant (V : System Ω) :=
  K V * (1 + capBound V / exp (-(2*(V.x-V.ν)+V.ν/2)))

theorem mass_pos (hν : V.ν ≤ V.x) (i : ℕ) : 0 < s.mass i :=
  mul_pos (exp_pos _) (deposit_positive (add_nonneg (sub_nonneg.mpr hν) (s.rate i).le) (s.time i))

theorem peak_bound (hν : V.ν ≤ V.x) (hcut : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2) :
    ∀ᶠ i in atTop, s.peakMean i ≤ meanConstant V * s.mass i := by
  have hK := K_pos V
  filter_upwards [s.ready] with i hi
  exact (bounded_rate_growth hi.time V.growth hν (s.rate i) (hcut i)
    (s.g_cont i) (fun t _ => s.g_pos i t) hi.exp hi.cap hK (s.mean_pos i) (s.absorbed hi).2).1

theorem err_ratio (hν : V.ν ≤ V.x) (hcut : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2)
    (hη : 0 < η) (hr : ∀ᶠ i in atTop, η ≤ s.R i) :
    Tendsto (fun i => s.err i / s.mass i) atTop (𝓝 0) := by
  have hJ : Tendsto (fun i => s.J i / s.mass i) atTop (𝓝 0) :=
    deposit_ratio_zero V.dim (zero_lt_one.trans_le V.smooth) V.growth hν hη s.rate
      s.grows s.mixing hr
  have hx := V.growth
  have hK := Ecost_pos V
  have hl := V.bound
  have hbound := ((s.decay.const_mul (Jcost V * capBound V)).add s.physical_zero).abs
  simp only [mul_zero, add_zero, abs_zero] at hbound
  refine residual_ratio (B := capBound V) (K := fun _ => Ecost V)
    (L := fun _ => Jcost V) (I := fun _ => 0)
    (H := fun i => |Jcost V*capBound V*s.I i+s.physical i|)
    (Eventually.of_forall (s.mass_pos hν)) (s.peak_bound hν hcut) ?_ ?_ hJ
    tendsto_const_nhds hbound tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
  · filter_upwards [s.ready] with i hi
    constructor
    · exact intervalIntegral.integral_nonneg (s.time i).le (fun _ _ => by
        unfold residualSize; positivity)
    · rw [mul_zero,zero_add]
      exact (s.absorbed hi).1.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_abs_self _) (s.mean_pos i))) hK)
  · exact Eventually.of_forall fun _ => ⟨hK,by rw [mul_zero,zero_add]; exact abs_nonneg _⟩

def accrued (i : ℕ) (t : ℝ) := ∫ w in (0:ℝ)..t, s.m i w

def scaled (i : ℕ) (t : ℝ) := scaleMode V.ν (s.T i) (s.k i) t * s.z i t

def center (i : ℕ) := s.T i-s.shift i
def actual (i : ℕ) (t : ℝ) := scaleMode V.ν (s.center i) (s.k i) t * s.z i t

theorem center_grows : Tendsto s.center atTop atTop := by
  simpa only [center, sub_eq_add_neg] using! s.grows.atTop_add s.shifts.neg

theorem cap_pos (i) : 0 ≤ V.C/exp (V.ν*s.shift i) :=
  div_nonneg (zero_le_one.trans V.smooth) (exp_pos _).le

theorem restore (i) : heatDecay V.n (V.C/exp (V.ν*s.shift i)) V.ν (s.T i-s.shift i)
    (s.k i) = s.G i := by
  rw [← decay_shift (S := s.shift i),div_mul_cancel₀ _ (exp_pos _).ne',sub_add_cancel]
  rfl

def modeCost (V : System Ω) :=
  V.ν*V.D*‖V.ψ‖*V.D

theorem mode_uniform {i : ℕ} {t : ℝ} (ht : t ∈ Icc 0 (s.T i)) :
    |s.actual i t - s.f i * exp (-(2*V.ν*s.accrued i t))| ≤ modeCost V * s.I i := by
  have hc := s.cap_pos i
  have hν := V.growth
  have hD := V.fluct
  have h := s.tests i

  have ht' : t ≤ s.T i - s.shift i + s.shift i := by simpa only [sub_add_cancel] using ht.2
  have sub := Ioo_subset_Ioo (le_refl (0:ℝ)) ht'
  have sub' := Icc_subset_Icc (le_refl (0:ℝ)) ht'
  apply (harmonic_bound ht.1 hc V.growth (s.rate i) hD (norm_nonneg V.ψ)
    (h.meanCont.mono sub') (h.modeCont.mono sub')
    (fun r hr => h.meanNonneg r (sub hr)) h.initialMode
    (fun r hr => h.modeRate r (sub hr)) h.testMeas h.testBound
    (fun r hr => h.integrable r (sub hr)) (fun r hr => h.peak r (sub hr))
    (fun r hr => h.mass r (sub hr))).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤
    V.ν*V.D*‖V.ψ‖*V.D)
  rw [s.restore]
  exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall fun r => mul_nonneg (s.g_pos i r) (exp_pos _).le)
    (heatDecay_integrable V.n (zero_le_one.trans V.smooth) V.ν _ (s.rate i).le _ _)


def firstMean (i : ℕ) (t : ℝ) := average V.μ (s.a i t)
def secondMean (i : ℕ) (t : ℝ) := average V.μ (s.b i t)

theorem deposited (i : ℕ) :
    ForcedDeposit (s.firstMean i) (s.firstMean i-s.secondMean i) (s.accrued i) (s.scaled i)
      (s.e i) (s.e i-s.q i) (s.m i) (-1) V.ν (V.x-V.ν+s.k i) (s.T i) ∧
    ForcedDeposit (s.secondMean i) (s.firstMean i-s.secondMean i) (s.accrued i) (s.scaled i)
      (s.q i) (s.e i-s.q i) (s.m i) 1 V.ν (V.x-V.ν+s.k i) (s.T i) :=
  (s.experiment i).forcedDeposit V.centered (s.time i).le (s.mild i).contA (s.mild i).contB
    (s.error_cont i).1 (s.error_cont i).2


theorem lag_limits {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun i => s.m i (s.T i-r)) atTop (𝓝 (gate V.ν (V.lag-r))) ∧
    Tendsto (fun i => s.accrued i (s.T i-r)) atTop (𝓝 (exposure V.ν (V.lag-r))) ∧
    Tendsto (fun i => exp (s.k i*(s.T i-r))*s.z i (s.T i-r) -
      s.f i*(gate V.ν (V.lag-r)*(1-gate V.ν (V.lag-r)))) atTop (𝓝 0) := by
  have ht : ∀ᶠ i in atTop, s.T i-r ∈ Icc 0 (s.T i-s.shift i+s.shift i) := by
    filter_upwards [s.grows.eventually (eventually_ge_atTop r)] with i hi
    rw [sub_add_cancel]
    exact ⟨sub_nonneg.mpr hi,sub_le_self _ hr⟩
  have hs := s.shifts.sub_const r
  have he : Tendsto (fun i => exp (-V.ν*s.center i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (s.center_grows.const_mul_atTop V.growth)
  have hg : gate V.ν (V.lag-r) = exp (V.ν*(V.lag-r)) / (1 + exp (V.ν*(V.lag-r))) := by
    unfold gate
    rw [neg_mul,exp_neg]
    field_simp
    ring
  have hshift := (continuous_exp.tendsto _).comp (hs.const_mul V.ν)
  have hden := ((tendsto_const_nhds (x := (1:ℝ))).sub he).add hshift
  rw [sub_zero] at hden
  have hflat : Tendsto (fun i => flat V.ν (s.center i) (s.T i-r)) atTop
      (𝓝 (gate V.ν (V.lag-r))) := by
    rw [hg]
    refine (hshift.div hden (by positivity)).congr fun i => ?_
    simp only [flat,center,Pi.div_apply,Function.comp_apply,sub_sub_sub_cancel_left]
  have hb := s.decay.const_mul (V.ν*V.D*1*V.D)
  rw [mul_zero] at hb
  have hx := hb.mul hshift
  rw [zero_mul] at hx
  have hy := hb.mul (((continuous_exp.tendsto _).comp (s.shifts.const_mul V.ν)).div_const V.ν)
  rw [zero_mul] at hy
  constructor
  · simpa only [sub_sub_cancel,sub_zero] using hflat.sub (show Tendsto (fun i =>
      flat V.ν (s.center i) (s.T i-r) - s.m i (s.T i-r)) atTop (𝓝 0) from by
      refine squeeze_zero_norm' ?_ hx
      filter_upwards [ht] with i hi
      have hh := window_loss (s.cap_pos i) V.growth V.fluct (s.rate i) (s.start i) (s.tests i) hi
      rw [center,Real.norm_eq_abs,abs_of_nonneg hh.1]
      simp only [budget,s.restore,sub_add_cancel,sub_sub_sub_cancel_left] at hh
      exact hh.2)
  have ha := centered_flat_limit V.growth s.start s.center_grows hs
  have eq (i) : s.T i-s.shift i + (s.shift i-r) = s.T i-r := by ring
  simp only [eq] at ha
  have ha' : Tendsto (fun i => s.accrued i (s.T i-r)) atTop (𝓝 (exposure V.ν (V.lag-r))) := by
    simpa only [sub_sub_cancel,sub_zero] using ha.sub (show Tendsto (fun i =>
      (∫ t in (0:ℝ)..s.T i-r, flat V.ν (s.T i-s.shift i) t) -
      s.accrued i (s.T i-r)) atTop (𝓝 0) from by
      refine squeeze_zero_norm' ?_ hy
      filter_upwards [ht] with i hi
      have hh := window_exposure (s.cap_pos i) V.growth V.fluct (s.rate i) (s.start i) (s.tests i) hi
      rw [accrued,Real.norm_eq_abs,abs_of_nonneg hh.1]
      simp only [budget,s.restore,sub_add_cancel] at hh
      exact hh.2)
  refine ⟨ha',?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht
  have tend := tendsto_add_atTop_nat N
  have hz := s.decay.const_mul (modeCost V)
  rw [mul_zero] at hz
  have hw := centered_mode_limit (z := fun i => s.actual (i+N) (s.T (i+N)-r)) V.growth
    (hs.comp tend) (ha'.comp tend) (hz.comp tend) (fun i => s.overlap (i+N))
    (fun i => s.mode_uniform (by simpa only [sub_add_cancel] using hN (i+N) (Nat.le_add_left _ _)))
  apply (tendsto_add_atTop_iff_nat N).mp
  refine hw.congr fun i => ?_
  simp only [actual,scaleMode,center,Function.comp_apply,sub_sub_sub_cancel_left]
  field_simp


theorem accrued_segment (i : ℕ) {u t : ℝ} (ht : t ∈ Icc 0 (s.T i)) (hu : u ∈ Icc 0 t) :
    0 ≤ s.accrued i u ∧ s.accrued i u ≤ s.accrued i t ∧
    s.accrued i u ≤ exp (V.ν*(u-s.center i))/V.ν := by
  have hν := V.growth
  have h := (s.experiment i).segment (zero_lt_one.trans_le V.bound) hν
    (show u ∈ Icc 0 (s.T i) from ⟨hu.1,hu.2.trans ht.2⟩) (left_mem_Icc.mpr hu.1)
  simp only [intervalIntegral.integral_same,sub_zero] at h
  refine ⟨h.1,sub_nonneg.mp ((s.experiment i).segment (zero_lt_one.trans_le V.bound)
    hν ht hu).1,?_⟩
  have hb (r : ℝ) (hr : r ∈ Icc 0 u) : s.m i r ≤ exp (V.ν*(r-s.center i)) := by
    have hl := window_loss (s.cap_pos i) hν V.fluct (s.rate i) (s.start i) (s.tests i)
      (show r ∈ Icc 0 (s.T i-s.shift i+s.shift i) by
        rw [sub_add_cancel]; exact ⟨hr.1,hr.2.trans (hu.2.trans ht.2)⟩)
    apply (sub_nonneg.mp hl.1).trans
    apply div_le_self (exp_pos _).le
    have ha : exp (-V.ν*(s.T i-s.shift i)) ≤ exp (V.ν*(r-(s.T i-s.shift i))) := by
      apply exp_le_exp.mpr
      linarith only [mul_nonneg hν.le hr.1]
    linarith only [ha]
  have hi := (s.experiment i).meanCont.mono (Icc_subset_Icc le_rfl (hu.2.trans ht.2))
  apply (intervalIntegral.integral_mono_on hu.1 (hi.intervalIntegrable_of_Icc hu.1)
    (Continuous.intervalIntegrable (by fun_prop) _ _) hb).trans
  have hf (r : ℝ) : HasDerivAt (fun y => exp (V.ν*(y-s.center i))/V.ν)
      (exp (V.ν*(r-s.center i))) r := by
    convert ((((hasDerivAt_id' r).sub_const (s.center i)).const_mul V.ν).exp.div_const V.ν) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hf r)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  exact sub_le_self _ (by positivity)

def centerMass (i : ℕ) := meanMass V.ν (V.x-V.ν+s.k i) (s.center i)
theorem centerMass_pos (hν : V.ν ≤ V.x) (i : ℕ) : 0 < s.centerMass i :=
  mul_pos (exp_pos _) (deposit_positive (add_nonneg (sub_nonneg.mpr hν) (s.rate i).le) (s.start i))

theorem mass_ratio (hν : V.ν ≤ V.x) :
    Tendsto (fun i => s.mass i / s.centerMass i) atTop (𝓝 (exp (-(V.ν*V.lag)))) := by
  have he := ((continuous_exp.tendsto _).comp (s.shifts.const_mul V.ν).neg).mul
    (shifted_length_limit s.center_grows s.shifts
      (fun i => add_nonneg (sub_nonneg.mpr hν) (s.rate i).le))
  rw [mul_one] at he
  refine he.congr fun i => ?_
  simp only [Function.comp_apply,center,sub_add_cancel]
  unfold mass centerMass meanMass center
  rw [show -(V.ν*s.shift i) = -(V.ν*s.T i) - -(V.ν*(s.T i-s.shift i)) by ring, exp_sub]
  exact div_mul_div_comm _ _ _ _

private theorem restricted {X e : ℝ → ℝ} {σ : ℝ} {i : ℕ}
    (h : ForcedDeposit X (s.firstMean i-s.secondMean i) (s.accrued i) (s.scaled i)
      e (s.e i-s.q i) (s.m i) σ V.ν (V.x-V.ν+s.k i) (s.T i))
    (hr : 0 ≤ r) :
    ForcedDeposit X (s.firstMean i-s.secondMean i) (s.accrued i)
      (fun t => exp (V.ν*(s.shift i-r))*s.actual i t) e (s.e i-s.q i)
      (s.m i) σ V.ν (V.x-V.ν+s.k i) (s.center i+(s.shift i-r)) := by
  have he : s.center i+(s.shift i-r) = s.T i-r := by unfold center; ring
  have hm (t) : exp (V.ν*(s.shift i-r))*s.actual i t =
      exp (V.ν*((s.T i-r)-s.T i))*s.scaled i t := by
    simp only [actual,scaled,center,scaleMode]
    field_simp
    rw [mul_right_comm _ (s.z i t),mul_right_comm _ (s.z i t),← exp_add,← exp_add]
    congr 2
    ring
  rw [he]
  simp only [hm]
  have hi := Icc_subset_Icc (le_refl (0:ℝ)) (sub_le_self (s.T i) hr)
  have hj := Ioo_subset_Ioo (le_refl (0:ℝ)) (sub_le_self (s.T i) hr)
  have hx (t d : ℝ) : exp (-(V.ν*(s.T i-r)))*exp (-(d*t))*
      (exp (V.ν*((s.T i-r)-s.T i))*s.scaled i t) =
      exp (-(V.ν*s.T i))*exp (-(d*t))*s.scaled i t := by
    rw [show exp (-(V.ν*s.T i)) = exp (-(V.ν*(s.T i-r)))*exp (V.ν*((s.T i-r)-s.T i)) by
      rw [← exp_add]; congr 1; ring]
    ring
  refine ⟨h.zero,h.contX.mono hi,h.contD.mono hi,h.contU.mono hi,
    continuousOn_const.mul (h.contZ.mono hi),h.contE.mono hi,h.contQ.mono hi,
    fun t ht => h.exposure t (hj ht),?_,?_⟩
  · intro t ht
    rw [hx]
    exact h.coordinate t (hj ht)
  · intro t ht
    rw [hx]
    exact h.difference t (hj ht)

private theorem centered_component (hν : V.ν ≤ V.x) (hcut : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2)
    (hη : 0 < η) (hr : ∀ᶠ i in atTop, η ≤ s.R i) (hr₀ : 0 ≤ r)
    {X e : ℕ → ℝ → ℝ} {σ : ℝ} (hσ : |σ| ≤ 1)
    (h : ∀ i, ForcedDeposit (X i) (s.firstMean i-s.secondMean i) (s.accrued i) (s.scaled i)
      (e i) (s.e i-s.q i) (s.m i) σ V.ν (V.x-V.ν+s.k i) (s.T i))
    (he : ∀ i t, |e i t| ≤ |s.e i t| + |s.q i t|) :
    Tendsto (fun i => X i (s.T i-r)/s.centerMass i -
      depositFactor σ (exposure V.ν (V.lag-r))*s.f i) atTop (𝓝 0) := by
  have hacc := (s.lag_limits hr₀).2.1
  have hΛ := zero_lt_one.trans_le V.bound
  have hres : Tendsto (fun i => depositResidual (V.Λ/V.ν) (s.T i) (e i) (s.e i-s.q i) /
      s.mass i) atTop (𝓝 0) := by
    refine squeeze_zero (fun i => div_nonneg ?_ (s.mass_pos hν i).le)
      (fun i => div_le_div_of_nonneg_right ?_ (s.mass_pos hν i).le) (s.err_ratio hν hcut hη hr)
    · have hn := V.growth
      exact intervalIntegral.integral_nonneg (s.time _).le (fun _ _ => by positivity)
    · have hx := (h i).contE
      have hy := (h i).contQ
      obtain ⟨h₁,h₂⟩ := s.error_cont i
      unfold err residualSize
      rw [show 1/(V.ν/V.Λ) = V.Λ/V.ν by rw [one_div,inv_div]]
      apply intervalIntegral.integral_mono_on (s.time i).le
        ((hx.abs.add (continuousOn_const.mul hy.abs)).intervalIntegrable_of_Icc (s.time i).le)
        (((h₁.abs.add h₂.abs).add (continuousOn_const.mul hy.abs)).intervalIntegrable_of_Icc
          (s.time i).le)
      exact fun t _ => add_le_add (he i t) le_rfl
  have hr' := hres.mul (s.mass_ratio hν)
  rw [zero_mul] at hr'
  have hres' : Tendsto (fun i => depositResidual (V.Λ/V.ν) (s.center i+(s.shift i-r))
      (e i) (s.e i-s.q i) / s.centerMass i) atTop (𝓝 0) := by
    have he (i) : s.center i+(s.shift i-r) = s.T i-r := by unfold center; ring
    refine squeeze_zero_norm' ?_ hr'
    filter_upwards [s.grows.eventually (eventually_ge_atTop r)] with i hi
    have ht := sub_nonneg.mpr hi
    have hn := V.growth
    have hp := s.centerMass_pos hν i
    have hn' : 0 ≤ depositResidual (V.Λ/V.ν) (s.T i-r) (e i) (s.e i-s.q i) :=
      intervalIntegral.integral_nonneg ht (fun _ _ => by positivity)
    rw [he,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hn' hp.le),
      div_mul_div_cancel₀ (s.mass_pos hν i).ne']
    apply div_le_div_of_nonneg_right _ hp.le
    have hx := (h i).contE
    have hy := (h i).contQ
    exact intervalIntegral.integral_mono_interval le_rfl ht (sub_le_self _ hr₀)
      (Eventually.of_forall fun _ => by positivity)
      ((hx.abs.add (continuousOn_const.mul hy.abs)).intervalIntegrable_of_Icc (s.time i).le)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (s.grows.eventually (eventually_ge_atTop r))
  have hσ' := tendsto_add_atTop_nat N
  have aux (i : ℕ) : s.center (i+N)+(s.shift (i+N)-r) ∈ Icc 0 (s.T (i+N)) := by
    rw [show s.center (i+N)+(s.shift (i+N)-r) = s.T (i+N)-r by unfold center; ring]
    exact ⟨sub_nonneg.mpr (hN (i+N) (Nat.le_add_left _ _)),sub_le_self _ hr₀⟩
  have hz := s.decay.const_mul (modeCost V)
  rw [mul_zero] at hz
  apply (tendsto_add_atTop_iff_nat N).mp
  have hh := window_mean_limit (time := fun i => s.center (i+N))
    (shift := fun i => s.shift (i+N)-r) (rate := fun i => V.x-V.ν+s.k (i+N))
    (Y := fun i => X (i+N)) (diff := fun i => s.firstMean (i+N)-s.secondMean (i+N))
    (acc := fun i => s.accrued (i+N)) (mode := fun i => s.actual (i+N))
    (rem := fun i => e (i+N)) (remD := fun i => s.e (i+N)-s.q (i+N))
    (cat := fun i => s.m (i+N)) (err := fun i => modeCost V * s.I (i+N))
    V.growth (s.center_grows.comp hσ') ((s.shifts.sub_const r).comp hσ')
    (fun i => add_nonneg (sub_nonneg.mpr hν) (s.rate _).le) (fun i => s.overlap (i+N))
    hσ hΛ (fun i => (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_self _ hr₀) V.growth.le)).trans (s.hshift _))
    (fun i => s.restricted (h (i+N)) hr₀)
    (fun i _ hu => s.accrued_segment _ (aux i) hu)
    (fun i _ ht' => s.mode_uniform ⟨ht'.1,ht'.2.trans (aux i).2⟩)
    (by simpa only [center,← add_sub_assoc,sub_add_cancel,Function.comp_apply] using!
      hacc.comp hσ') (hz.comp hσ') (hres'.comp hσ')
  simpa only [centerMass,center,← add_sub_assoc,sub_add_cancel] using! hh

/-- The deposited mean for each fixed nonnegative lag. The seed overlap is
allowed to oscillate, so convergence is stated for the difference. -/
theorem centered_mean (hν : V.ν ≤ V.x) (hcut : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2)
    (hη : 0 < η) (hr : ∀ᶠ i in atTop, η ≤ s.R i) (hr₀ : 0 ≤ r) :
    Tendsto (fun i =>
      (average V.μ (s.a i (s.T i-r))/s.centerMass i, average V.μ (s.b i (s.T i-r))/s.centerMass i) -
      s.f i • reactionFlow (exposure V.ν (V.lag-r)) (reaction (1,0))) atTop (𝓝 0) := by
  have hx := s.centered_component (X := s.firstMean) (e := s.e) hν hcut hη hr hr₀
    (by norm_num : |(-1:ℝ)| ≤ 1) (fun i => (s.deposited i).1)
    (fun _ _ => le_add_of_nonneg_right (abs_nonneg _))
  have hy := s.centered_component (X := s.secondMean) (e := s.q) hν hcut hη hr hr₀
    (by norm_num : |(1:ℝ)| ≤ 1) (fun i => (s.deposited i).2)
    (fun _ _ => le_add_of_nonneg_left (abs_nonneg _))
  refine (hx.prodMk_nhds hy).congr fun i => ?_
  rw [depositFactor_flow]
  ext <;> simp [firstMean,secondMean,mul_comm]


end Run
end PlacementProofs.After
end
