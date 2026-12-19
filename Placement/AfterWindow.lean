module
public import Placement.AfterReadout


@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.After
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

namespace Run
variable {V : System Ω} (s : Run V)

def pick (φ : ℕ → ℕ) (h : Tendsto φ atTop atTop) : Run V where
  T := s.T ∘ φ
  k := s.k ∘ φ
  δ := s.δ ∘ φ
  f := s.f ∘ φ
  a := s.a ∘ φ
  b := s.b ∘ φ
  c := s.c ∘ φ
  shift := s.shift ∘ φ
  shifts := s.shifts.comp h
  start i := s.start (φ i)
  hshift i := s.hshift (φ i)
  peak i := s.peak (φ i)
  deviation i := s.deviation (φ i)
  modeBound i := s.modeBound (φ i)
  tests i := s.tests (φ i)
  m := s.m ∘ φ
  z := s.z ∘ φ
  time i := s.time (φ i)
  rate i := s.rate (φ i)
  size i := s.size (φ i)
  overlap i := s.overlap (φ i)
  grows := s.grows.comp h
  mixing := s.mixing.comp h
  experiment i := s.experiment (φ i)
  mild i := s.mild (φ i)
  regular i := s.regular (φ i)

def backZ (i : ℕ) (r : ℝ) := exp (s.k i*(s.T i-r)) * s.z i (s.T i-r)
def backM (i : ℕ) (r : ℝ) :=
  (s.meanA i (s.T i-r)/s.centerMass i, s.meanB i (s.T i-r)/s.centerMass i)

def coefficient (i : ℕ) := forwardKernel V.ν V.lag V.x (s.k i) (sub_nonneg.mpr V.order)
def prediction (i : ℕ) := s.coefficient i * (s.f i)^2
def transfer (i : ℕ) := finiteReturn V.x (s.k i) (s.T i) (s.backZ i) (s.p i) (s.qrow i) (s.backM i)


def centerR (i : ℕ) := returnScale (V.x-V.ν) (s.center i) (s.k i)

theorem signal_eq (hν : V.ν ≤ V.x) (i) :
    s.signal i = s.centerR i * exp ((V.x-s.k i)*s.shift i) * s.transfer i := by
  have h := shifted_feedback (u := s.meanA i) (v := s.meanB i) (p := s.p i) (q := s.qrow i)
    (z := s.z i) (s := s.shift i) hν (s.rate i) (s.start i)
    (by rw [sub_add_cancel]; exact (s.time i).le)
  rw [sub_add_cancel] at h
  exact h

theorem backZ_limit {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun i => s.backZ i r - s.f i * (gate V.ν (V.lag-r)*(1-gate V.ν (V.lag-r))))
      atTop (𝓝 0) := (s.lag_limits hr).2.2

def meanFactor (V : System Ω) := meanConstant V * (exp (-(V.ν*V.lag))+1)

theorem center_peak (hν : V.ν ≤ V.x) (hcut : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2) :
    ∀ᶠ i in atTop, s.peakMean i ≤ meanFactor V*s.centerMass i := by
  have ha : exp (-(V.ν*V.lag)) < exp (-(V.ν*V.lag))+1 := lt_add_one _
  filter_upwards [s.peak_bound hν hcut,(s.mass_ratio hν).eventually (ge_mem_nhds ha)] with i hi h
  have hk := K_pos V
  have hc := V.smooth
  have hg := V.growth
  have hm : 0 ≤ meanConstant V := by unfold meanConstant capBound; positivity
  unfold meanFactor
  rw [mul_assoc]
  exact hi.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ (s.centerMass_pos hν i)).mp h) hm)
theorem back_cont (i) : ContinuousOn (s.backZ i) (Ioc 0 (s.T i)) ∧
    ContinuousOn (s.backM i) (Ioc 0 (s.T i)) := by
  have ht : MapsTo (fun r => s.T i-r) (Ioc 0 (s.T i)) (Icc 0 (s.T i)) :=
    fun _ h => ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1.le⟩
  have hc : ContinuousOn (fun r => s.T i-r) (Ioc 0 (s.T i)) := by fun_prop
  have ha : ContinuousOn (s.meanA i) (Icc 0 (s.T i)) :=
    (testCLM V.μ 1).continuous.comp_continuousOn (s.mild i).contA
  have hb : ContinuousOn (s.meanB i) (Icc 0 (s.T i)) :=
    (testCLM V.μ 1).continuous.comp_continuousOn (s.mild i).contB
  constructor
  · exact (show ContinuousOn (fun r => exp (s.k i*(s.T i-r))) _ by fun_prop).mul
      ((s.experiment i).modeCont.comp hc ht)
  · exact ((ha.comp hc ht).div_const _).prodMk ((hb.comp hc ht).div_const _)

def windowBound (V : System Ω) := max ‖V.ψ‖ (max (gain V * ‖V.ψ‖) (2*meanFactor V))

theorem back_bound (hν : V.ν ≤ V.x) (hcut : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2) :
    ∀ᶠ i in atTop, ∀ r ∈ Ioc 0 (s.T i),
      |s.backZ i r| ≤ windowBound V ∧ amplitude (s.backM i r) ≤ windowBound V := by
  filter_upwards [s.center_peak hν hcut] with i hpeak
  intro r hr
  have ht : s.T i-r ∈ Icc 0 (s.T i) := ⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1.le⟩
  constructor
  · apply le_trans _ ((le_max_left _ _).trans (le_max_right _ _))
    have h0 := s.z_bound ht
    unfold backZ
    rw [abs_mul,abs_of_pos (exp_pos _)]
    apply (mul_le_mul_of_nonneg_left h0 (exp_pos _).le).trans
    unfold G heatDecay
    rw [exp_neg]
    have h1 := (heatCap_range V.n (zero_le_one.trans V.smooth) V.ν (s.T i)
      (s.rate i).le (s.T i-r)).2
    calc
      _ = gain V * ‖V.ψ‖ * heatCap V.n V.C V.ν (s.T i) (s.k i) (s.T i-r) := by
        field_simp
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (gain_pos V) (norm_nonneg _)) h1
  · apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
    have he := (s.mild i).meanMajorizes ht
    have h1 : |(s.backM i r).1| ≤ meanFactor V := by
      rw [backM,abs_div,abs_of_pos (s.centerMass_pos hν i)]
      exact (div_le_iff₀ (s.centerMass_pos hν i)).mpr (he.1.trans hpeak)
    have h2 : |(s.backM i r).2| ≤ meanFactor V := by
      rw [backM,abs_div,abs_of_pos (s.centerMass_pos hν i)]
      exact (div_le_iff₀ (s.centerMass_pos hν i)).mpr (he.2.trans hpeak)
    have h3 := (abs_nonneg _).trans h1
    rw [amplitude,Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    nlinarith [sq_le_sq.mpr (h1.trans (le_abs_self _)),sq_le_sq.mpr (h2.trans (le_abs_self _))]


theorem transfer_limit (hν : V.ν ≤ V.x) (hcut : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2)
    {η : ℝ} (hη : 0 < η) (hr : ∀ᶠ i in atTop, η ≤ s.R i) :
    Tendsto (fun i => s.transfer i - s.prediction i) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (s.back_bound hν hcut)
  let φ := fun i : ℕ => i+N
  have ht : Tendsto φ atTop atTop := tendsto_add_atTop_nat N
  have hf (i) : |s.f (φ i)| ≤ windowBound V :=
    (s.overlap _).trans (le_max_left _ _)
  have hk (i) : s.k (φ i) ∈ Icc 0 (V.x-V.ν/2) :=
    ⟨(s.rate _).le, by linarith [hcut (φ i)]⟩
  have hl := return_limit (s := V.lag) (Z := s.backZ ∘ φ) (M := s.backM ∘ φ)
    (p := s.p ∘ φ) (q := s.qrow ∘ φ) (f := s.f ∘ φ) (g := s.f ∘ φ)
    (A := s.past ∘ φ) (b := s.k ∘ φ) (T := s.T ∘ φ)
    V.growth (sub_nonneg.mpr V.order) (half_pos V.growth) (s.grows.comp ht) hk
    (fun i => ⟨hf i,hf i⟩) (fun i => s.past_cont (φ i))
    (fun i t _ => s.past_range (φ i) t) (fun _ h => (s.past_lag h).comp ht)
    (fun i => s.dual (φ i)) (fun i => s.back_cont (φ i))
    (fun i => hN _ (Nat.le_add_left N i))
    (fun _ h => (s.backZ_limit h.le).comp ht)
    (fun _ h => (s.centered_mean hν hcut hη hr h.le).comp ht)
  apply (tendsto_add_atTop_iff_nat N).mp
  refine hl.congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply,φ,transfer,prediction,coefficient,pow_two]
  ring


theorem return_ratio (hν : V.ν ≤ V.x) {b : ℝ} (hb : Tendsto s.k atTop (𝓝 b)) :
    Tendsto (fun i => s.R i / s.centerR i) atTop (𝓝 (exp ((V.x-V.ν-b)*V.lag))) := by
  have ha := (s.mass_ratio hν).mul
    ((continuous_exp.tendsto _).comp ((hb.const_sub V.x).mul s.shifts))
  rw [← exp_add,show -(V.ν*V.lag)+(V.x-b)*V.lag = (V.x-V.ν-b)*V.lag by ring] at ha
  refine ha.congr fun i => ?_
  simp only [Function.comp_apply,R,centerR,← depositLength_scale hν (s.rate i),mass,centerMass]
  rw [show (V.x-s.k i)*s.shift i = (V.x-s.k i)*s.T i-(V.x-s.k i)*s.center i by
    unfold center; ring, exp_sub]
  exact div_mul_div_comm _ _ _ _

theorem signal_estimate (hν : V.ν ≤ V.x) (hcut : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2) :
    ∀ᶠ i in atTop, |s.signal i| ≤ 6*‖V.ψ‖*gain V*(meanConstant V*capBound V*s.R i) := by
  filter_upwards [s.ready] with i hi
  have h := (bounded_rate_growth hi.time V.growth hν (s.rate i) (hcut i)
    (s.g_cont i) (fun t _ => s.g_pos i t) hi.exp hi.cap (K_pos V)
    (s.mean_pos i) (s.absorbed hi).2).2
  exact (s.signal_bound (i := i)).trans
    (mul_le_mul_of_nonneg_left h (mul_nonneg (by positivity) (gain_pos V)))


def weight (i : ℕ) := s.centerR i / (1+s.centerR i)

theorem Rpos (hν : V.ν ≤ V.x) (i) : 0 < s.centerR i :=
  returnScale_pos (sub_nonneg.mpr hν) (s.start i) (s.rate i)

theorem weight_range (hν : V.ν ≤ V.x) (i) : s.weight i ∈ Icc 0 1 := by
  have hp := s.Rpos hν i
  exact ⟨div_nonneg hp.le (by positivity),div_le_one_of_le₀ (by linarith) (by positivity)⟩

theorem expansion_converging (hν : V.ν ≤ V.x) (hcut : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2)
    {b w a : ℝ} (hb : Tendsto s.k atTop (𝓝 b)) (hbx : b < V.x)
    (hw : Tendsto s.weight atTop (𝓝 w)) (hw0 : 0 ≤ w)
    (hf : Tendsto s.f atTop (𝓝 a)) :
    Tendsto (fun i => (s.U i - baseline V -
      exp ((V.x-s.k i)*V.lag)*s.coefficient i*s.f i^2*s.centerR i)/(1+s.centerR i))
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun i => 1/(1+s.centerR i)) atTop (𝓝 (1-w)) := by
    refine (hw.const_sub 1).congr fun i => ?_
    have hp := s.Rpos hν i
    unfold weight
    field_simp
    ring
  have hr : Tendsto (fun i => s.R i/(1+s.centerR i)) atTop
      (𝓝 (exp ((V.x-V.ν-b)*V.lag)*w)) := by
    refine ((s.return_ratio hν hb).mul hw).congr fun i => ?_
    exact div_mul_div_cancel₀ (s.Rpos hν i).ne'
  have hp := (s.direct_limit.sub_const (baseline V)).mul hinv
  rw [sub_self,zero_mul] at hp
  have he : Tendsto (fun i => s.remainder i/(1+s.centerR i)) atTop (𝓝 0) := by
    have h := (s.bounded_remainder hν hcut).mul (hinv.add hr)
    rw [zero_mul] at h
    refine h.congr fun i => ?_
    have hr' := returnScale_pos (sub_nonneg.mpr hν) (s.time i) (s.rate i)
    rw [← add_div,div_mul_div_cancel₀ (by unfold R; positivity : 1+s.R i ≠ 0)]
  have hpred : Tendsto s.prediction atTop
      (𝓝 (forwardKernel V.ν V.lag V.x b (sub_nonneg.mpr V.order)*a^2)) :=
    ((forwardKernel_continuousAt V.lag V.growth (sub_nonneg.mpr V.order)
      hbx).tendsto.comp hb).mul (hf.pow 2)
  have ha := (continuous_exp.tendsto _).comp ((hb.const_sub V.x).mul_const V.lag)
  have hs : Tendsto (fun i => s.signal i/(1+s.centerR i)) atTop
      (𝓝 (exp ((V.x-b)*V.lag)*(forwardKernel V.ν V.lag V.x b
        (sub_nonneg.mpr V.order)*a^2)*w)) := by
    rcases hw0.eq_or_lt with hwz|hwp
    · rw [← hwz,mul_zero]
      have hbound := hr.const_mul (6*‖V.ψ‖*gain V*(meanConstant V*capBound V))
      rw [← hwz,mul_zero,mul_zero] at hbound
      refine squeeze_zero_norm' ?_ hbound
      filter_upwards [s.signal_estimate hν hcut] with i hi
      have hc := s.Rpos hν i
      rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < 1+s.centerR i)]
      apply (div_le_div_of_nonneg_right hi (by positivity : 0 ≤ 1+s.centerR i)).trans_eq
      ring
    · have hh := mul_pos (exp_pos ((V.x-V.ν-b)*V.lag)) hwp
      have hl : ∀ᶠ i in atTop, exp ((V.x-V.ν-b)*V.lag)*w/2 ≤ s.R i := by
        filter_upwards [hr.eventually (le_mem_nhds (half_lt_self hh))] with i hi
        have hc := s.Rpos hν i
        have hr' : 0 < s.R i := returnScale_pos (sub_nonneg.mpr hν) (s.time i) (s.rate i)
        exact hi.trans (div_le_self hr'.le (by linarith))
      have ht := (s.transfer_limit hν hcut (half_pos hh) hl).add hpred
      simp only [sub_add_cancel,zero_add] at ht
      have hu := (continuous_exp.tendsto _).comp ((hb.const_sub V.x).mul s.shifts)
      refine ((hu.mul ht).mul hw).congr fun i => ?_
      rw [s.signal_eq hν]
      simp only [weight,Function.comp_apply]
      ring
  have hz := ((he.add hp).add hs).sub ((ha.mul hpred).mul hw)
  rw [add_zero,zero_add,sub_self] at hz
  refine hz.congr fun i => ?_
  simp only [weight,Function.comp_apply,prediction,remainder]
  ring

/-- Expansion at a moving centered observation. The kernel is evaluated
at the limiting shift, and the return scale at the physical center. -/
theorem expansion (hν : V.ν ≤ V.x) (hcut : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2) :
    Tendsto (fun i => (s.U i - baseline V -
      exp ((V.x-s.k i)*V.lag)*s.coefficient i*s.f i^2*s.centerR i)/(1+s.centerR i))
      atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  have hc : IsCompact (Icc (0:ℝ) (V.x-V.ν/2) ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (-‖V.ψ‖) ‖V.ψ‖)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨⟨b,w,a⟩,hmem,j,hj,hlim⟩ := hc.tendsto_subseq
    (x := fun i => (s.k (φ i),s.weight (φ i),s.f (φ i))) (fun i =>
      ⟨⟨(s.rate _).le,by linarith [hcut (φ i)]⟩,s.weight_range hν _,abs_le.mp (s.overlap _)⟩)
  have hbx : b < V.x := by linarith [show b ≤ V.x-V.ν/2 from hmem.1.2,V.growth]
  exact ⟨j,(s.pick (φ ∘ j) (hφ.comp hj.tendsto_atTop)).expansion_converging hν
    (fun i => hcut _) hlim.fst_nhds hbx hlim.snd_nhds.fst_nhds hmem.2.1.1
      hlim.snd_nhds.snd_nhds⟩

end Run
end PlacementProofs.After
end
