module
public import Placement.Series

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology

namespace PlacementProofs.Series

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {V : System Ω} (s : Series V) {η r : ℝ}

def meanConstant (V : System Ω) :=
  K V * (1 + capBound V / exp (-(2*(V.x-V.ν)+V.ν/2)))

theorem mass_pos (hν : V.ν ≤ V.x) (i : ℕ) : 0 < s.mass i :=
  mul_pos (exp_pos _) (deposit_positive (add_nonneg (sub_nonneg.mpr hν) (s.rate i).le) (s.time i))

theorem peak_bound (hν : V.ν ≤ V.x) (hcut : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2) :
    ∀ᶠ i in atTop, s.peakMean i ≤ meanConstant V * s.mass i := by
  have hK : 0 ≤ K V := by
    have hc := V.contrast
    have hC := V.smooth
    have hm := V.gap
    have hx := V.growth
    unfold K absorptionCost meanCost reinsertionCost weightedCost sourceCost spatialCost
      fluctuationCost capBound
    positivity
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
  have hc := V.contrast
  have hK : 0 ≤ meanCost V.ν V.δ₀ ‖V.ψ‖ := by unfold meanCost; positivity
  have hbound := ((s.decay.const_mul (Jcost V * capBound V)).add s.physical_zero).abs
  simp only [mul_zero, add_zero, abs_zero] at hbound
  refine residual_ratio (B := capBound V) (K := fun _ => meanCost V.ν V.δ₀ ‖V.ψ‖)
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

def modeCost (V : System Ω) :=
  V.ν*spatialCost V.n V.C V.ν V.M*‖V.ψ‖*spatialCost V.n V.C V.ν V.M

theorem mode_uniform {i : ℕ} (hi : s.Ready i) {t : ℝ} (ht : t ∈ Icc 0 (s.T i)) :
    |s.scaled i t - s.f i * exp (-(2*V.ν*s.accrued i t))| ≤ modeCost V * s.I i := by
  have hc := zero_le_one.trans V.smooth
  have hν := V.growth
  have hm := V.gap
  have hD : 0 ≤ spatialCost V.n V.C V.ν V.M := by unfold spatialCost fluctuationCost; positivity
  have h := (s.experiment i).tests V.dim V.smooth V.growth (s.rate i) V.gap V.centered hi.mix hi.rem
  have sub := Ioo_subset_Ioo (le_refl (0:ℝ)) ht.2
  have sub' := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  apply (harmonic_bound ht.1 hc V.growth (s.rate i) hD (norm_nonneg V.ψ)
    (h.meanCont.mono sub') (h.modeCont.mono sub')
    (fun r hr => h.meanNonneg r (sub hr)) h.initialMode
    (fun r hr => h.modeRate r (sub hr)) h.testMeas h.testBound
    (fun r hr => h.integrable r (sub hr)) (fun r hr => h.peak r (sub hr))
    (fun r hr => h.mass r (sub hr))).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤
    V.ν*spatialCost V.n V.C V.ν V.M*‖V.ψ‖*spatialCost V.n V.C V.ν V.M)
  exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall fun r => mul_nonneg (s.g_pos i r) (exp_pos _).le)
    (heatDecay_integrable V.n hc V.ν _ (s.rate i).le _ _)


def firstMean (i : ℕ) (t : ℝ) := average V.μ (s.a i t)
def secondMean (i : ℕ) (t : ℝ) := average V.μ (s.b i t)

theorem deposited (i : ℕ) :
    ForcedDeposit (s.firstMean i) (s.firstMean i-s.secondMean i) (s.accrued i) (s.scaled i)
      (s.e i) (s.e i-s.q i) (s.m i) (-1) V.ν (V.x-V.ν+s.k i) (s.T i) ∧
    ForcedDeposit (s.secondMean i) (s.firstMean i-s.secondMean i) (s.accrued i) (s.scaled i)
      (s.q i) (s.e i-s.q i) (s.m i) 1 V.ν (V.x-V.ν+s.k i) (s.T i) :=
  (s.experiment i).forcedDeposit V.centered (s.time i).le (s.mild i).contA (s.mild i).contB
    (s.error_cont i).1 (s.error_cont i).2

theorem accrued_segment (i : ℕ) {u t : ℝ} (ht : t ∈ Icc 0 (s.T i)) (hu : u ∈ Icc 0 t) :
    0 ≤ s.accrued i u ∧ s.accrued i u ≤ s.accrued i t ∧
    s.accrued i u ≤ exp (V.ν*(u-s.T i))/V.ν := by
  have h := (s.experiment i).exposureSegment (s.time i) V.growth
    (show u ∈ Icc 0 (s.T i) from ⟨hu.1,hu.2.trans ht.2⟩) (left_mem_Icc.mpr hu.1)
  simp only [intervalIntegral.integral_same, sub_zero] at h
  exact ⟨h.1,sub_nonneg.mp ((s.experiment i).exposureSegment (s.time i) V.growth ht hu).1,h.2⟩

private theorem centered_component (hν : V.ν ≤ V.x) (hcut : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2)
    (hη : 0 < η) (hr : ∀ᶠ i in atTop, η ≤ s.R i) (hr₀ : 0 ≤ r)
    {X e : ℕ → ℝ → ℝ} {σ : ℝ} (hσ : |σ| ≤ 1)
    (h : ∀ i, ForcedDeposit (X i) (s.firstMean i-s.secondMean i) (s.accrued i) (s.scaled i)
      (e i) (s.e i-s.q i) (s.m i) σ V.ν (V.x-V.ν+s.k i) (s.T i))
    (he : ∀ i t, |e i t| ≤ |s.e i t| + |s.q i t|) :
    Tendsto (fun i => X i (s.T i-r)/s.mass i -
      depositFactor σ (exposure V.ν (0-r))*s.f i) atTop (𝓝 0) := by
  have ht : ∀ᶠ i in atTop, s.T i-r ∈ Icc 0 (s.T i) := by
    filter_upwards [s.grows.eventually (eventually_ge_atTop r)] with i hi
    exact ⟨sub_nonneg.mpr hi,sub_le_self _ hr₀⟩
  have hacc : Tendsto (fun i => s.accrued i (s.T i-r)) atTop (𝓝 (exposure V.ν (0-r))) := by
    have ht' : ∀ᶠ i in atTop, s.T i + (0-r) ∈ Icc 0 (s.T i) := by
      simpa only [zero_sub,← sub_eq_add_neg] using ht
    have ha := (vessel_activation V.dim V.smooth V.growth V.gap V.centered
      s.rate s.time s.grows s.mixing ht' tendsto_const_nhds s.overlap s.experiment).1
    simpa only [accrued,zero_sub,← sub_eq_add_neg] using ha
  have hres : Tendsto (fun i => depositResidual (1/V.ν) (s.T i) (e i) (s.e i-s.q i) /
      s.mass i) atTop (𝓝 0) := by
    refine squeeze_zero (fun i => div_nonneg ?_ (s.mass_pos hν i).le)
      (fun i => div_le_div_of_nonneg_right ?_ (s.mass_pos hν i).le) (s.err_ratio hν hcut hη hr)
    · have hn := V.growth
      exact intervalIntegral.integral_nonneg (s.time _).le (fun _ _ => by positivity)
    · have hx := (h i).contE
      have hy := (h i).contQ
      obtain ⟨h₁,h₂⟩ := s.error_cont i
      apply intervalIntegral.integral_mono_on (s.time i).le
        ((hx.abs.add (continuousOn_const.mul hy.abs)).intervalIntegrable_of_Icc (s.time i).le)
        (((h₁.abs.add h₂.abs).add (continuousOn_const.mul hy.abs)).intervalIntegrable_of_Icc
          (s.time i).le)
      exact fun t _ => add_le_add (he i t) le_rfl
  obtain ⟨N,hN⟩ := eventually_atTop.mp (s.ready.and (s.grows.eventually (eventually_gt_atTop r)))
  have hσ' := tendsto_add_atTop_nat N
  have aux (i : ℕ) := hN (i+N) (Nat.le_add_left _ _)
  have hz := s.decay.const_mul (modeCost V)
  rw [mul_zero] at hz
  apply (tendsto_add_atTop_iff_nat N).mp
  exact centered_deposit_limit (time := fun i => s.T (i+N))
    (stop := fun i => s.T (i+N)-r) (rate := fun i => V.x-V.ν+s.k (i+N))
    (mean := fun i => X (i+N)) (diff := fun i => s.firstMean (i+N)-s.secondMean (i+N))
    (acc := fun i => s.accrued (i+N)) (mode := fun i => s.scaled (i+N))
    (rem := fun i => e (i+N)) (remD := fun i => s.e (i+N)-s.q (i+N))
    (cat := fun i => s.m (i+N)) (err := fun i => modeCost V * s.I (i+N))
    V.growth (s.grows.comp hσ') (fun i => sub_pos.mpr (aux i).2)
    (fun i => sub_le_self _ hr₀)
    (show Tendsto (fun i => s.T (i+N)-r-s.T (i+N)) atTop (𝓝 (0-r)) by
      simpa only [sub_right_comm (s.T _) r, sub_self] using
        (tendsto_const_nhds (x := 0-r) (f := (atTop : Filter ℕ))))
    (fun i => add_nonneg (sub_nonneg.mpr hν) (s.rate _).le) hσ
    (fun i => s.overlap (i+N)) (fun i => h (i+N))
    (fun i _ hu => s.accrued_segment _ ⟨(sub_pos.mpr (aux i).2).le, sub_le_self _ hr₀⟩ hu)
    (fun i _ ht' => s.mode_uniform (aux i).1 ht')
    (hacc.comp hσ') (hz.comp hσ') (hres.comp hσ')

/-- The deposited mean for each fixed nonnegative lag. The seed overlap is
allowed to oscillate, so convergence is stated for the difference. -/
theorem centered_mean (hν : V.ν ≤ V.x) (hcut : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2)
    (hη : 0 < η) (hr : ∀ᶠ i in atTop, η ≤ s.R i) (hr₀ : 0 ≤ r) :
    Tendsto (fun i =>
      (average V.μ (s.a i (s.T i-r))/s.mass i, average V.μ (s.b i (s.T i-r))/s.mass i) -
      s.f i • reactionFlow (exposure V.ν (0-r)) (reaction (1,0))) atTop (𝓝 0) := by
  have hx := s.centered_component (X := s.firstMean) (e := s.e) hν hcut hη hr hr₀
    (by norm_num : |(-1:ℝ)| ≤ 1) (fun i => (s.deposited i).1)
    (fun _ _ => le_add_of_nonneg_right (abs_nonneg _))
  have hy := s.centered_component (X := s.secondMean) (e := s.q) hν hcut hη hr hr₀
    (by norm_num : |(1:ℝ)| ≤ 1) (fun i => (s.deposited i).2)
    (fun _ _ => le_add_of_nonneg_left (abs_nonneg _))
  refine (hx.prodMk_nhds hy).congr fun i => ?_
  rw [depositFactor_flow]
  ext <;> simp [firstMean,secondMean,mul_comm]

/-- Signed first-coordinate law at activation. -/
theorem signed_mean (hν : V.ν ≤ V.x) (hcut : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2)
    (hη : 0 < η) (hr : ∀ᶠ i in atTop, η ≤ s.R i) :
    Tendsto (fun i => average V.μ (s.a i (s.T i))/s.mass i +
      exp (-2*exposure V.ν 0)*(1+2*exposure V.ν 0)*s.f i) atTop (𝓝 0) := by
  have h := s.centered_component (X := s.firstMean) (e := s.e) hν hcut hη hr
    (le_refl (0:ℝ)) (by norm_num : |(-1:ℝ)| ≤ 1) (fun i => (s.deposited i).1)
    (fun _ _ => le_add_of_nonneg_right (abs_nonneg _))
  refine h.congr fun i => ?_
  simp only [firstMean,sub_zero,depositFactor]
  ring

end PlacementProofs.Series
end
