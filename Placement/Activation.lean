module
public import Placement.Harmonic
public import Placement.Flat

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {n : ℕ} {C ν D P : ℝ}

/-- Data for the two scalar tests. The spatial bounds are the conclusions
of the fluctuation estimate. The tested evolution holds only at positive times. -/
structure CatalystTests (μ : Measure Ω) (n : ℕ) (C ν D P T k a : ℝ)
    (c z : ℝ → ℝ) (χ : ℝ → Ω → ℝ) (ψ : Ω → ℝ) : Prop where
  meanCont : ContinuousOn c (Icc 0 T)
  modeCont : ContinuousOn z (Icc 0 T)
  meanNonneg : ∀ r ∈ Ioo 0 T, 0 ≤ c r
  initialMean : c 0 = exp (-ν*T)
  initialMode : z 0 = exp (-ν*T)*a
  meanRate : ∀ r ∈ Ioo 0 T, HasDerivAt c (ν*(c r*(1-c r) - (∫ x, χ r x ^ 2 ∂μ))) r
  modeRate : ∀ r ∈ Ioo 0 T, HasDerivAt z ((ν-k-2*ν*c r)*z r -
      ν*(∫ x, χ r x ^ 2 * ψ x ∂μ)) r
  testMeas : AEStronglyMeasurable ψ μ
  testBound : ∀ᵐ x ∂μ, |ψ x| ≤ P
  integrable : ∀ r ∈ Ioo 0 T, Integrable (χ r) μ
  peak : ∀ r ∈ Ioo 0 T, ∀ᵐ x ∂μ, |χ r x| ≤ D * heatDecay n C ν T k r
  mass : ∀ r ∈ Ioo 0 T, ∫ x, |χ r x| ∂μ ≤ D * exp (ν*(r-T)) * exp (-(k*r))

theorem exposure_bound {T k a t : ℝ} {c z : ℝ → ℝ} {χ : ℝ → Ω → ℝ} {ψ : Ω → ℝ}
    (hC : 0 ≤ C) (hν : 0 < ν) (hD : 0 ≤ D) (hk : 0 < k) (ht : 0 < T)
    (ho : t ∈ Icc 0 T) (h : CatalystTests μ n C ν D P T k a c z χ ψ) :
    0 ≤ (∫ r in (0:ℝ)..t, flat ν T r) - (∫ r in (0:ℝ)..t, c r) ∧
      (∫ r in (0:ℝ)..t, flat ν T r) - (∫ r in (0:ℝ)..t, c r) ≤
        budget n C ν T k (ν*D*1*D) T / ν := by
  have hd : 0 ≤ ν*D*1*D := by positivity
  apply exposure_deficit hν ht ho (budget_nonneg hC hk.le hd ht.le)
    (h.meanCont.mono (Icc_subset_Icc le_rfl ho.2))
  intro r hr
  have hrT := hr.2.trans ho.2
  have sub : Ioo 0 r ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl hrT
  have cf : Continuous (flat ν T) :=
    continuous_iff_continuousAt.mpr (fun u => (flat_deriv hν ht u).continuousAt)
  have hx := mean_bound hr.1 hC hν hk hD (h.meanCont.mono (Icc_subset_Icc le_rfl hrT))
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
  exact intervalIntegral.integral_mono_interval le_rfl hr.1 hrT
    (Eventually.of_forall fun u => mul_nonneg
      (heatCap_range n hC ν T hk.le u).1 (exp_pos _).le)
    (heatDecay_integrable n hC ν T hk.le _ _)


/-- The centered harmonic limit for moving, bounded observations up to
activation. The sign and size of the initial overlap may change with i. -/
theorem activation_limit {T k a s : ℕ → ℝ} {u : ℝ} {c z : ℕ → ℝ → ℝ}
    {χ : ℕ → ℝ → Ω → ℝ} {ψ : Ω → ℝ}
    (hn : 0 < n) (hC : 0 ≤ C) (hν : 0 < ν) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (hk : ∀ i, 0 < k i) (ht : ∀ i, 0 < T i)
    (hT : Tendsto T atTop atTop) (hξ : Tendsto (fun i => k i*T i) atTop atTop)
    (ho : ∀ i, T i + s i ∈ Icc 0 (T i)) (hs : Tendsto s atTop (𝓝 u))
    (ha : ∀ i, |a i| ≤ P)
    (h : ∀ i, CatalystTests μ n C ν D P (T i) (k i) (a i) (c i) (z i) (χ i) ψ) :
    Tendsto (fun i => ∫ r in (0:ℝ)..T i+s i, c i r) atTop (𝓝 (exposure ν u)) ∧
    Tendsto (fun i => exp (k i * (T i+s i))*z i (T i+s i) -
      a i*(gate ν u*(1-gate ν u))) atTop (𝓝 0) := by
  have hb := (budget_zero hn hC hν (D := ν*D*1*D) (by positivity) hk hT hξ
    (obs := T) (fun i => right_mem_Icc.mpr (ht i).le)).div_const ν
  rw [zero_div] at hb
  have hd := fun i => exposure_bound hC hν hD (hk i) (ht i) (ho i) (h i)
  have hm := (centered_flat_limit hν ht hT hs).sub
    (squeeze_zero (fun i => (hd i).1) (fun i => (hd i).2) hb)
  simp only [sub_sub_cancel, sub_zero] at hm
  refine ⟨hm, ?_⟩
  let w := fun i => scaleMode ν (T i) (k i) (T i+s i) * z i (T i+s i)
  have he := budget_zero hn hC hν (D := ν*D*P*D) (by positivity) hk hT hξ ho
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

end PlacementProofs


