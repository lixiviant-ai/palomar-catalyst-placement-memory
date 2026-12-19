module
public import Placement.Vessel
public import Placement.Homogeneous

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {C M ν x y T k δ a₀ : ℝ} {L : C(Ω,ℝ) → C(Ω,ℝ)}
  {P : ℝ → C(Ω,ℝ) → C(Ω,ℝ)} {ψ : C(Ω,ℝ)} {a b c : ℝ → C(Ω,ℝ)}
  {H : ℝ → Ω → ℝ} {m z : ℝ → ℝ}

theorem Experiment.mean_bounds (h : Experiment μ n C M ν x y T k δ a₀ L P ψ a b c H m z)
    (ht : 0 < T) {t : ℝ} (ho : t ∈ Icc 0 T) : m t ∈ Icc 0 (exp (ν*(t-T))) := by
  have hs : IsClosed (Icc (0:ℝ) T) := isClosed_Icc
  have hc : IsClosed {r ∈ Icc 0 T | m r ∈ Icc 0 (exp (ν*(r-T)))} := by
    have h1 := hs.isClosed_le (continuousOn_const (c := (0:ℝ))) h.meanCont
    have h2 := hs.isClosed_le h.meanCont
      (show ContinuousOn (fun r => exp (ν*(r-T))) (Icc 0 T) by fun_prop)
    convert h1.inter h2 using 1
    ext r
    simp only [mem_ofPred_eq,mem_inter_iff,mem_Icc]
    tauto
  have ht' : t ∈ closure (Ioo 0 T) := by rwa [closure_Ioo ht.ne]
  suffices he : Ioo 0 T ⊆ {r ∈ Icc 0 T | m r ∈ Icc 0 (exp (ν*(r-T)))} from
    (closure_minimal he hc ht').2
  intro r hr
  refine ⟨Ioo_subset_Icc_self hr,?_⟩
  obtain ⟨g,hg,he⟩ := h.heat.sink r ⟨hr.1,hr.2.le⟩
  obtain ⟨hi,hh,_⟩ := h.heat.heat r ⟨hr.1,hr.2.le⟩
  rw [h.mean r hr,← show average μ (c r) = moment μ 1 (c r) from rfl,average_eq]
  refine ⟨integral_nonneg (h.heat.positive r (Ioo_subset_Icc_self hr)),?_⟩
  have hv := integral_mono (field_integrable μ (c r)) (hi.const_mul (exp (ν*(r-T))))
    (fun u => by rw [he]; exact mul_le_mul_of_nonneg_left (sub_le_self _ (hg u)) (exp_pos _).le)
  simpa only [integral_const_mul,hh,mul_one] using hv

theorem Experiment.mean_gap (h : Experiment μ n C M ν x y T k δ a₀ L P ψ a b c H m z)
    (hn : 0 < n) (hC : 1 ≤ C) (hν : 0 < ν) (hM : 0 ≤ M)
    (hψ : moment μ ψ 1 = 0) (ht : 0 < T) (hk : 0 < k)
    (hξ : 1 ≤ k*T) (hrem : heatRemainder n C ν T ≤ 1) {r : ℝ} (hr : r ∈ Icc 0 T) :
    |flat ν T r - m r| ≤
      budget n C ν T k (ν*spatialCost n C ν M*1*spatialCost n C ν M) T := by
  have Ht := h.tests hn hC hν hk hM hψ hξ hrem
  have hD : 0 ≤ spatialCost n C ν M := by unfold spatialCost fluctuationCost; positivity
  have sub : Ioo 0 r ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl hr.2
  have cf : Continuous (flat ν T) :=
    continuous_iff_continuousAt.mpr (fun u => (flat_deriv hν ht u).continuousAt)
  have hx := mean_bound hr.1 (zero_le_one.trans hC) hν hk hD
    (h.meanCont.mono (Icc_subset_Icc le_rfl hr.2))
    cf.continuousOn (fun u hu => add_nonneg
      (div_nonneg (exp_pos _).le (add_pos (flat_denom hν ht) (exp_pos _)).le)
      (Ht.meanNonneg u (sub hu))) ((flat_initial ν T).trans h.traceMean.symm)
    (fun u hu => Ht.meanRate u (sub hu)) (fun u _ => flat_deriv hν ht u)
    (fun u hu => Ht.integrable u (sub hu)) (fun u hu => Ht.peak u (sub hu))
    (fun u hu => Ht.mass u (sub hu))
  simp only [scaleMode,zero_mul,exp_zero,one_div,inv_mul_eq_div] at hx
  have hp : 0 ≤ flat ν T r - m r := by
    simpa only [zero_mul] using (le_div_iff₀ (exp_pos _)).mp hx.1
  rw [abs_of_nonneg hp]
  have he : exp (ν*(r-T)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hν.le (sub_nonpos.mpr hr.2))
  apply (le_div_iff₀ (exp_pos (ν*(r-T))) |>.mpr
    (mul_le_of_le_one_right hp he)).trans
  apply hx.2.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
    (Eventually.of_forall fun u => mul_nonneg
      (heatCap_range n (zero_le_one.trans hC) ν T hk.le u).1 (exp_pos _).le)
    (heatDecay_integrable n (zero_le_one.trans hC) ν T hk.le _ _)

theorem flat_lag_limit {time : ℕ → ℝ} (hν : 0 < ν) (hT : Tendsto time atTop atTop)
    (r : ℝ) :
    Tendsto (fun i => flat ν (time i) (time i-r)) atTop (𝓝 (gate ν (0-r))) := by
  have he : Tendsto (fun i => exp (-ν*time i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (hT.const_mul_atTop hν)
  have hg : gate ν (0-r) = exp (ν*(-r)) / (1 + exp (ν*(-r))) := by
    unfold gate
    rw [zero_sub,neg_mul,exp_neg]
    field_simp
    ring
  rw [hg]
  simp only [flat,show ∀ t : ℝ, t-r-t = -r by intro t; ring]
  have hden := ((tendsto_const_nhds (x := (1:ℝ))).sub he).add_const (exp (ν*(-r)))
  rw [sub_zero] at hden
  exact tendsto_const_nhds.div hden (by positivity)

theorem vessel_lag {time rate contrast coeff : ℕ → ℝ}
    {u v w : ℕ → ℝ → C(Ω,ℝ)} {profile : ℕ → ℝ → Ω → ℝ} {mean mode : ℕ → ℝ → ℝ}
    (hn : 0 < n) (hC : 1 ≤ C) (hν : 0 < ν) (hM : 0 ≤ M)
    (hψ : moment μ ψ 1 = 0) (hk : ∀ i, 0 < rate i) (ht : ∀ i, 0 < time i)
    (hT : Tendsto time atTop atTop) (hξ : Tendsto (fun i => rate i * time i) atTop atTop)
    (h : ∀ i, Experiment μ n C M ν x y (time i) (rate i) (contrast i) (coeff i)
      L P ψ (u i) (v i) (w i) (profile i) (mean i) (mode i)) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun i => mean i (time i-r)) atTop (𝓝 (gate ν (0-r))) := by
  let D := spatialCost n C ν M
  have hd : 0 ≤ D := by unfold D spatialCost fluctuationCost; positivity
  have hb := budget_zero hn (zero_le_one.trans hC) hν (D := ν*D*1*D)
    (by positivity) hk hT hξ (obs := time) (fun i => right_mem_Icc.mpr (ht i).le)
  have he : Tendsto (fun i => flat ν (time i) (time i-r) - mean i (time i-r)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hb
    filter_upwards [hT.eventually (eventually_ge_atTop r), hξ.eventually (eventually_ge_atTop 1),
      ((heatRemainder_zero hn C hν).comp hT).eventually (ge_mem_nhds zero_lt_one)]
      with i hit him hirem
    rw [Real.norm_eq_abs]
    exact (h i).mean_gap hn hC hν hM hψ (ht i) (hk i) him hirem
      ⟨sub_nonneg.mpr hit,sub_le_self _ hr⟩
  simpa only [sub_sub_cancel,sub_zero] using (flat_lag_limit hν hT r).sub he

end PlacementProofs



