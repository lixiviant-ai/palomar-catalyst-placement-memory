module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Function.EssSup

@[expose] public section

open MeasureTheory Filter Real Set
open scoped Topology

namespace PlacementProofs
noncomputable section

/-- The unit interval, with Lebesgue measure and a pointwise seed cap. -/
def IntervalSeed (ε : ℝ) (f : ℝ → ℝ) : Prop :=
  IntervalIntegrable f volume 0 1 ∧
  (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x ∧ f x ≤ ε⁻¹) ∧ (∫ x in (0 : ℝ)..1, f x) = 1

def firstCosine (x : ℝ) := √2 * cos (π * x)
def firstCoefficient (f : ℝ → ℝ) := ∫ x in (0 : ℝ)..1, f x * firstCosine x
def leftLayer (ε : ℝ) := {x : ℝ | x ≤ ε}.indicator (fun _ => ε⁻¹)
def reflected (f : ℝ → ℝ) (x : ℝ) := f (1-x)
def sharpCoefficient (ε : ℝ) := √2 * sin (π * ε) / (π * ε)

variable {ε : ℝ} {f : ℝ → ℝ}

theorem intervalSeed_of_measurable (hm : Measurable f)
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x ∧ f x ≤ ε⁻¹)
    (hi : (∫ x in (0 : ℝ)..1, f x) = 1) : IntervalSeed ε f := by
  refine ⟨?_, hb, hi⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable ε⁻¹ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  obtain ⟨h₁,h₂⟩ := hb x (Ioc_subset_Icc_self hx)
  rwa [Real.norm_eq_abs, abs_of_nonneg h₁]

theorem leftLayer_seed (he : 0 < ε) (he' : ε ≤ 1) : IntervalSeed ε (leftLayer ε) := by
  apply intervalSeed_of_measurable
  · exact measurable_const.indicator measurableSet_Iic
  · intro x _
    by_cases h : x ≤ ε <;> simp [leftLayer, Set.indicator, h, he.le]
  · unfold leftLayer
    rw [intervalIntegral.integral_indicator (show ε ∈ Icc (0 : ℝ) 1 from ⟨he.le, he'⟩),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_inv_cancel₀ he.ne']

theorem reflected_seed (hf : IntervalSeed ε f) : IntervalSeed ε (reflected f) := by
  refine ⟨?_, fun x hx => hf.2.1 _ ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩, ?_⟩
  · unfold reflected
    simpa using (hf.1.comp_sub_left 1).symm
  · unfold reflected
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero, hf.2.2]

theorem firstCoefficient_reflected (f : ℝ → ℝ) :
    firstCoefficient (reflected f) = -firstCoefficient f := by
  have h : ∀ x, reflected f x * firstCosine x = -(f (1-x) * firstCosine (1-x)) := by
    intro x
    simp [reflected, firstCosine, mul_sub, Real.cos_pi_sub]
  unfold firstCoefficient
  simp_rw [h]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left
    (fun x => f x * firstCosine x), sub_self, sub_zero]

theorem firstCoefficient_left (he : 0 < ε) (he' : ε ≤ 1) :
    firstCoefficient (leftLayer ε) = sharpCoefficient ε := by
  have h : ∀ x, leftLayer ε x * firstCosine x =
      {y : ℝ | y ≤ ε}.indicator (fun t => ε⁻¹ * firstCosine t) x := by
    intro x
    by_cases hx : x ≤ ε <;> simp [leftLayer, Set.indicator, hx]
  unfold firstCoefficient
  simp_rw [h]
  rw [intervalIntegral.integral_indicator (show ε ∈ Icc (0 : ℝ) 1 from ⟨he.le, he'⟩),
    intervalIntegral.integral_const_mul]
  unfold firstCosine sharpCoefficient
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left cos
    Real.pi_pos.ne', integral_cos, mul_zero, Real.sin_zero, sub_zero, smul_eq_mul]
  ring

private theorem firstCosine_anti : AntitoneOn firstCosine (Icc 0 1) := by
  intro x hx y hy hxy
  exact mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi
    (mul_nonneg pi_pos.le hx.1) (mul_le_of_le_one_right pi_pos.le hy.2)
    (mul_le_mul_of_nonneg_left hxy pi_pos.le)) (Real.sqrt_nonneg _)

theorem firstCoefficient_le (he : 0 < ε) (he' : ε ≤ 1) (hf : IntervalSeed ε f) :
    firstCoefficient f ≤ sharpCoefficient ε := by
  let g := leftLayer ε
  have hg := leftLayer_seed he he'
  let p := fun x => firstCosine x - firstCosine ε
  have hp : Continuous p := by unfold p firstCosine; fun_prop
  have h : (∫ x in (0 : ℝ)..1, f x * p x) ≤ ∫ x in (0 : ℝ)..1, g x * p x := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (hf.1.mul_continuousOn hp.continuousOn) (hg.1.mul_continuousOn hp.continuousOn) ?_
    intro x hx
    by_cases h : x ≤ ε
    · have h₁ : f x ≤ g x := by simpa [g, leftLayer, Set.indicator, h] using (hf.2.1 x hx).2
      exact mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr (firstCosine_anti hx ⟨he.le, he'⟩ h))
    · have h₁ : g x ≤ f x := by simpa [g, leftLayer, Set.indicator, h] using (hf.2.1 x hx).1
      exact mul_le_mul_of_nonpos_right h₁ (sub_nonpos.mpr
        (firstCosine_anti ⟨he.le,he'⟩ hx (le_of_not_ge h)))
  have aux (u : ℝ → ℝ) (hu : IntervalSeed ε u) :
      (∫ x in (0 : ℝ)..1, u x * p x) = firstCoefficient u - firstCosine ε := by
    simp only [p, mul_sub]
    rw [intervalIntegral.integral_sub
      (hu.1.mul_continuousOn (show Continuous firstCosine by unfold firstCosine; fun_prop).continuousOn)
      (hu.1.mul_const _), intervalIntegral.integral_mul_const, hu.2.2, one_mul]
    rfl
  rw [aux f hf, aux g hg, firstCoefficient_left he he'] at h
  linarith

/-- Exact signed range bounds, with explicit maximizer and minimizer. -/
theorem interval_extremizers (he : 0 < ε) (he' : ε ≤ 1) :
    (∀ f, IntervalSeed ε f → |firstCoefficient f| ≤ sharpCoefficient ε) ∧
    (IntervalSeed ε (leftLayer ε) ∧ firstCoefficient (leftLayer ε) = sharpCoefficient ε) ∧
    (IntervalSeed ε (reflected (leftLayer ε)) ∧
      firstCoefficient (reflected (leftLayer ε)) = -sharpCoefficient ε) := by
  have hg := leftLayer_seed he he'
  have h := firstCoefficient_left he he'
  refine ⟨fun f hf => abs_le.mpr ⟨?_, firstCoefficient_le he he' hf⟩, ⟨hg,h⟩,
    ⟨reflected_seed hg, by rw [firstCoefficient_reflected, h]⟩⟩
  have hl := firstCoefficient_le he he' (reflected_seed hf)
  rw [firstCoefficient_reflected] at hl
  linarith

theorem sharpCoefficient_limit : Tendsto sharpCoefficient (𝓝[>] 0) (𝓝 (√2)) := by
  have h : Continuous (fun e : ℝ => √2 * Real.sinc (π * e)) :=
    continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul continuous_id))
  have ht := h.continuousAt (x := 0) |>.continuousWithinAt (s := Ioi 0)
  change Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (√2 * Real.sinc (π * 0))) at ht
  simp only [mul_zero, Real.sinc_zero, mul_one] at ht
  refine Tendsto.congr' ?_ ht
  filter_upwards [self_mem_nhdsWithin] with e he
  change 0 < e at he
  simp [sharpCoefficient, Real.sinc_of_ne_zero (mul_pos pi_pos he).ne', mul_div_assoc]

theorem sharpCoefficient_sq_limit :
    Tendsto (fun e => sharpCoefficient e ^ 2) (𝓝[>] 0) (𝓝 2) := by
  simpa using sharpCoefficient_limit.pow 2

section GeneralDomain

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {ψ : X → ℝ} {a M : ℝ}

/-- Spatial averaging uses a probability measure. -/
def CappedSeed (μ : Measure X) (ε : ℝ) (u : X → ℝ) : Prop :=
  Integrable u μ ∧ (∀ᵐ x ∂μ, 0 ≤ u x ∧ u x ≤ ε⁻¹) ∧ (∫ x, u x ∂μ) = 1

def attainable (μ : Measure X) (ψ : X → ℝ) (ε : ℝ) : Set ℝ :=
  {v | ∃ u, CappedSeed μ ε u ∧ v = |∫ x, u x * ψ x ∂μ|}

omit [IsProbabilityMeasure μ] in
private theorem overlap_le (hb : ∀ᵐ x ∂μ, |ψ x| ≤ M) {v : ℝ}
    (hv : v ∈ attainable μ ψ ε) : v ≤ M := by
  obtain ⟨u, hu, rfl⟩ := hv
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h : ∀ᵐ x ∂μ, ‖u x * ψ x‖ ≤ u x * M := by
    filter_upwards [hu.2.1, hb] with x hx hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1]
    exact mul_le_mul_of_nonneg_left hy hx.1
  have hi := hu.1.mul_const M
  have h' := integral_mono_of_nonneg (ae_of_all μ (fun x => norm_nonneg (u x * ψ x))) hi h
  rwa [integral_mul_const, hu.2.2, one_mul] at h'

private theorem supported_seed (hm : Measurable ψ) (hb : ∀ᵐ x ∂μ, |ψ x| ≤ M)
    {s : Set X} (hs : MeasurableSet s) (hp : 0 < μ.real s)
    (h : ∀ x ∈ s, a ≤ ψ x) (he : 0 < ε) (he' : ε ≤ μ.real s) :
    ∃ u, u = s.indicator (fun _ => (μ.real s)⁻¹) ∧ CappedSeed μ ε u ∧ a ≤ ∫ x, u x * ψ x ∂μ := by
  let u := s.indicator (fun _ => (μ.real s)⁻¹)
  have hu : CappedSeed μ ε u := by
    refine ⟨(integrable_const _).indicator hs, ae_of_all μ fun x => ?_, ?_⟩
    · by_cases hx : x ∈ s
      · simp only [u, Set.indicator_of_mem hx]
        exact ⟨by positivity, inv_anti₀ he he'⟩
      · simp [u, hx, he.le]
    · unfold u
      rw [integral_indicator_const _ hs, smul_eq_mul, mul_inv_cancel₀ hp.ne']
  refine ⟨u, rfl, hu, ?_⟩
  have hi : Integrable (fun x => u x * ψ x) μ := by
    refine (hu.1.mul_const M).mono' (hu.1.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
    filter_upwards [hu.2.1, hb] with x hx hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1]
    exact mul_le_mul_of_nonneg_left hy hx.1
  have hle : ∀ᵐ x ∂μ, u x * a ≤ u x * ψ x := by
    filter_upwards [hu.2.1] with x hx
    by_cases hmem : x ∈ s
    · exact mul_le_mul_of_nonneg_left (h x hmem) hx.1
    · simp [u, hmem]
  have h' := integral_mono_ae (hu.1.mul_const a) hi hle
  rwa [integral_mul_const, hu.2.2, one_mul] at h'

private theorem extremal_side (ha : a < essSup (fun x => |ψ x|) μ) :
    0 < μ.real {x | a < ψ x} ∨ 0 < μ.real {x | a < -ψ x} := by
  by_contra! h
  have h₁ : ∀ᵐ x ∂μ, ψ x ≤ a := by
    rw [ae_iff]
    simpa only [not_le] using (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
      (le_antisymm h.1 measureReal_nonneg)
  have h₂ : ∀ᵐ x ∂μ, -ψ x ≤ a := by
    rw [ae_iff]
    simpa only [not_le] using (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
      (le_antisymm h.2 measureReal_nonneg)
  refine ha.not_ge (essSup_le_of_ae_le a ?_
    (isCoboundedUnder_le_of_le (ae μ) (fun x => abs_nonneg (ψ x))))
  filter_upwards [h₁,h₂] with x hx hy
  exact abs_le.mpr ⟨neg_le.mp hy, hx⟩

/-- The absolute first-mode supremum converges to the essential supremum.
The proof also works on domains with atoms, since only the upper cap matters. -/
theorem domain_extremum (hm : Measurable ψ) (hb : ∀ᵐ x ∂μ, |ψ x| ≤ M) :
    Tendsto (fun ε => sSup (attainable μ ψ ε)) (𝓝[>] 0)
      (𝓝 (essSup (fun x => |ψ x|) μ)) := by
  have hub : ∀ᵐ x ∂μ, |ψ x| ≤ essSup (fun x => |ψ x|) μ := ae_le_essSup ⟨M,hb⟩
  have hne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (attainable μ ψ ε).Nonempty := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with ε he he'
    change 0 < ε at he
    change ε < 1 at he'
    refine ⟨_, fun _ => 1, ⟨integrable_const _, ae_of_all μ fun _ => ?_, by simp⟩, rfl⟩
    exact ⟨zero_le_one, (one_le_inv₀ he).mpr he'.le⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb' => ?_⟩
  · obtain ⟨c,hac,hc⟩ := exists_between ha
    have hbdd : ∀ ε, BddAbove (attainable μ ψ ε) := fun ε => ⟨M, fun _ => overlap_le hb⟩
    rcases extremal_side hc with hp | hp
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)]
        with ε he he'
      obtain ⟨u,_,hu,h⟩ := supported_seed hm hb (measurableSet_lt measurable_const hm) hp
        (fun _ hx => le_of_lt hx) he (le_of_lt he')
      exact hac.trans_le ((h.trans (le_abs_self _)).trans
        (le_csSup (hbdd ε) ⟨u,hu,rfl⟩))
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)]
        with ε he he'
      have hn : ∀ᵐ x ∂μ, |-ψ x| ≤ M := by simpa using hb
      obtain ⟨u,_,hu,h⟩ := supported_seed (ψ := fun x => -ψ x) hm.neg hn
        (measurableSet_lt measurable_const hm.neg) hp (fun _ hx => le_of_lt hx) he (le_of_lt he')
      simp only [mul_neg, integral_neg] at h
      exact hac.trans_le ((h.trans (neg_le_abs _)).trans
        (le_csSup (hbdd ε) ⟨u,hu,rfl⟩))
  · filter_upwards [hne] with ε hε
    exact (csSup_le hε (fun _ => overlap_le hub)).trans_lt hb'

theorem domain_extremum_sq (hm : Measurable ψ) (hb : ∀ᵐ x ∂μ, |ψ x| ≤ M) :
    Tendsto (fun ε => (sSup (attainable μ ψ ε)) ^ 2) (𝓝[>] 0)
      (𝓝 ((essSup (fun x => |ψ x|) μ) ^ 2)) :=
  (domain_extremum hm hb).pow 2

/-- A real coordinate with null level sets can cut any measurable set to size. -/
theorem slice_to_mass {r : X → ℝ} (hr : Measurable r) (hrange : ∀ x, r x ∈ Ioo 0 1)
    (hnull : ∀ t, ∀ᵐ x ∂μ, r x ≠ t) {s : Set X} (hs : MeasurableSet s)
    (he : 0 < ε) (he' : ε ≤ μ.real s) :
    ∃ A ⊆ s, MeasurableSet A ∧ μ.real A = ε := by
  classical
  let cut := fun t : ℝ => s ∩ {x | r x < t}
  let F := fun t : ℝ => (cut t).indicator (fun _ => (1 : ℝ))
  have hcut (t : ℝ) : MeasurableSet (cut t) := hs.inter (measurableSet_lt hr measurable_const)
  have hc : Continuous (fun t => ∫ x, F t x ∂μ) := by
    refine continuous_iff_continuousAt.mpr fun t => continuousAt_of_dominated
      (F := F) (bound := fun _ => (1 : ℝ)) (Eventually.of_forall fun z =>
        (measurable_const.indicator (hcut z)).aestronglyMeasurable)
      (Eventually.of_forall fun z => ae_of_all μ fun x => ?_) (integrable_const _) ?_
    · by_cases hx : x ∈ cut z <;> simp [F,hx]
    · filter_upwards [hnull t] with x hx
      refine (continuousAt_const (y := F t x)).congr ?_
      rcases hx.lt_or_gt with h | h
      · filter_upwards [lt_mem_nhds h] with z hz
        change r x < z at hz
        simp [F,cut,Set.indicator,h,hz]
      · filter_upwards [gt_mem_nhds h] with z hz
        change z < r x at hz
        simp [F,cut,h.not_gt,hz.not_gt]
  have val (t : ℝ) : (∫ x, F t x ∂μ) = μ.real (cut t) := by
    rw [integral_indicator_const _ (hcut t), smul_eq_mul, mul_one]
  have h₀ : cut 0 = ∅ := by
    ext x
    simp [cut,(hrange x).1.not_gt]
  have h₁ : cut 1 = s := by
    ext x
    simp [cut,(hrange x).2]
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show ε ∈ Icc (∫ x, F 0 x ∂μ) (∫ x, F 1 x ∂μ) by
      rw [val, val, h₀, h₁, measureReal_empty]
      exact ⟨he.le,he'⟩)
  exact ⟨cut t, inter_subset_left, hcut t, (val t).symm.trans ht⟩

/-- In a continuous coordinate, saturated seeds alone approach the essential extremum. -/
theorem saturated_witness {r : X → ℝ} (hr : Measurable r) (hrange : ∀ x, r x ∈ Ioo 0 1)
    (hnull : ∀ t, ∀ᵐ x ∂μ, r x ≠ t) (hm : Measurable ψ) (hb : ∀ᵐ x ∂μ, |ψ x| ≤ M)
    (ha : a < essSup (fun x => |ψ x|) μ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ A : Set X, MeasurableSet A ∧ μ.real A = ε ∧
      CappedSeed μ ε (A.indicator (fun _ => ε⁻¹)) ∧
      a ≤ |∫ x, A.indicator (fun _ => ε⁻¹) x * ψ x ∂μ| := by
  classical
  rcases extremal_side ha with hp | hp
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)]
      with ε he he'
    obtain ⟨A,hA,hmA,hmass⟩ := slice_to_mass hr hrange hnull
      (measurableSet_lt measurable_const hm) he (le_of_lt he')
    subst ε
    obtain ⟨u,rfl,hu,h⟩ := supported_seed hm hb hmA he
      (fun _ hx => le_of_lt (hA hx)) he le_rfl
    exact ⟨A,hmA,rfl,hu,h.trans (le_abs_self _)⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)]
      with ε he he'
    obtain ⟨A,hA,hmA,hmass⟩ := slice_to_mass hr hrange hnull
      (measurableSet_lt measurable_const hm.neg) he (le_of_lt he')
    subst ε
    have hn : ∀ᵐ x ∂μ, |-ψ x| ≤ M := by simpa using hb
    obtain ⟨u,rfl,hu,h⟩ := supported_seed (ψ := fun x => -ψ x) hm.neg hn hmA he
      (fun _ hx => le_of_lt (hA hx)) he le_rfl
    simp only [mul_neg, integral_neg] at h
    exact ⟨A,hmA,rfl,hu,h.trans (neg_le_abs _)⟩

end GeneralDomain

end
end PlacementProofs
