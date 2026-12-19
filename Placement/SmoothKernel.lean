module
public import Placement.GaussianBound
public import Placement.BoxAction
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.SmoothVessel
open KernelOperator GaussianBound

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℝ → Kernel Ω}
  {n : ℕ} {A b σ r₀ t : ℝ} {U : Set Ω}

/-- Input identities for the classical heat kernel. The dense interior,
local volume comparison and Gaussian inequality are recorded explicitly
in LocalEstimate. All times below are in the normalized coordinates. -/
structure Data (μ : Measure Ω) (K : ℝ → Kernel Ω) (U : Set Ω)
    (n : ℕ) (A b σ r₀ : ℝ) : Prop extends LocalEstimate μ K U n A b σ r₀ where
  pos : ∀ s > 0, ∀ x y, 0 < K s x y
  mass : ∀ s > 0, ∀ x, (∫ y, K s x y ∂μ) = 1
  symm : ∀ s > 0, ∀ x y, K s x y = K s y x
  restart : ∀ s > 0, ∀ u > 0, ∀ x y,
    K (s+u) x y = ∫ z, K s x z * K u z y ∂μ

namespace Data
variable (H : Data μ K U n A b σ r₀)
include H

omit [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure μ] in
private theorem gaussian_full (ht : 0 < t) (hu : t ≤ r₀^2/σ) (x y : Ω) :
    K t x y ≤ factor n A b σ * (t⁻¹)^((n:ℝ)/2) *
      exp (-(dist x y)^2/(8*(σ*t))) := by
  have ha := H.constant
  have hb := H.lower
  have hs := H.scale
  have hp := mul_pos hs ht
  have hr : σ*t ≤ r₀^2 := (le_div_iff₀' hs).mp hu
  have hv : √(σ*t) ∈ Ioc 0 r₀ :=
    ⟨Real.sqrt_pos.mpr hp,Real.sqrt_le_iff.mpr ⟨H.radius.le,hr⟩⟩
  induction x using H.dense.denseRange_val.induction_on with
  | hp => exact isClosed_le ((ContinuousMap.evalCLM ℝ (M := ℝ) y).continuous.comp
      (K t).continuous) (by fun_prop)
  | ih x =>
    induction y using H.dense.denseRange_val.induction_on with
    | hp => exact isClosed_le (K t x).continuous (by fun_prop)
    | ih y =>
      have hl := H.volume x x.property _ hv
      have hm := H.volume y y.property _ hv
      have h0 : 0 < b*√(σ*t)^n := by positivity
      have hd : b*√(σ*t)^n ≤ √(vol μ x (√(σ*t)) * vol μ y (√(σ*t))) := by
        have he := mul_le_mul hl hm h0.le (h0.le.trans hl)
        rw [← sq] at he
        exact (Real.sqrt_sq h0.le).symm.trans_le (Real.sqrt_le_sqrt he)
      apply (H.gaussian _ ht hr x x.property y y.property).trans
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      apply (div_le_div_of_nonneg_left ha.le h0 hd).trans_eq
      rw [Real.inv_rpow ht.le,show (n:ℝ)/2 = 1/2*(n:ℝ) by ring,
        Real.rpow_mul_natCast ht.le,← Real.sqrt_eq_rpow,Real.sqrt_mul hs.le,mul_pow,factor]
      ring

omit [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure μ] in
theorem away {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x y, δ ≤ dist x y → K s x y < ε := by
  have hs := H.scale
  have hl := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n:ℝ)/2)
    (δ^2/(8*σ)) (by positivity)).comp tendsto_inv_nhdsGT_zero
  have hg := hl.const_mul (factor n A b σ)
  rw [mul_zero] at hg
  filter_upwards [hg.eventually (gt_mem_nhds hε),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos (pow_pos H.radius 2) hs))]
      with s hu ht hsmall
  intro x y hxy
  have hsp : 0 < s := ht
  apply (H.gaussian_full hsp (le_of_lt hsmall) x y).trans_lt
  have hA := H.constant
  have hb := H.lower
  apply lt_of_le_of_lt _ hu
  simp only [Function.comp_def,← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold factor; positivity)
  apply Real.exp_le_exp.mpr
  field_simp
  exact neg_le_neg ((sq_le_sq₀ hδ.le dist_nonneg).mpr hxy)

theorem initial (v : C(Ω,ℝ)) :
    Tendsto (fun s => heatOperator μ K s v) (𝓝[>] 0) (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hq : 0 < ε/4 := by positivity
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous v.continuous)
    (ε/4) hq
  filter_upwards [H.away hδ (show 0 < ε/4/(2*‖v‖+1) by positivity),self_mem_nhdsWithin]
    with s hh hs
  have hsp : 0 < s := hs
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply (ContinuousMap.norm_le _ (half_pos he).le).mpr
  intro x
  rw [ContinuousMap.sub_apply,heatOperator,ite_eq_left hsp,KernelOperator.continuous_eval]
  have heq : v x = ∫ y, v x * K s x y ∂μ := by
    rw [integral_const_mul,H.mass s hsp,mul_one]
  have hi : Integrable (fun y => v y*K s x y) μ := field_integrable μ (v*K s x)
  conv_lhs => arg 1; rhs; rw [heq]
  rw [← integral_sub hi ((field_integrable μ (K s x)).const_mul (v x))]
  apply (norm_integral_le_of_norm_le
    (((field_integrable μ (K s x)).const_mul (ε/4)).add (integrable_const (ε/4))) _).trans_eq
  · simp [integral_add ((field_integrable μ (K s x)).const_mul _) (integrable_const _),
      integral_const_mul,H.mass s hsp]
    ring
  filter_upwards with y
  rw [← sub_mul,norm_mul,Real.norm_eq_abs (K s x y),abs_of_pos (H.pos s hsp x y)]
  rcases lt_or_ge (dist x y) δ with hlo | hhi
  · have hv := hd hlo
    rw [dist_comm,dist_eq_norm] at hv
    exact (mul_le_mul_of_nonneg_right hv.le (H.pos s hsp x y).le).trans
      (le_add_of_nonneg_right hq.le)
  · have hv : ‖v y-v x‖ ≤ 2*‖v‖+1 := by
      linarith [norm_sub_le (v y) (v x),v.norm_coe_le_norm y,v.norm_coe_le_norm x]
    have hy := (lt_div_iff₀' (by positivity : 0 < 2*‖v‖+1)).mp (hh x y hhi)
    exact ((mul_le_mul_of_nonneg_right hv (H.pos s hsp x y).le).trans hy.le).trans
      (le_add_of_nonneg_left (mul_pos hq (H.pos s hsp x y)).le)

omit H in
private lemma swap (k : Kernel Ω) (u v : C(Ω,ℝ)) :
    (∫ x, (∫ y, v y*k x y ∂μ) * u x ∂μ) =
      ∫ y, v y * (∫ x, u x*k x y ∂μ) ∂μ := by
  let f := fun x y => v y*k x y*u x
  have hc : Continuous (Function.uncurry f) := by unfold f Function.uncurry; fun_prop
  have hi : Integrable (Function.uncurry f) (μ.prod μ) :=
    field_integrable _ ⟨_,hc⟩
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold f
  ring

theorem symmetric (s : ℝ) (hs : 0 ≤ s) (u v : C(Ω,ℝ)) :
    (∫ x, heatOperator μ K s v x * u x ∂μ) = ∫ y, v y * heatOperator μ K s u y ∂μ := by
  rcases hs.eq_or_lt with he|he
  · subst s
    simp [heatOperator]
  simp only [heatOperator,ite_eq_left he,KernelOperator.continuous_eval]
  rw [swap (K s) u v]
  apply integral_congr_ae
  filter_upwards with y
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [H.symm _ he]

theorem constants (s : ℝ) (hs : 0 ≤ s) : heatOperator μ K s 1 = 1 := by
  rcases hs.eq_or_lt with he|he
  · subst s
    simp [heatOperator]
  ext x
  simp [heatOperator,he,KernelOperator.continuous_eval,H.mass _ he]

theorem preserves (s : ℝ) (hs : 0 ≤ s) (v : C(Ω,ℝ)) :
    (∫ x, heatOperator μ K s v x ∂μ) = ∫ x, v x ∂μ := by
  simpa only [H.constants s hs,ContinuousMap.one_apply,mul_one] using H.symmetric s hs 1 v

theorem evolution (u : ℝ) (hu : 0 ≤ u) (s : ℝ) (hs : 0 ≤ s) (v : C(Ω,ℝ)) :
    heatOperator μ K (s+u) v = heatOperator μ K s (heatOperator μ K u v) := by
  rcases hs.eq_or_lt with he|he
  · subst s
    simp [heatOperator]
  rcases hu.eq_or_lt with hu|hu
  · subst u
    simp [heatOperator]
  ext x
  simp only [heatOperator,ite_eq_left he,ite_eq_left hu,ite_eq_left (add_pos he hu),
    KernelOperator.continuous_eval]
  rw [swap (K u) (K s x) v]
  simp_rw [H.restart s he u hu]

theorem fixed [Measure.IsOpenPosMeasure μ] (v : C(Ω,ℝ)) (hz : (∫ x, v x ∂μ) = 0)
    (he : ∀ s ≥ 0, heatOperator μ K s v = v) : v = 0 := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty v.continuous.continuousOn
  let f := fun y => (v x-v y)*K 1 x y
  have hf : ∀ y, 0 ≤ f y := fun y => mul_nonneg (sub_nonneg.mpr (hx (mem_univ y)))
    (H.pos _ zero_lt_one _ _).le
  have hc : Continuous f := by unfold f; fun_prop
  have hi : Integrable f μ := field_integrable _ ⟨_,hc⟩
  have heq : (∫ y, v y*K 1 x y ∂μ) = v x := by
    have h := congrArg (fun w : C(Ω,ℝ) => w x) (he _ zero_le_one)
    simpa [heatOperator,KernelOperator.continuous_eval] using h
  have h0 : (∫ y, f y ∂μ) = 0 := by
    have hi' : Integrable (fun y => v y*K 1 x y) μ := field_integrable μ (v*K 1 x)
    simp only [f,sub_mul]
    rw [integral_sub ((field_integrable μ _).const_mul _) hi',integral_const_mul,
      H.mass _ zero_lt_one,heq,mul_one,sub_self]
  have hn : f = fun _ => 0 := Measure.eq_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg hf hi).mp h0) hc continuous_const
  have hw (y : Ω) : v y = v x :=
    (sub_eq_zero.mp ((mul_eq_zero.mp (congrFun hn y)).resolve_right (H.pos _ zero_lt_one _ _).ne')).symm
  have hconst : (∫ y, v y ∂μ) = v x := by simp_rw [hw]; simp
  ext y
  exact (hw y).trans (hconst.symm.trans hz)

private lemma increment (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (v : C(Ω,ℝ)) :
    dist (heatOperator μ K s v) (heatOperator μ K t v) ≤
      dist (heatOperator μ K |s-t| v) v := by
  have aux (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      dist (heatOperator μ K b v) (heatOperator μ K a v) ≤
        dist (heatOperator μ K (b-a) v) v := by
    have he := H.evolution _ (sub_nonneg.mpr hab) a ha v
    rw [add_sub_cancel] at he
    rw [he,dist_eq_norm,← map_sub,dist_eq_norm]
    exact operator_contract H.pos H.mass a ha _
  rcases le_total s t with h|h
  · rw [dist_comm,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact aux s t hs h
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact aux t s ht h

theorem joint :
    ContinuousOn (fun p : ℝ × C(Ω,ℝ) => heatOperator μ K p.1 p.2) (Ici 0 ×ˢ univ) := by
  rintro ⟨s,v⟩ ⟨hs,_⟩
  have hc : ContinuousWithinAt (fun t => heatOperator μ K t v) (Ici 0) 0 := by
    rw [← show insert (0:ℝ) (Ioi 0) = Ici 0 by ext; simp,continuousWithinAt_insert_self,
      ContinuousWithinAt]
    simpa only [show heatOperator μ K 0 v = v by simp [heatOperator]] using H.initial v
  have hd : Continuous (fun p : ℝ × C(Ω,ℝ) => |p.1-s|) := by fun_prop
  have hl : ContinuousWithinAt (fun p : ℝ × C(Ω,ℝ) => heatOperator μ K |p.1-s| v)
      (Ici 0 ×ˢ univ) (s,v) := by
    apply ContinuousWithinAt.comp (f := fun p : ℝ × C(Ω,ℝ) => |p.1-s|)
      (g := fun t => heatOperator μ K t v) (t := Ici 0) _ hd.continuousWithinAt
      (fun _ _ => abs_nonneg _)
    simpa using hc
  apply Metric.continuousWithinAt_iff'.mpr
  intro ε he
  have hy : ContinuousWithinAt (fun p : ℝ × C(Ω,ℝ) => p.2)
      (Ici 0 ×ˢ univ) (s,v) := continuous_snd.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin,Metric.continuousWithinAt_iff'.mp hl _ (half_pos he),
    Metric.continuousWithinAt_iff'.mp hy _ (half_pos he)] with p hp hv hw
  simp only [sub_self,abs_zero,show heatOperator μ K 0 v = v by simp [heatOperator]] at hv
  apply lt_of_le_of_lt (dist_triangle _ (heatOperator μ K p.1 v) _)
  have ha : dist (heatOperator μ K p.1 p.2) (heatOperator μ K p.1 v) ≤ dist p.2 v := by
    rw [dist_eq_norm,← map_sub,dist_eq_norm]
    exact operator_contract H.pos H.mass _ hp.1 _
  exact (add_lt_add (ha.trans_lt hw) ((H.increment _ _ hp.1 hs v).trans_lt hv)).trans_eq (add_halves ε)

end Data
end PlacementProofs.SmoothVessel
end
