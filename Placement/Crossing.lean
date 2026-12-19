module

public import Placement.Kernel

@[expose] public section

open Filter Real Set MeasureTheory
open scoped Topology

namespace PlacementProofs
noncomputable section

def thresholdShift (ν θ : ℝ) := ν⁻¹ * log (θ / (1-θ))

def crossingTime (θ : ℝ) (c : ℝ → ℝ) := sInf {t ∈ Ici (0 : ℝ) | θ ≤ c t}

theorem half_shift (ν : ℝ) : thresholdShift ν (1/2) = 0 := by
  norm_num [thresholdShift]

variable {ν θ : ℝ} {T : ℕ → ℝ} {c : ℕ → ℝ → ℝ}

theorem gate_inverse (hν : 0 < ν) (hθ : θ ∈ Ioo 0 1) :
    gate ν (thresholdShift ν θ) = θ := by
  obtain ⟨h₀,h₁⟩ := hθ
  have h := sub_pos.mpr h₁
  unfold gate thresholdShift
  rw [neg_mul, ← mul_assoc, mul_inv_cancel₀ hν.ne', one_mul, Real.exp_neg,
    Real.exp_log (div_pos h₀ h)]
  field_simp
  ring

theorem gate_strict (hν : 0 < ν) : StrictMono (gate ν) := by
  intro x y hxy
  exact one_div_lt_one_div_of_lt (by positivity)
    (add_lt_add_right (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_neg_left hxy (neg_lt_zero.mpr hν))) _)

private theorem crossing_bracket {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Ici 0)) (hm : MonotoneOn f (Ici 0))
    (ha : 0 ≤ a) (hab : a ≤ b) (hl : f a < θ) (hr : θ < f b) :
    IsLeast {t ∈ Ici (0 : ℝ) | θ ≤ f t} (crossingTime θ f) ∧
    f (crossingTime θ f) = θ ∧ crossingTime θ f ∈ Icc a b := by
  let S := {t ∈ Ici (0 : ℝ) | θ ≤ f t}
  have hb : b ∈ S := ⟨ha.trans hab, hr.le⟩
  have hbd : BddBelow S := ⟨0, fun _ ht => ht.1⟩
  have hs : IsClosed S := isClosed_Ici.isClosed_le continuousOn_const hc
  have hmin : IsLeast S (crossingTime θ f) :=
    ⟨hs.csInf_mem ⟨b,hb⟩ hbd, fun _ ht => csInf_le hbd ht⟩
  have hlo : a ≤ crossingTime θ f := by
    by_contra! h
    exact hl.not_ge (hmin.1.2.trans (hm hmin.1.1 ha h.le))
  refine ⟨hmin, ?_, hlo, hmin.2 hb⟩
  obtain ⟨x,hx,heq⟩ := intermediate_value_Icc hlo
    (hc.mono (fun t ht => ha.trans ht.1)) (show θ ∈ Icc (f a) (f (crossingTime θ f))
      from ⟨hl.le,hmin.1.2⟩)
  have he : x = crossingTime θ f := le_antisymm hx.2 (hmin.2 ⟨ha.trans hx.1, heq.ge⟩)
  exact he ▸ heq

/-- Bracket a first hitting time. The observations may come from different
placements for every n. Pointwise convergence at fixed centered times suffices. -/
theorem crossing_limit (hν : 0 < ν) (hθ : θ ∈ Ioo 0 1) (hT : Tendsto T atTop atTop)
    (hc : ∀ n, ContinuousOn (c n) (Ici 0)) (hm : ∀ n, MonotoneOn (c n) (Ici 0))
    (hw : ∀ s, Tendsto (fun n => c n (T n+s)) atTop (𝓝 (gate ν s))) :
    (∀ᶠ n in atTop, IsLeast {t ∈ Ici (0 : ℝ) | θ ≤ c n t} (crossingTime θ (c n)) ∧
      c n (crossingTime θ (c n)) = θ) ∧
    Tendsto (fun n => crossingTime θ (c n) - T n) atTop (𝓝 (thresholdShift ν θ)) := by
  let z := thresholdShift ν θ
  have hz : gate ν z = θ := gate_inverse hν hθ
  have h (a b : ℝ) (ha : a < z) (hb : z < b) :
      ∀ᶠ n in atTop, IsLeast {t ∈ Ici (0 : ℝ) | θ ≤ c n t} (crossingTime θ (c n)) ∧
        c n (crossingTime θ (c n)) = θ ∧
        crossingTime θ (c n) ∈ Icc (T n+a) (T n+b) := by
    filter_upwards [hT.eventually (eventually_ge_atTop (-a)),
      (hw a).eventually (gt_mem_nhds ((gate_strict hν ha).trans_eq hz)),
      (hw b).eventually (lt_mem_nhds (hz.symm.trans_lt (gate_strict hν hb)))] with n hn hl hr
    exact crossing_bracket (hc n) (hm n) (by linarith) (by linarith) hl hr
  constructor
  · filter_upwards [h (z-1) (z+1) (by linarith) (by linarith)] with n hn
    exact ⟨hn.1, hn.2.1⟩
  · refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · obtain ⟨a',ha',ha''⟩ := exists_between ha
      filter_upwards [h a' (z+1) ha'' (by linarith)] with n hn
      linarith [hn.2.2.1]
    · obtain ⟨b',hb',hb''⟩ := exists_between hb
      filter_upwards [h (z-1) b' (by linarith) hb'] with n hn
      linarith [hn.2.2.2]

/-- Uniform spatial convergence gives both scalar observations at a fixed shift. -/
theorem spatial_observations {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {u : ℕ → X → ℝ} {l : ℝ} (hi : ∀ n, Integrable (u n) μ)
    (hw : TendstoUniformly u (fun _ => l) atTop) :
    Tendsto (fun n => ⨅ x, u n x) atTop (𝓝 l) ∧
    Tendsto (fun n => ∫ x, u n x ∂μ) atTop (𝓝 l) := by
  have h (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop,
      (⨅ x, u n x) ∈ Icc (l-ε) (l+ε) ∧ (∫ x, u n x ∂μ) ∈ Icc (l-ε) (l+ε) := by
    filter_upwards [Metric.tendstoUniformly_iff.mp hw ε he] with n hn
    have hlo (x : X) : l - ε ≤ u n x := by
      have hh := hn x
      rw [Real.dist_eq, abs_lt] at hh
      linarith
    have hhi (x : X) : u n x ≤ l + ε := by
      have hh := hn x
      rw [Real.dist_eq, abs_lt] at hh
      linarith
    let _ : Nonempty X := nonempty_of_isProbabilityMeasure μ
    obtain ⟨x⟩ := ‹Nonempty X›
    refine ⟨⟨le_ciInf hlo, (ciInf_le (show BddBelow (range (u n)) from
      ⟨l-ε,forall_mem_range.mpr hlo⟩) x).trans (hhi x)⟩, ?_, ?_⟩
    · simpa using integral_mono (integrable_const (l-ε)) (hi n) hlo
    · simpa using integral_mono (hi n) (integrable_const (l+ε)) hhi
  constructor <;> refine Metric.tendsto_nhds.mpr fun ε he => ?_
  · filter_upwards [h (ε/2) (by positivity)] with n hn
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hn.1.1,hn.1.2]
  · filter_upwards [h (ε/2) (by positivity)] with n hn
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hn.2.1,hn.2.2]

/-- Replace a moving centered time by its limit, even for a varying parameter in
a compact set. The residual is normalized by its designated scale D. -/
theorem moving_observation {P : Type*} [MetricSpace P] {p : ℕ → P} {C : Set P}
    {U : ℕ → ℝ → ℝ} {D τ : ℕ → ℝ} {z : ℝ} {H : ℝ × P → ℝ}
    (hC : IsCompact C) (hp : ∀ n, p n ∈ C)
    (hh : ContinuousOn H (univ ×ˢ C)) (hτ : Tendsto (fun n => τ n - T n) atTop (𝓝 z))
    (hw : ∀ J : Set ℝ, IsCompact J → TendstoUniformlyOn
      (fun n s => U n (T n+s) / D n - H (s,p n)) (fun _ => 0) atTop J) :
    Tendsto (fun n => U n (τ n) / D n - H (z,p n)) atTop (𝓝 0) := by
  let J := Icc (z-1) (z+1)
  have hz : z ∈ J := ⟨by linarith, by linarith⟩
  have hj : ∀ᶠ n in atTop, τ n - T n ∈ J :=
    hτ.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hu := (isCompact_Icc (a := z-1) (b := z+1) |>.prod hC).uniformContinuousOn_of_continuous
    (hh.mono (fun _ hx => ⟨mem_univ _,hx.2⟩))
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (by positivity)
  filter_upwards [hj, Metric.tendsto_nhds.mp hτ δ hδ,
    Metric.tendstoUniformlyOn_iff.mp (hw J isCompact_Icc) (ε/2) (by positivity)]
    with n hn hdist hr
  have ha := hr _ hn
  rw [add_sub_cancel, Real.dist_eq, zero_sub, abs_neg, abs_lt] at ha
  have hb := h (τ n-T n,p n) ⟨hn,hp n⟩ (z,p n) ⟨hz,hp n⟩
    (by simpa [Prod.dist_eq, max_lt_iff, hδ] using hdist)
  rw [Real.dist_eq, abs_lt] at hb
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

/-- Changing the normalization from the crossing time to T gives the factor
exp(-κa z) on every term, on the same error scale. -/
theorem fixed_denominator {P : Type*} [MetricSpace P] {p : ℕ → P} {C : Set P}
    {U : ℕ → ℝ → ℝ} {D τ : ℕ → ℝ} {z : ℝ} {H : ℝ × P → ℝ} (k : ℝ)
    (hC : IsCompact C) (hp : ∀ n, p n ∈ C)
    (hh : ContinuousOn H (univ ×ˢ C)) (hτ : Tendsto (fun n => τ n - T n) atTop (𝓝 z))
    (hw : ∀ J : Set ℝ, IsCompact J → TendstoUniformlyOn
      (fun n s => U n (T n+s) / D n - H (s,p n)) (fun _ => 0) atTop J) :
    Tendsto (fun n => exp (-k*(τ n-T n)) * U n (τ n) / D n -
      exp (-k*z) * H (z,p n)) atTop (𝓝 0) := by
  have h := moving_observation hC hp hh hτ hw
  have hw' := (Real.continuous_exp.tendsto (-k*z)).comp (hτ.const_mul (-k))
  have h₁ := hw'.mul h
  rw [mul_zero] at h₁
  have h₂ := (hw'.sub (tendsto_const_nhds (x := exp (-k*z))))
  rw [sub_self] at h₂
  have h₃ : Tendsto (fun n => (exp (-k*(τ n-T n))-exp (-k*z)) * H (z,p n)) atTop (𝓝 0) := by
    have hc : ContinuousOn (fun v => H (z,v)) C :=
      hh.comp (continuousOn_const.prodMk continuousOn_id) (fun v hv => ⟨mem_univ _,hv⟩)
    obtain ⟨M,hM⟩ := hC.exists_bound_of_continuousOn hc
    exact h₂.zero_mul_isBoundedUnder_le (g := fun n => H (z,p n))
      ⟨M, eventually_map.mpr (Eventually.of_forall (fun n => hM _ (hp n)))⟩
  have h₄ := h₁.add h₃
  rw [add_zero] at h₄
  refine h₄.congr fun n => ?_
  simp only [Function.comp_apply]
  ring

/-- The compact-window expansion implies the readout formula at any moving
crossing. A stands for the squared first coefficient, k for catalyst diffusion,
and R for the return scale. Taking R identically zero gives the flat case. -/
theorem crossing_expansion {U : ℕ → ℝ → ℝ} {τ R k A : ℕ → ℝ} {z ka kmax B : ℝ}
    {Φ : ℝ → ℝ} {K : ℝ × ℝ → ℝ}
    (hΦ : Continuous Φ) (hK : ContinuousOn K (univ ×ˢ Icc 0 kmax))
    (hk : ∀ n, k n ∈ Icc 0 kmax) (hA : ∀ n, A n ∈ Icc 0 B) (hR : ∀ n, 0 ≤ R n)
    (hτ : Tendsto (fun n => τ n - T n) atTop (𝓝 z))
    (hw : ∀ J : Set ℝ, IsCompact J → TendstoUniformlyOn
      (fun n s => (U n (T n+s) -
        (Φ s + exp ((ka-k n)*s) * K (s,k n) * A n * R n)) / (1+R n))
      (fun _ => 0) atTop J) :
    Tendsto (fun n => (U n (τ n) -
      (Φ z + exp ((ka-k n)*z) * K (z,k n) * A n * R n)) / (1+R n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (exp (-ka*(τ n-T n)) * U n (τ n) -
      exp (-ka*z) * (Φ z + exp ((ka-k n)*z) * K (z,k n) * A n * R n)) / (1+R n))
      atTop (𝓝 0) := by
  let C := Icc (0 : ℝ) kmax ×ˢ Icc (0 : ℝ) B ×ˢ Icc (0 : ℝ) 1
  let p := fun n => (k n,A n,R n / (1+R n))
  let H := fun v : ℝ × ℝ × ℝ × ℝ =>
    (1-v.2.2.2) * Φ v.1 +
      exp ((ka-v.2.1)*v.1) * K (v.1,v.2.1) * v.2.2.1 * v.2.2.2
  have hC : IsCompact C := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hp (n : ℕ) : p n ∈ C := by
    have hr := hR n
    exact ⟨hk n, hA n, by positivity, (div_le_iff₀ (by positivity : 0 < 1+R n)).mpr
      (by linarith)⟩
  have hh : ContinuousOn H (univ ×ˢ C) := by
    have hK' : ContinuousOn (fun v : ℝ × ℝ × ℝ × ℝ => K (v.1,v.2.1)) (univ ×ˢ C) :=
      hK.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
        (fun _ hx => ⟨mem_univ _,hx.2.1⟩)
    refine ContinuousOn.add (Continuous.continuousOn (by fun_prop))
      (ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul ?_ hK') ?_) ?_)
    all_goals fun_prop
  have idH (n : ℕ) (s : ℝ) :
      H (s,p n) = (Φ s + exp ((ka-k n)*s) * K (s,k n) * A n * R n) / (1+R n) := by
    have hr := hR n
    simp only [H,p]
    field_simp
    ring
  have hwin (J : Set ℝ) (hJ : IsCompact J) :
      TendstoUniformlyOn (fun n s => U n (T n+s) / (1+R n) - H (s,p n)) (fun _ => 0) atTop J := by
    simp_rw [idH, ← sub_div]
    exact hw J hJ
  have h₁ := moving_observation hC hp hh hτ hwin
  have h₂ := fixed_denominator ka hC hp hh hτ hwin
  simp_rw [idH, ← sub_div] at h₁
  simp_rw [idH, ← mul_div_assoc, ← sub_div] at h₂
  exact ⟨h₁,h₂⟩

end
end PlacementProofs
