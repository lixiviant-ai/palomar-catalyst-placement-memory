module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open Filter Real
open scoped Topology

namespace PlacementProofs

/-- The mean-to-contrast return scale in (2), with diffusion excess Δ, center T,
and first catalyst diffusion rate κ. The formula is used for Δ ≥ 0 and κ,T > 0. -/
noncomputable def returnScale (Δ T κ : ℝ) :=
  Real.exp (Δ*T-κ*T) * (1-Real.exp (-((Δ+κ)*T))) / (Δ+κ)

private theorem ratio_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (1-exp (-y))/y ≤ (1-exp (-x))/x := by
  rw [div_le_div_iff₀ (hx.trans_le hxy) hx]
  have a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (sub_nonneg.mpr hxy)
  have b := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) hx.le
  apply le_of_mul_le_mul_left _ (exp_pos x)
  have h₁ : exp x * exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h₂ : exp x * exp (-y) = exp (x-y) := by rw [← Real.exp_add, sub_eq_add_neg]
  rw [← mul_assoc, ← mul_assoc (exp x) _ y, mul_sub, mul_sub, mul_one, h₁, h₂]
  linarith

theorem returnScale_pos {Δ t k : ℝ} (hd : 0 ≤ Δ) (ht : 0 < t) (hk : 0 < k) :
    0 < returnScale Δ t k := by
  have he : exp (-((Δ+k)*t)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  unfold returnScale
  exact div_pos (mul_pos (exp_pos _) (sub_pos.mpr he)) (by positivity)

/-- Increasing only catalyst diffusivity decreases the return scale. -/
theorem returnScale_antitone {Δ t k l : ℝ} (hd : 0 ≤ Δ) (ht : 0 < t)
    (hk : 0 < k) (hkl : k ≤ l) :
    returnScale Δ t l ≤ returnScale Δ t k := by
  have hl := hk.trans_le hkl
  have h := ratio_antitone (x := (Δ+k)*t) (y := (Δ+l)*t) (by positivity)
    (mul_le_mul_of_nonneg_right (by linarith) ht.le)
  rw [← div_div, ← div_div] at h
  have he : exp (-((Δ+l)*t)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  unfold returnScale
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul (Real.exp_le_exp.mpr (sub_le_sub_left
    (mul_le_mul_of_nonneg_right hkl ht.le) _))
    ((div_le_div_iff_of_pos_right ht).mp h)
    (div_nonneg (sub_nonneg.mpr he.le) (by positivity)) (exp_pos _).le

variable {T κ w s : ℕ → ℝ} {Δ z : ℝ}

/-- The positive Lambert solution diverges along any diverging positive clock. -/
theorem lambert_diverges (hT : Tendsto T atTop atTop) (hw : ∀ n, 0 < w n)
    (hW : ∀ n, w n * exp (w n) = T n) : Tendsto w atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [hT.eventually (eventually_gt_atTop (a * exp a))] with n hn
  by_contra! h
  exact hn.not_ge ((hW n).symm.trans_le (mul_le_mul h.le
    (Real.exp_le_exp.mpr h.le) (exp_pos _).le ((hw n).trans h).le))

/-- Critical transition, allowing any convergent shift in ξ = W₀(T) + s. -/
theorem critical_shift (hT : Tendsto T atTop atTop) (ht : ∀ n, 0 < T n)
    (hw : ∀ n, 0 < w n) (hW : ∀ n, w n * exp (w n) = T n)
    (hs : Tendsto s atTop (𝓝 z)) :
    Tendsto (fun n => returnScale 0 (T n) ((w n + s n) / T n)) atTop (𝓝 (exp (-z))) := by
  have hw' := lambert_diverges hT hw hW
  have ha := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hw'.atTop_add hs)
  have h := ((((Real.continuous_exp.tendsto (-z)).comp hs.neg).mul (tendsto_const_nhds (x := (1:ℝ)) |>.sub ha)).div
    ((tendsto_const_nhds (x := (1:ℝ))).add (hs.div_atTop hw')) (by norm_num))
  rw [sub_zero, mul_one, add_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [(hw'.atTop_add hs).eventually (eventually_gt_atTop 0)] with n hn
  change 0 < w n + s n at hn
  change exp (-s n) * (1-exp (-(w n+s n))) / (1 + s n / w n) = _
  unfold returnScale
  rw [zero_mul, zero_add, div_mul_cancel₀ _ (ht n).ne', zero_sub, neg_add,
    Real.exp_add, Real.exp_neg (w n), ← hW n]
  have hpos := hw n
  field_simp

/-- Supercritical transition, with ξ = ΔT + s for a convergent shift. -/
theorem supercritical_shift (hd : 0 < Δ) (hT : Tendsto T atTop atTop)
    (ht : ∀ n, 0 < T n) (hs : Tendsto s atTop (𝓝 z)) :
    Tendsto (fun n => returnScale Δ (T n) ((Δ*T n + s n) / T n)) atTop
      (𝓝 (exp (-z)/(2*Δ))) := by
  have h2 : Tendsto (fun n => 2*Δ*T n + s n) atTop atTop :=
    (hT.const_mul_atTop (by positivity : 0 < 2*Δ)).atTop_add hs
  have ha := Real.tendsto_exp_neg_atTop_nhds_zero.comp h2
  have h := ((((Real.continuous_exp.tendsto (-z)).comp hs.neg).mul (tendsto_const_nhds (x := (1:ℝ)) |>.sub ha)).div
    ((tendsto_const_nhds (x := 2*Δ)).add (hs.div_atTop hT)) (by positivity))
  rw [sub_zero, mul_one, add_zero] at h
  refine h.congr fun n => ?_
  change exp (-s n) * (1-exp (-(2*Δ*T n+s n))) / (2*Δ + s n / T n) = _
  unfold returnScale
  rw [div_mul_cancel₀ _ (ht n).ne', show Δ*T n-(Δ*T n+s n) = -s n by ring,
    show Δ+(Δ*T n+s n)/T n = 2*Δ+s n/T n by field_simp [(ht n).ne']; ring,
    show (2*Δ+s n/T n)*T n = 2*Δ*T n+s n by field_simp [(ht n).ne']]

private theorem threshold_from_shifts (hd : 0 ≤ Δ) (ht : ∀ n, 0 < T n)
    (hk : ∀ n, 0 < κ n) (hw : Tendsto w atTop atTop)
    {c : ℝ} (hc : 0 < c)
    (hshift : ∀ a : ℝ, Tendsto (fun n => returnScale Δ (T n) ((w n+a)/T n))
        atTop (𝓝 (exp (-a)/c))) :
    Tendsto (fun n => returnScale Δ (T n) (κ n)) atTop (𝓝 0) ↔
    Tendsto (fun n => κ n*T n-w n) atTop atTop := by
  constructor
  · intro h
    refine tendsto_atTop.2 fun a => ?_
    have hp : 0 < exp (-a) / c := by positivity
    filter_upwards [h.eventually_lt (hshift a) hp] with n hn
    by_contra! hle
    exact hn.not_ge (returnScale_antitone hd (ht n) (hk n)
      ((le_div_iff₀ (ht n)).mpr (by linarith)))
  · intro h
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
      ha.trans (returnScale_pos hd (ht n) (hk n)), fun ε hε => ?_⟩
    have hlim := Real.tendsto_exp_neg_atTop_nhds_zero.div_const c
    rw [zero_div] at hlim
    obtain ⟨a,ha⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    filter_upwards [(hshift a).eventually (gt_mem_nhds ha),
      h.eventually (eventually_ge_atTop a), hw.eventually (eventually_gt_atTop (-a))] with n hn h₁ h₂
    exact lt_of_le_of_lt (returnScale_antitone hd (ht n)
      (div_pos (by linarith : 0 < w n + a) (ht n))
      ((div_le_iff₀ (ht n)).mpr (by linarith))) hn

/-- Section 8, equal rates. The return vanishes exactly when the shift above the
positive Lambert root diverges. No mixing assumption is required. -/
theorem critical_iff (hT : Tendsto T atTop atTop) (ht : ∀ n, 0 < T n)
    (hk : ∀ n, 0 < κ n) (hw : ∀ n, 0 < w n) (hW : ∀ n, w n * exp (w n) = T n) :
    Tendsto (fun n => returnScale 0 (T n) (κ n)) atTop (𝓝 0) ↔
    Tendsto (fun n => κ n*T n-w n) atTop atTop := by
  apply threshold_from_shifts le_rfl ht hk (lambert_diverges hT hw hW) zero_lt_one
  intro a
  rw [div_one]
  exact critical_shift hT ht hw hW tendsto_const_nhds

/-- Section 8, faster substrate diffusion. The return vanishes exactly when
the shift above the linear threshold diverges. -/
theorem supercritical_iff (hd : 0 < Δ) (hT : Tendsto T atTop atTop)
    (ht : ∀ n, 0 < T n) (hk : ∀ n, 0 < κ n) :
    Tendsto (fun n => returnScale Δ (T n) (κ n)) atTop (𝓝 0) ↔
    Tendsto (fun n => κ n*T n-Δ*T n) atTop atTop := by
  apply threshold_from_shifts hd.le ht hk (hT.const_mul_atTop hd)
    (by positivity : 0 < 2*Δ)
  intro a
  exact supercritical_shift hd hT ht tendsto_const_nhds

/-- Existence and uniqueness of the positive Lambert root on the clock domain. -/
theorem lambert_exists_unique {t : ℝ} (ht : 0 < t) :
    ∃! w : ℝ, 0 < w ∧ w * exp w = t := by
  have hmono : StrictMonoOn (fun x : ℝ => x * exp x) (Set.Ici 0) := by
    intro x hx y _hy hxy
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxy.le)
      (show 0 ≤ x from hx)).trans_lt (mul_lt_mul_of_pos_right hxy (exp_pos _))
  have hle : t ≤ t * exp t := le_mul_of_one_le_right ht.le (Real.one_le_exp_iff.mpr ht.le)
  obtain ⟨v,hv,h⟩ := intermediate_value_Icc ht.le
    (show ContinuousOn (fun x : ℝ => x * exp x) (Set.Icc 0 t) by fun_prop)
    (show t ∈ Set.Icc (0 * exp 0) (t * exp t) from ⟨by simpa using ht.le, hle⟩)
  have hp : 0 < v := hv.1.lt_of_ne (by rintro rfl; simp at h; linarith)
  exact ⟨v, ⟨hp,h⟩, fun y hy => hmono.injOn hy.1.le hp.le (hy.2.trans h.symm)⟩

/-- The positive Lambert root has additive error o(1) from log T − log log T. -/
theorem lambert_expansion {T w : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hw : ∀ n, 0 < w n) (hW : ∀ n, w n * exp (w n) = T n) :
    Tendsto (fun n => w n - (Real.log (T n) - Real.log (Real.log (T n))))
      atTop (𝓝 0) := by
  have hw' := lambert_diverges hT hw hW
  have h : Tendsto (fun n => Real.log (w n) / w n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hw'
  have h' := (h.add_const 1).log (by norm_num)
  rw [zero_add, Real.log_one] at h'
  refine h'.congr' ?_
  filter_upwards [hw'.eventually (eventually_gt_atTop 1)] with n hn
  have hp := hw n
  have hs := Real.log_pos hn
  have hlog : Real.log (T n) = Real.log (w n) + w n := by
    rw [← hW n, Real.log_mul hp.ne' (exp_pos _).ne', Real.log_exp]
  change Real.log (Real.log (w n) / w n + 1) = _
  rw [hlog, show Real.log (w n) / w n + 1 = (Real.log (w n)+w n)/w n by field_simp,
    Real.log_div (by positivity) hp.ne']
  ring

end PlacementProofs
