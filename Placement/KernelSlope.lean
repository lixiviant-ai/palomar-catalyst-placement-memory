module
public import Placement.SmoothKernel
public import Placement.KernelAnnuli
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.SmoothVessel
open KernelOperator GaussianBound

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℝ → Kernel Ω}
  {n : ℕ} {A b σ r₀ t s B C : ℝ} {U : Set Ω}

/-- A forward difference controls a derivative at the left endpoint. -/
private theorem forward {f g g' : ℝ → ℝ} {h M : ℝ} (hh : 0 < h)
    (hf : ∀ s ∈ Icc t (t+h), HasDerivAt f (g s) s)
    (hg : ∀ s ∈ Icc t (t+h), HasDerivAt g (g' s) s)
    (hM : ∀ s ∈ Icc t (t+h), |g' s| ≤ M)
    (h0 : 0 ≤ f t) (h1 : 0 ≤ f (t+h)) (hB : f t ≤ B) (hB' : f (t+h) ≤ B) :
    |g t| ≤ B/h + M*h := by
  have ht := lt_add_of_pos_right t hh
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f g ht
    (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs => hf s (Ioo_subset_Icc_self hs))
  have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hg s hs).hasDerivWithinAt) (fun s hs => by
      rw [Real.norm_eq_abs]; exact hM s hs)
    (convex_Icc t (t+h)) (left_mem_Icc.mpr ht.le) (Ioo_subset_Icc_self hu)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hu.1)] at hv
  have hm := (abs_nonneg _).trans (hM t (left_mem_Icc.mpr ht.le))
  have hb : |g u| ≤ B/h := by
    rw [he,add_sub_cancel_left,abs_div,abs_of_pos hh]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) hh.le
  have htri := abs_sub (g u) (g u-g t)
  rw [sub_sub_cancel] at htri
  apply htri.trans
  exact add_le_add hb (hv.trans (mul_le_mul_of_nonneg_left (by linarith [hu.2]) hm))

private theorem quadratic (ht : 0 < t) (hσ : 0 < σ) (hs : t ≤ s) (hu : s ≤ 2*t) (d : ℝ) :
    -(d^2)/(8*(σ*s)) ≤ 16*σ - 2*(d/√t) := by
  have hsp := ht.trans_le hs
  have hh : -(d^2)/(8*(σ*s)) ≤ -(d^2)/(8*(σ*(2*t))) := by
    rw [neg_div,neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr))
  apply hh.trans
  rw [show d^2 = (d/√t)^2*t by rw [div_pow,Real.sq_sqrt ht.le]; field_simp]
  generalize d / √t = u
  field_simp
  nlinarith [sq_nonneg (u-16*σ)]

theorem in_scale (n : ℕ) (ht : 0 < t) :
    t^(-(n:ℝ)/2) = ((√t)^n)⁻¹ := by
  rw [neg_div,Real.rpow_neg ht.le,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast ht.le]
  congr 2
  ring

namespace Data
variable (H : Data μ K U n A b σ r₀)
include H

omit [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure μ] in
theorem envelope (ht : 0 < t) (hu : 2*t ≤ r₀^2/σ) (hs : t ≤ s) (hv : s ≤ 2*t)
    (x y : Ω) :
    K s x y ≤ factor n A b σ * t^(-(n:ℝ)/2) *
      (exp (16*σ)*exp (-(dist x y/√t))^2) := by
  have ha := H.constant
  have hb := H.lower
  have hσ := H.scale
  have hsp := ht.trans_le hs
  have hr := (le_div_iff₀' hσ).mp (hv.trans hu)
  have hm : √(σ*s) ∈ Ioc 0 r₀ :=
    ⟨Real.sqrt_pos.mpr (mul_pos hσ hsp),Real.sqrt_le_iff.mpr ⟨H.radius.le,hr⟩⟩
  induction x using H.dense.denseRange_val.induction_on with
  | hp => exact isClosed_le ((ContinuousMap.evalCLM ℝ (M := ℝ) y).continuous.comp
      (K s).continuous) (by fun_prop)
  | ih x =>
    induction y using H.dense.denseRange_val.induction_on with
    | hp => exact isClosed_le (K s x).continuous (by fun_prop)
    | ih y =>
      have hl := H.volume x x.property _ hm
      have hy := H.volume y y.property _ hm
      have h0 : 0 < b*√(σ*s)^n := by positivity
      have hw := mul_le_mul hl hy h0.le (h0.le.trans hl)
      rw [← sq] at hw
      have hden := (Real.sqrt_sq h0.le).symm.trans_le (Real.sqrt_le_sqrt hw)
      apply (H.gaussian _ hsp hr x x.property y y.property).trans
      apply mul_le_mul _ _ (exp_pos _).le (by unfold factor; positivity)
      · apply (div_le_div_of_nonneg_left ha.le h0 hden).trans
        apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht hs
          (show -(n:ℝ)/2 ≤ 0 by linarith [(Nat.cast_nonneg (α := ℝ) n)])) (by unfold factor; positivity : 0 ≤ factor n A b σ))
        rw [in_scale _ hsp,Real.sqrt_mul hσ.le,mul_pow,factor]
        exact le_of_eq (by ring)
      · rw [sq (exp _),← exp_add,← exp_add,exp_le_exp]
        linarith [quadratic ht hσ hs hv (dist (x:Ω) (y:Ω))]

omit H [MeasurableSpace Ω] [BorelSpace Ω] in
private lemma point_deriv (hd : DifferentiableAt ℝ K s) (x y : Ω) :
    HasDerivAt (fun r => K r x y) (deriv K s x y) s := by
  let ev : Kernel Ω →L[ℝ] ℝ :=
    (ContinuousMap.evalCLM ℝ y).comp (ContinuousMap.evalCLM ℝ x)
  exact ev.hasFDerivAt.comp_hasDerivAt (f := K) (E := ℝ) s
    (DifferentiableAt.hasDerivAt (f := K) hd)

omit [BorelSpace Ω] [IsProbabilityMeasure μ] in
theorem local_slope (hd : ∀ t > 0, DifferentiableAt ℝ K t)
    (hd2 : ∀ t > 0, DifferentiableAt ℝ (deriv K) t) (hC : 0 < C)
    (hb : ∀ t ∈ Ioc (0:ℝ) 2, ∀ x y,
      |deriv (deriv K) t x y| ≤ C*t^(-(n:ℝ)/2-2))
    (ht : t ∈ Ioc (0:ℝ) 1) (hu : 2*t ≤ r₀^2/σ) (x y : Ω) :
    |deriv K t x y| ≤
      ((factor n A b σ * exp (16*σ)+C)*t^(-(n:ℝ)/2)/t) * exp (-(dist x y/√t)) := by
  let q := exp (-(dist x y/√t))
  have hp := ht.1
  have hq : 0 < q := exp_pos _
  have hq' : q ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg dist_nonneg (Real.sqrt_nonneg _)))
  have hh := mul_pos hp hq
  have hu' : t+t*q ≤ 2*t := by linarith [mul_le_of_le_one_right hp.le hq']
  have hs (s : ℝ) (h : s ∈ Icc t (t+t*q)) : s ∈ Ioc (0:ℝ) 2 :=
    ⟨hp.trans_le h.1,h.2.trans (hu'.trans (by linarith [ht.2]))⟩
  have hm (s : ℝ) (h : s ∈ Icc t (t+t*q)) :
      |deriv (deriv K) s x y| ≤ C*t^(-(n:ℝ)/2-2) :=
    (hb s (hs s h) x y).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      hp h.1 (by linarith [(Nat.cast_nonneg (α := ℝ) n)])) hC.le)
  have he := forward hh (f := fun s => K s x y) (g := fun s => deriv K s x y)
    (g' := fun s => deriv (deriv K) s x y)
    (fun s h => point_deriv (hd _ (hs s h).1) x y)
    (fun s h => point_deriv (hd2 _ (hs s h).1) x y) hm (H.pos t hp x y).le
    (H.pos _ (add_pos hp hh) x y).le
    (H.envelope hp hu le_rfl (by linarith) x y)
    (H.envelope hp hu (le_add_of_nonneg_right hh.le) hu' x y)
  apply he.trans_eq
  rw [Real.rpow_sub hp,Real.rpow_two]
  change factor n A b σ * t^(-(n:ℝ)/2) * (exp (16*σ)*q^2)/(t*q) + _ = _ * q
  field_simp

theorem row_estimate (hB : 0 < B)
    (hvol : ∀ x : Ω, ∀ r ∈ Ioc 0 r₀, vol μ x r ≤ B*r^n)
    (hd : ∀ t > 0, DifferentiableAt ℝ K t)
    (hd2 : ∀ t > 0, DifferentiableAt ℝ (deriv K) t) (hC : 0 < C)
    (hb : ∀ t ∈ Ioc (0:ℝ) 2, ∀ x y,
      |deriv (deriv K) t x y| ≤ C*t^(-(n:ℝ)/2-2)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ x, (∫ y, |deriv K t x y| ∂μ) ≤ D/t := by
  let u := r₀^2/σ/2
  have hu : 0 < u := half_pos (div_pos (pow_pos H.radius _) H.scale)
  have hc : ContinuousOn (deriv K) (Icc u 1) := fun s hs =>
    (hd2 s (hu.trans_le hs.1)).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := deriv K) hc
  let F := factor n A b σ * exp (16*σ)+C
  let B' := max B (r₀^n)⁻¹
  have hF : 0 ≤ F := by
    have := H.constant
    have := H.lower
    have := H.scale
    unfold F factor
    positivity
  have hB' : 0 ≤ B' := hB.le.trans (le_max_left _ _)
  have hD := mul_nonneg (mul_nonneg hF hB') (shellCost_nonneg n)
  refine ⟨max (F*B'*shellCost n) M,hD.trans (le_max_left _ _),?_⟩
  intro t ht x
  have hp := ht.1
  have hi := (field_integrable μ (deriv K t x)).abs
  rcases le_total t u with hs|hs
  · have he := H.local_slope hd hd2 hC hb ht (by unfold u at hs; linarith) x
    have hf : Integrable (fun y => exp (-(dist x y/√t))) μ :=
      field_integrable _ ⟨_,by fun_prop⟩
    have hq : 0 ≤ F*t^(-(n:ℝ)/2)/t := by positivity
    apply (integral_mono hi (hf.const_mul (F*t^(-(n:ℝ)/2)/t)) he).trans
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (shells hp hB' (fun z _ hr =>
      volume_upper H.radius hvol z hr) x) hq).trans
    apply le_trans _ (div_le_div_of_nonneg_right (le_max_left _ _) hp.le)
    rw [in_scale _ hp]
    apply le_of_eq
    field_simp
  · have he (y : Ω) : |deriv K t x y| ≤ M := by
      rw [← Real.norm_eq_abs]
      exact ((deriv K t x).norm_coe_le_norm y).trans
        (((deriv K t).norm_coe_le_norm x).trans (hM t ⟨hs,ht.2⟩))
    apply (integral_mono hi (integrable_const M) he).trans
    simp only [integral_const,probReal_univ,one_smul]
    apply le_trans (le_max_right (F*B'*shellCost n) M)
    exact le_div_iff₀ hp |>.mpr (mul_le_of_le_one_right (hD.trans (le_max_left _ _)) ht.2)

end Data
end PlacementProofs.SmoothVessel
end
