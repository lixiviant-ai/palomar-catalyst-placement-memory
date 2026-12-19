module
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {S S' : ℝ → X →L[ℝ] X} {g : ℝ → X} {a t b C : ℝ}

namespace Mild
/-- The extension by the value at zero keeps the moving upper limit
out of the differentiation argument. -/
def kernel (S : ℝ → X →L[ℝ] X) (g : ℝ → X) (s r : ℝ) :=
  S (max 0 (s-r)) (g r)

omit [CompleteSpace X] in
theorem kernel_cont (hS : ∀ x, ContinuousOn (fun r => S r x) (Ici 0))
    (hb : ∀ r ≥ 0, ‖S r‖ ≤ 1) (hg : ContinuousOn g (Icc a b)) (s : ℝ) :
    ContinuousOn (kernel S g s) (Icc a b) := by
  intro r hr
  have hh : Continuous (fun u => S (max 0 (s-u)) (g r)) :=
    (hS (g r)).comp_continuous (by fun_prop) (fun _ => le_max_left _ _)
  have hv := ((hg r hr).tendsto.sub_const (g r)).norm
  rw [sub_self,norm_zero] at hv
  have hx : Tendsto (fun u => S (max 0 (s-u)) (g u-g r)) (𝓝[Icc a b] r) (𝓝 0) := by
    refine squeeze_zero_norm (fun u => ?_) hv
    exact ((S _).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hb _ (le_max_left _ _)))
  have hy := hx.add (hh.continuousWithinAt (s := Icc a b) (x := r)).tendsto
  simp only [map_sub,sub_add_cancel,zero_add] at hy
  exact hy

omit [CompleteSpace X] in
theorem kernel_increment (hb : ∀ r ≥ 0, ‖S r‖ ≤ 1)
    (hd : ∀ r > 0, HasDerivAt S (S' r) r) (hc : ∀ r > 0, ‖S' r‖ ≤ C / r)
    (s t r : ℝ) :
    ‖S (max 0 (s-r))-S (max 0 (t-r))‖ * |r-t| ≤ (4+2*|C|)*|s-t| := by
  have hs := abs_nonneg (s-t)
  rcases le_or_gt |r-t| (2*|s-t|) with h|h
  · have hh := (norm_sub_le _ _).trans (add_le_add
      (hb _ (le_max_left 0 (s-r))) (hb _ (le_max_left 0 (t-r))))
    exact (mul_le_mul hh h (abs_nonneg _) (by norm_num)).trans
      (by nlinarith [mul_nonneg (abs_nonneg C) hs])
  have hh := abs_le.mp (le_refl |s-t|)
  rcases le_total t r with htr|htr
  · rw [abs_of_nonneg (sub_nonneg.mpr htr)] at h
    rw [max_eq_left (show s-r ≤ 0 by linarith),max_eq_left (sub_nonpos.mpr htr),
      sub_self,norm_zero,zero_mul]
    positivity
  rw [abs_sub_comm r t,abs_of_nonneg (sub_nonneg.mpr htr)] at h ⊢
  have ht : 0 < t-r := by linarith
  have hx : 0 < s-r := by linarith
  rw [max_eq_right hx.le,max_eq_right ht.le]
  have hy : ‖S (s-r)-S (t-r)‖ ≤ |C|/((t-r)/2) * ‖s-r-(t-r)‖ := by
    apply (convex_Ici ((t-r)/2)).norm_image_sub_le_of_norm_deriv_le
    · exact fun u hu => (hd u ((half_pos ht).trans_le hu)).differentiableAt
    · intro u hu
      have hp := (half_pos ht).trans_le hu
      rw [(hd u hp).deriv]
      exact (hc u hp).trans (div_le_div₀ (abs_nonneg _) (le_abs_self _) (half_pos ht) hu)
    · exact (half_le_self ht.le)
    · change (t-r)/2 ≤ s-r
      linarith
  rw [sub_sub_sub_cancel_right,Real.norm_eq_abs] at hy
  apply (mul_le_mul_of_nonneg_right hy ht.le).trans
  rw [mul_right_comm,show |C| / ((t-r)/2)*(t-r) = 2*|C| by field_simp]
  gcongr
  linarith

omit [CompleteSpace X] in
theorem kernel_slope (hb : ∀ r ≥ 0, ‖S r‖ ≤ 1)
    (hd : ∀ r > 0, HasDerivAt S (S' r) r) (hc : ∀ r > 0, ‖S' r‖ ≤ C / r)
    {s r L : ℝ} (hs : s ≠ t) (hl : ‖g r‖ ≤ L*|r-t|) :
    ‖slope (fun u => kernel S g u r) t s‖ ≤ (4+2*|C|)*|L| := by
  have hx := kernel_increment hb hd hc s t r
  rw [slope_def_module,norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀
    (abs_pos.mpr (sub_ne_zero.mpr hs))]
  unfold kernel
  rw [← sub_apply]
  apply ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_right
      (le_abs_self _) (abs_nonneg _))) (norm_nonneg _))).trans
  rw [mul_left_comm,show |s-t| * ((4+2*|C|)*|L|) = |L| * ((4+2*|C|)*|s-t|) by ring]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

omit [CompleteSpace X] in
theorem kernel_derivative (hd : ∀ r > 0, HasDerivAt S (S' r) r)
    {r : ℝ} (hr : r ≠ t) :
    HasDerivAt (fun s => kernel S g s r) (if r < t then S' (t-r) (g r) else 0) t := by
  rcases lt_or_gt_of_ne hr with h|h
  · rw [ite_eq_left h]
    have hx := (hd _ (sub_pos.mpr h)).comp_sub_const t r
    have hy := hx.clm_apply (hasDerivAt_const (𝕜 := ℝ) t (g r))
    simp only [map_zero,add_zero] at hy
    apply hy.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with s hs
    simp only [kernel,max_eq_right (sub_nonneg.mpr (le_of_lt hs))]
  · rw [ite_eq_right h.not_gt]
    apply (hasDerivAt_const t (S 0 (g r))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with s hs
    simp only [kernel,max_eq_left (sub_nonpos.mpr (le_of_lt hs))]


omit [CompleteSpace X] in
theorem kernel_integral (hab : a ≤ b)
    (hS : ∀ x, ContinuousOn (fun r => S r x) (Ici 0))
    (hb : ∀ r ≥ 0, ‖S r‖ ≤ 1)
    (hd : ∀ r > 0, HasDerivAt S (S' r) r) (hc : ∀ r > 0, ‖S' r‖ ≤ C / r)
    (hg : ContinuousOn g (Icc a b)) {L : ℝ}
    (hl : ∀ r ∈ Icc a b, ‖g r‖ ≤ L*|r-t|) :
    HasDerivAt (fun s => ∫ r in a..b, kernel S g s r)
      (∫ r in a..b, if r < t then S' (t-r) (g r) else 0) t := by
  let F := fun s r => slope (fun u => kernel S g u r) t s
  have hi (s) : IntegrableOn (kernel S g s) (Ioc a b) :=
    ((kernel_cont hS hb hg s).intervalIntegrable_of_Icc hab).1
  have hf (s) : IntegrableOn (F s) (Ioc a b) := by
    simp only [F,slope_def_module]
    exact Integrable.smul ((s-t)⁻¹) ((hi s).sub (hi t))
  have hlim : Tendsto (fun s => ∫ r in Ioc a b, F s r) (𝓝[≠] t)
      (𝓝 (∫ r in Ioc a b, if r < t then S' (t-r) (g r) else 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (4+2*|C|) * |L|)
      (Eventually.of_forall fun s => (hf s).aestronglyMeasurable) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact kernel_slope hb hd hc hs (hl r (Ioc_subset_Icc_self hr))
    · exact integrableOn_const (by simp)
    · have hn : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ t := by simp [ae_iff]
      filter_upwards [ae_restrict_of_ae hn] with r hr
      exact hasDerivAt_iff_tendsto_slope.mp (kernel_derivative hd hr)
  apply hasDerivAt_iff_tendsto_slope.mpr
  rw [intervalIntegral.integral_of_le hab]
  refine hlim.congr fun s => ?_
  simp only [F,slope_def_module,intervalIntegral.integral_of_le hab,integral_smul,
    integral_sub (hi s) (hi t)]


omit [CompleteSpace X] in
theorem split_kernel (hS : ∀ x, ContinuousOn (fun r => S r x) (Ici 0))
    (h₀ : S 0 = ContinuousLinearMap.id ℝ X)
    (hb : ∀ r ≥ 0, ‖S r‖ ≤ 1) (hg : ContinuousOn g (Icc a b))
    {s : ℝ} (hs : s ∈ Icc a b) (v : X) :
    (∫ r in a..b, kernel S (fun q => g q-v) s r) -
      (∫ r in s..b, g r-v) + (∫ r in (0:ℝ)..s-a, S r v) =
      ∫ r in a..s, S (s-r) (g r) := by
  let f := fun q => g q-v
  have hc := kernel_cont hS hb (show ContinuousOn f (Icc a b) from hg.sub continuousOn_const) s
  have hi := (hc.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc (μ := volume) hs.1
  have hj := (hc.mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) hs.2
  have ht : (∫ r in s..b, kernel S f s r) = ∫ r in s..b, g r-v := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.2]
    intro r hr
    simp [kernel,f,max_eq_left (sub_nonpos.mpr hr.1),h₀]
  have hv : (∫ r in (0:ℝ)..s-a, S r v) = ∫ r in a..s, S (s-r) v := by
    rw [intervalIntegral.integral_comp_sub_left (fun r => S r v) s,sub_self]
  have hi' : IntervalIntegrable (fun r => S (s-r) v) volume a s :=
    ContinuousOn.intervalIntegrable_of_Icc hs.1
      ((hS v).comp (show ContinuousOn (fun r => s-r) (Icc a s) by fun_prop)
        (fun r hr => sub_nonneg.mpr hr.2))
  change (∫ r in a..b, kernel S f s r) - _ + _ = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj,ht,add_sub_cancel_right,hv,
    ← intervalIntegral.integral_add hi hi']
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hs.1]
  intro r hr
  simp only [kernel,f,max_eq_right (sub_nonneg.mpr hr.2),map_sub,sub_add_cancel]

end Mild

/-- Interior time differentiability of a mild solution. Only the operator
bound and derivative decay are used. The semigroup identity is unnecessary. -/
theorem mild_differentiableAt (v : X) (hat : a < t) (htb : t < b)
    (hS : ∀ x, ContinuousOn (fun r => S r x) (Ici 0))
    (h₀ : S 0 = ContinuousLinearMap.id ℝ X) (hbound : ∀ r ≥ 0, ‖S r‖ ≤ 1)
    (hd : ∀ r > 0, HasDerivAt S (S' r) r) (hc : ∀ r > 0, ‖S' r‖ ≤ C / r)
    (hg : ContinuousOn g (Icc a b))
    (hl : ∃ L : ℝ, ∀ r ∈ Icc a b, ‖g r - g t‖ ≤ L * |r-t|) :
    DifferentiableAt ℝ (fun s => S (s-a) v + ∫ r in a..s, S (s-r) (g r)) t := by
  obtain ⟨L,hL⟩ := hl
  have hf : ContinuousOn (fun r => g r-g t) (Icc a b) := hg.sub continuousOn_const
  have hx := Mild.kernel_integral (hat.trans htb).le hS hbound hd hc hf hL
  have hi := (hf.mono (Icc_subset_Icc hat.le le_rfl)).intervalIntegrable_of_Icc (μ := volume) htb.le
  have hy := intervalIntegral.integral_hasDerivAt_left hi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hf.mono Ioo_subset_Icc_self)
      t ⟨hat,htb⟩) (hf.continuousAt (Icc_mem_nhds hat htb))
  have hp := sub_pos.mpr hat
  have hj := ((hS (g t)).mono (show Icc 0 (t-a) ⊆ Ici 0 from Icc_subset_Ici_self)).intervalIntegrable_of_Icc
    (μ := volume) hp.le
  have hz := (intervalIntegral.integral_hasDerivAt_right hj
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi ((hS (g t)).mono Ioi_subset_Ici_self)
      (t-a) hp) ((hS (g t)).continuousAt (Ici_mem_nhds hp))).comp_sub_const t a
  have hv := ((hd _ hp).comp_sub_const t a).clm_apply (hasDerivAt_const (𝕜 := ℝ) t v)
  apply (hv.add ((hx.sub hy).add hz)).differentiableAt.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hat htb] with s hs
  exact congrArg (S (s-a) v + ·) (Mild.split_kernel hS h₀ hbound hg hs (g t)).symm

end PlacementProofs
end
