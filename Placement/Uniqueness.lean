module
public import Placement.AfterPath

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : System Ω} {R : HeatFlow V}
  {k T U t : ℝ} {w : Initial Ω} {u v : Trajectory Ω}

namespace WindowPath

omit [MeasurableSpace Ω] [BorelSpace Ω] in
private theorem quadratic {a b : C(Ω,ℝ)} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖(a-a^2)-(b-b^2)‖ ≤ 3*‖a-b‖ := by
  rw [show (a-a^2)-(b-b^2) = (a-b)-(a-b)*(a+b) by ring]
  apply (norm_sub_le _ _).trans
  have hh := (norm_mul_le (a-b) (a+b)).trans
    (mul_le_mul_of_nonneg_left ((norm_add_le a b).trans (add_le_add ha hb)) (norm_nonneg _))
  linarith only [hh]

private theorem c_integrable (h : WindowPath R T U k w u)
    (hk : 0 < k) (ht : t ∈ Ioc 0 U) :
    IntervalIntegrable (fun r => R.act (k*(t-r)) (V.ν • (u.c r-(u.c r)^2))) volume 0 t := by
  have hc := h.cc.mono (Ioc_subset_Ioc_right ht.2)
  have hp := R.path_cont hk (t := t) (fun _ (hr : _ ∈ Ioc 0 t) => hr.2)
    (show ContinuousOn (fun r => V.ν • (u.c r-(u.c r)^2)) (Ioc 0 t) by fun_prop)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le]
  apply (integrableOn_const (C := V.ν*(1+1)) (by simp)).mono'
    (hp.aestronglyMeasurable measurableSet_Ioc)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  apply (R.contraction (mul_nonneg hk.le (sub_nonneg.mpr hr.2)) _).trans
  rw [norm_smul,Real.norm_of_nonneg V.growth.le]
  have hl := h.cap r ⟨hr.1,hr.2.trans ht.2⟩
  let _ : Nonempty Ω := nonempty_of_isProbabilityMeasure V.μ
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hl
    ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hl)))) V.growth.le

/-- At positive observation time the smoothed initial trace is identical
for both paths. No pointwise convergence of the seed at zero is needed. -/
theorem c_mild (h : WindowPath R T U k w u) (E : HeatExtension R)
    (hk : 0 < k) (hw : w ∈ admissible V T) (ht : t ∈ Ioc 0 U) :
    u.c t - exp (-V.ν*T) • E.act (k*t) w.1 =
      ∫ r in (0:ℝ)..t, R.act (k*(t-r)) (V.ν • (u.c r-(u.c r)^2)) := by
  let z := exp (-V.ν*T) • E.act (k*t) w.1
  let F := fun r => if r = 0 then z else R.act (k*(t-r)) (u.c r)
  have hc : ContinuousOn F (Icc 0 t) := by
    intro r hr
    rcases hr.1.eq_or_lt with he|he
    · subst r
      apply ContinuousWithinAt.mono (t := insert (0:ℝ) (Ioi 0))
      · rw [continuousWithinAt_insert_self,ContinuousWithinAt]
        simp only [F,ite_true]
        apply (E.trace hk ht.1 hw.1.1 h.trace).congr'
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (ite_eq_right (ne_of_gt hs)).symm
      · exact fun _ hs => hs.1.eq_or_lt.imp Eq.symm id
    · have hp := R.path_cont hk (t := t) (fun _ (hs : _ ∈ Ioc 0 t) => hs.2)
        (h.cc.mono (Ioc_subset_Ioc_right ht.2))
      have hsub : 𝓝[Icc 0 t] r ≤ 𝓝[Ioc 0 t] r := by
        apply nhdsWithin_le_of_mem
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds he)]
          with s hs hsp
        exact ⟨hsp,hs.2⟩
      rw [ContinuousWithinAt]
      unfold F
      rw [ite_eq_right he.ne']
      apply ((hp r ⟨he,hr.2⟩).tendsto.mono_left hsub).congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds he)] with s hs
      exact (ite_eq_right (ne_of_gt hs)).symm
  have hd (r) (hr : r ∈ Ioo 0 t) : HasDerivAt F
      (R.act (k*(t-r)) (V.ν • (u.c r-(u.c r)^2))) r := by
    have hr' : r ∈ Ioo 0 U := ⟨hr.1,hr.2.trans_le ht.2⟩
    apply (HeatFlow.backward hk hr.2 R.joint (fun _ hu => R.act_deriv (h.rc r hr') hu)
      (h.eqn r hr').third).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr.1] with s hs
    exact ite_eq_right (ne_of_gt hs)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le hc hd (c_integrable h hk ht)]
  simp [F,z,ht.1.ne',R.zero]

theorem catalyst_unique (h : WindowPath R T U k w u) (h' : WindowPath R T U k w v)
    (E : HeatExtension R) (hk : 0 < k) (hw : w ∈ admissible V T)
    (ht : t ∈ Icc 0 U) : u.c t = v.c t := by
  let f := fun r => ‖u.c r-v.c r‖
  let L := 3*V.ν
  have hL : 0 ≤ L := mul_nonneg (by norm_num) V.growth.le
  have hi : IntervalIntegrable f volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    have hc := (h.cc.sub h'.cc).norm.mono (Ioc_subset_Ioc_right ht.2)
    apply (integrableOn_const (C := (1:ℝ)+1) (by simp)).mono' (hc.aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr' : r ∈ Ioc 0 U := ⟨hr.1,hr.2.trans ht.2⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (add_le_add (h.cap _ hr') (h'.cap _ hr'))
  let F := fun y => ∫ r in (0:ℝ)..y, f r
  have hc : ContinuousOn F (Icc 0 t) := by
    have hh := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rwa [uIcc_of_le ht.1] at hh
  have hle (y) (hy : y ∈ Icc 0 t) : f y ≤ L*F y := by
    rcases hy.1.eq_or_lt with he|he
    · simp [← he,f,F,h.dummy,h'.dummy]
    have hy' : y ∈ Ioc 0 U := ⟨he,hy.2.trans ht.2⟩
    have hd := congrArg₂ (· - ·) (h.c_mild E hk hw hy') (h'.c_mild E hk hw hy')
    rw [sub_sub_sub_cancel_right,← intervalIntegral.integral_sub
      (c_integrable h hk hy') (c_integrable h' hk hy')] at hd
    unfold f F
    rw [hd,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le he.le
    · apply Eventually.of_forall
      intro r hr
      have hr' : r ∈ Ioc 0 U := ⟨hr.1,hr.2.trans hy'.2⟩
      rw [← map_sub,← smul_sub]
      apply (R.contraction (mul_nonneg hk.le (sub_nonneg.mpr hr.2)) _).trans
      rw [norm_smul,Real.norm_of_nonneg V.growth.le]
      exact (mul_le_mul_of_nonneg_left (quadratic (h.cap _ hr') (h'.cap _ hr')) V.growth.le).trans_eq
        (by unfold L; ring)
    · exact (hi.mono_set (by rw [uIcc_of_le he.le,uIcc_of_le ht.1]; exact Icc_subset_Icc_right hy.2)).const_mul L
  have hF := gronwall_variable (C := 0) ht.1 hc (continuousOn_const (c := L))
    (fun _ _ => hL) (fun y hy => by
      rw [zero_add]
      exact intervalIntegral.integral_mono_on hy.1
        (hi.mono_set (by rw [uIcc_of_le hy.1,uIcc_of_le ht.1]; exact Icc_subset_Icc_right hy.2))
        ((continuousOn_const.mul (hc.mono (Icc_subset_Icc_right hy.2))).intervalIntegrable_of_Icc hy.1)
        (fun r hr => hle r ⟨hr.1,hr.2.trans hy.2⟩))
  rw [zero_mul] at hF
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((hle t (right_mem_Icc.mpr ht.1)).trans
    (mul_nonpos_of_nonneg_of_nonpos hL hF)))


theorem unique (h : WindowPath R T U k w u) (h' : WindowPath R T U k w v)
    (E : HeatExtension R) (hk : 0 < k) (hw : w ∈ admissible V T)
    (ht : t ∈ Icc 0 U) : u.c t = v.c t ∧ u.a t = v.a t ∧ u.b t = v.b t := by
  have hc := fun r (hr : r ∈ Icc 0 U) => h.catalyst_unique h' E hk hw hr
  have hu := R.substrates h.ca h.cb h.cc h.cap h.a₀ h.b₀ h.ra h.rb h.eqn
  have hv := R.substrates h'.ca h'.cb h'.cc h'.cap h'.a₀ h'.b₀ h'.ra h'.rb h'.eqn
  let f := fun r => max ‖u.a r-v.a r‖ ‖u.b r-v.b r‖
  let g := fun r => max (max ‖u.a r‖ ‖u.b r‖) (max ‖v.a r‖ ‖v.b r‖)
  have hf : ContinuousOn f (Icc 0 t) :=
    (((h.ca.sub h'.ca).norm.sup (h.cb.sub h'.cb).norm)).mono (Icc_subset_Icc_right ht.2)
  have hg : ContinuousOn g (Icc 0 U) :=
    (h.ca.norm.sup h.cb.norm).sup (h'.ca.norm.sup h'.cb.norm)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have h0 : 0 ≤ B := (norm_nonneg _).trans (hB t ht)
  let K := sourceCost V.δ₀ B
  have hK : 0 ≤ K := by
    have hδ := V.contrast
    unfold K sourceCost
    positivity
  have hs (r) (hr : r ∈ Icc 0 U) :
      ‖sourceA w.2 (u.a r) (u.b r) - sourceA w.2 (v.a r) (v.b r)‖ ≤ K*f r ∧
      ‖sourceB w.2 (u.a r) (u.b r) - sourceB w.2 (v.a r) (v.b r)‖ ≤ K*f r := by
    have he := (le_abs_self (g r)).trans (hB r hr)
    simp only [g,max_le_iff] at he
    exact source_difference he.1.1 he.1.2 he.2.1 he.2.2
      (by rw [abs_of_pos hw.2.1]; exact hw.2.2) (le_max_left _ _) (le_max_right _ _)
  have hle (y) (hy : y ∈ Icc 0 t) : f y ≤ 0+∫ r in (0:ℝ)..y, K*f r := by
    rw [zero_add]
    have hy' : y ∈ Icc 0 U := ⟨hy.1,hy.2.trans ht.2⟩
    have hi : IntervalIntegrable (fun r => K*f r) volume 0 y :=
      (continuousOn_const.mul (hf.mono (Icc_subset_Icc_right hy.2))).intervalIntegrable_of_Icc hy.1
    have hd (r) (hr : r ∈ Ioc 0 y) (x : ℝ) (hx : 0 ≤ x) (A B : C(Ω,ℝ))
        (hs : ‖A-B‖ ≤ K*f r) :
        ‖V.S (x*(y-r)) (u.c r*A) - V.S (x*(y-r)) (v.c r*B)‖ ≤ K*f r := by
      have hr' : r ∈ Ioc 0 U := ⟨hr.1,hr.2.trans hy'.2⟩
      rw [R.full,R.full,← map_sub,hc _ (Ioc_subset_Icc_self hr'),← mul_sub]
      exact (R.contraction (mul_nonneg hx (sub_nonneg.mpr hr.2)) _).trans
        ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (h'.cap _ hr')).trans hs))
    apply max_le
    · have he := congrArg₂ (· - ·) (hu.first y hy') (hv.first y hy')
      rw [sub_sub_sub_cancel_right,← intervalIntegral.integral_sub (hu.intA _ hy') (hv.intA _ hy')] at he
      rw [he]
      exact intervalIntegral.norm_integral_le_of_norm_le hy.1 (Eventually.of_forall
        fun r hr => hd r hr _ V.slow.le _ _ (hs r ⟨hr.1.le,hr.2.trans hy'.2⟩).1) hi
    · rw [hu.second y hy',hv.second y hy',
        ← intervalIntegral.integral_sub (hu.intB _ hy') (hv.intB _ hy')]
      exact intervalIntegral.norm_integral_le_of_norm_le hy.1 (Eventually.of_forall
        fun r hr => hd r hr _ (V.slow.le.trans V.order) _ _ (hs r ⟨hr.1.le,hr.2.trans hy'.2⟩).2) hi
  have hh := gronwall_variable ht.1 hf continuousOn_const (fun _ _ => hK) hle
  rw [zero_mul] at hh
  exact ⟨hc _ ht,sub_eq_zero.mp (norm_le_zero_iff.mp ((le_max_left _ _).trans hh)),
    sub_eq_zero.mp (norm_le_zero_iff.mp ((le_max_right _ _).trans hh))⟩

theorem unique_overlap {B : ℝ} (h : WindowPath R T U k w u) (h' : WindowPath R T B k w v)
    (E : HeatExtension R) (hk : 0 < k) (hw : w ∈ admissible V T)
    (ht : t ∈ Icc 0 (min U B)) : u.c t = v.c t ∧ u.a t = v.a t ∧ u.b t = v.b t :=
  (h.restrict (min_le_left U B)).unique (h'.restrict (min_le_right U B)) E hk hw ht

end WindowPath

theorem ClassicalPath.window (h : ClassicalPath R T k w u) : WindowPath R T T k w u :=
  ⟨h.a₀,h.b₀,h.dummy,h.trace,h.smoothTrace,h.ca,h.cb,h.cc,h.ra,h.rb,h.rc,h.eqn,h.positiveB,h.rangeC⟩

theorem ClassicalPath.unique (h : ClassicalPath R T k w u) (h' : ClassicalPath R T k w v)
    (E : HeatExtension R) (hk : 0 < k) (hw : w ∈ admissible V T)
    (ht : t ∈ Icc 0 T) : u.c t = v.c t ∧ u.a t = v.a t ∧ u.b t = v.b t :=
  h.window.unique h'.window E hk hw ht

end PlacementProofs
end
