module
public import Placement.SeedTrace

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

namespace HeatFlow

private def clipped (v : C(Ω,ℝ)) : C(Ω,ℝ) :=
  ⟨fun x => min (max (v x) 0) 1,by fun_prop⟩

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
private lemma clipped_range (v : C(Ω,ℝ)) (x : Ω) : clipped v x ∈ Icc 0 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
private lemma clipped_nearest (v : C(Ω,ℝ)) (x : Ω) {y : ℝ} (hy : y ∈ Icc 0 1) :
    |v x - clipped v x| ≤ |v x - y| := by
  change |v x - min (max (v x) 0) 1| ≤ _
  rcases le_total (v x) 0 with hl | hl
  · rw [max_eq_right hl,min_eq_left zero_le_one,sub_zero,abs_of_nonpos hl]
    exact le_trans (by linarith [hy.1]) (neg_le_abs _)
  rw [max_eq_left hl]
  rcases le_total (v x) 1 with hu | hu
  · rw [min_eq_left hu,sub_self,abs_zero]
    exact abs_nonneg _
  rw [min_eq_right hu,abs_of_nonneg (sub_nonneg.mpr hu)]
  exact le_trans (by linarith [hy.2]) (le_abs_self _)

variable {V : System Ω} (R : HeatFlow V) {T U k B : ℝ} {f : Ω → ℝ} {c : ℝ → C(Ω,ℝ)}

private def defect (V : System Ω) (v : C(Ω,ℝ)) := massNorm V.μ (v-clipped v)

private lemma defect_pos (V : System Ω) (v : C(Ω,ℝ)) : 0 ≤ defect V v :=
  integral_nonneg fun _ => abs_nonneg _

private lemma defect_bound (V : System Ω) (v w : C(Ω,ℝ)) (hw : ∀ x, w x ∈ Icc 0 1) :
    defect V v ≤ massNorm V.μ (v-w) :=
  integral_mono (field_integrable V.μ (v-clipped v)).abs (field_integrable V.μ (v-w)).abs
    (fun x => clipped_nearest v x (hw x))

private lemma defect_add (V : System Ω) (v w : C(Ω,ℝ)) :
    defect V v ≤ defect V w + ‖v-w‖ := by
  apply (defect_bound V v (clipped w) (clipped_range w)).trans
  have h := (abs_le.mp (mass_lipschitz (μ := V.μ) (v-clipped w) (w-clipped w))).2
  rw [sub_sub_sub_cancel_right] at h
  exact sub_le_iff_le_add'.mp h

private lemma defect_cont (V : System Ω) : Continuous (defect V) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  refine Metric.continuousAt_iff.mpr fun ε he => ⟨ε,he,fun b hb => ?_⟩
  rw [Real.dist_eq,abs_lt]
  rw [dist_eq_norm] at hb
  have h := defect_add V a b
  rw [norm_sub_rev] at h
  constructor <;> linarith [defect_add V b a]

private lemma defect_zero [Measure.IsOpenPosMeasure V.μ] (v : C(Ω,ℝ))
    (h : defect V v ≤ 0) (x : Ω) : v x ∈ Icc 0 1 := by
  have he := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _)
    (field_integrable V.μ (v-clipped v)).abs).mp (le_antisymm h (defect_pos V v))
  have hh : (fun y => |(v-clipped v) y|) = fun _ => 0 :=
    Measure.eq_of_ae_eq he (v-clipped v).continuous.abs continuous_const
  have hx : |v x - clipped v x| = 0 := congrFun hh x
  rw [sub_eq_zero.mp (abs_eq_zero.mp hx)]
  exact clipped_range v x

private lemma defect_heat {u : ℝ} (hu : 0 ≤ u) (v : C(Ω,ℝ)) :
    defect V (R.act u v) ≤ defect V v := by
  have hr (x : Ω) : R.act u (clipped v) x ∈ Icc 0 1 := by
    refine ⟨R.positive _ hu _ (fun y => (clipped_range v y).1) x,?_⟩
    have h := R.order hu (u := clipped v) (v := 1) (fun y => (clipped_range v y).2) x
    rwa [R.constants u hu,ContinuousMap.one_apply] at h
  apply (defect_bound V _ _ hr).trans
  rw [← map_sub]
  exact R.l1 hu _

private lemma euler_scalar {x y ν h : ℝ} (hy : y ∈ Icc 0 1) (hx : |x| ≤ B)
    (hν : 0 < ν) (hh : 0 ≤ h) (hs : h*ν ≤ 1) :
    y+h*(ν*(y-y^2)) ∈ Icc 0 1 ∧
    |x+h*(ν*(x-x^2))-(y+h*(ν*(y-y^2)))| ≤
      exp (ν*(1+B)*h)*|x-y| := by
  constructor
  · have hp := mul_nonneg (mul_nonneg hh hν.le) hy.1
    have hu := (mul_le_of_le_one_left hy.1 hs).trans hy.2
    constructor
    · nlinarith [mul_nonneg hp (sub_nonneg.mpr hy.2),hy.1]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hy.2)]
  rw [show x+h*(ν*(x-x^2))-(y+h*(ν*(y-y^2))) = (1+h*ν*(1-y-x))*(x-y) by ring,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (abs_add_le _ _).trans
  rw [abs_one,abs_mul,abs_of_nonneg (mul_nonneg hh hν.le)]
  have hv : |1-y-x| ≤ 1+B := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
    linarith [hy.1]
  linarith only [mul_le_mul_of_nonneg_left hv (mul_nonneg hh hν.le),add_one_le_exp (ν*(1+B)*h)]

private lemma defect_euler (V : System Ω) (v : C(Ω,ℝ)) (hb : ‖v‖ ≤ B)
    {h : ℝ} (hh : 0 ≤ h) (hs : h*V.ν ≤ 1) :
    defect V (v+h • V.ν • (v-v^2)) ≤ exp (V.ν*(1+B)*h)*defect V v := by
  let w := clipped v
  let g (a : C(Ω,ℝ)) := a+h • V.ν • (a-a^2)
  have hstep (x : Ω) : g w x ∈ Icc 0 1 ∧
      |(g v - g w) x| ≤ exp (V.ν*(1+B)*h)*|(v-w) x| := by
    have hx : |v x| ≤ B := by rw [← Real.norm_eq_abs]; exact (v.norm_coe_le_norm x).trans hb
    simpa only [g,ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
      ContinuousMap.pow_apply,smul_eq_mul] using! euler_scalar (clipped_range v x) hx V.growth hh hs
  apply (defect_bound V (g v) (g w) (fun x => (hstep x).1)).trans
  unfold defect massNorm
  rw [← integral_const_mul]
  exact integral_mono (field_integrable V.μ (g v - g w)).abs
    ((field_integrable V.μ (v-w)).abs.const_mul _) (fun x => (hstep x).2)

private lemma defect_trace (hf : CappedSeed V.μ (exp (-(V.ν*T))) f)
    (hs : SeedTrace V T f c) : Tendsto (fun r => defect V (c r)) (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero (fun _ => defect_pos V _) _ hs
  intro r
  apply integral_mono_ae (field_integrable V.μ (c r-clipped (c r))).abs
    ((field_integrable V.μ (c r)).sub (hf.1.const_mul (exp (-V.ν*T)))).abs
  filter_upwards [hf.2.1] with x hx
  apply clipped_nearest (c r) x
  simp only [neg_mul]
  exact ⟨mul_nonneg (exp_pos _).le hx.1,
    (mul_le_mul_of_nonneg_left hx.2 (exp_pos _).le).trans_eq
      (mul_inv_cancel₀ (exp_pos _).ne')⟩

private def defectAt (V : System Ω) (c : ℝ → C(Ω,ℝ)) (r : ℝ) :=
  if r = 0 then 0 else defect V (c r)

private lemma defect_continuous (hf : CappedSeed V.μ (exp (-(V.ν*T))) f)
    (hs : SeedTrace V T f c) (hc : ContinuousOn c (Ioc 0 U)) :
    ContinuousOn (defectAt V c) (Icc 0 U) := by
  intro r hr
  rcases hr.1.eq_or_lt with he | hp
  · subst r
    apply ContinuousWithinAt.mono (t := insert (0:ℝ) (Ioi 0))
    · rw [continuousWithinAt_insert_self,ContinuousWithinAt]
      simp only [defectAt,ite_true]
      apply (defect_trace hf hs).congr'
      filter_upwards [self_mem_nhdsWithin] with s h
      exact (ite_eq_right (ne_of_gt h)).symm
    · intro s h
      exact h.1.eq_or_lt.imp Eq.symm id
  · have hd := (defect_cont V).continuousAt.comp_continuousWithinAt (hc r ⟨hp,hr.2⟩)
    rw [ContinuousWithinAt,defectAt,ite_eq_right hp.ne']
    have hsub : 𝓝[Icc 0 U] r ≤ 𝓝[Ioc 0 U] r := by
      apply nhdsWithin_le_of_mem
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)]
        with s h hsp
      exact ⟨hsp,h.2⟩
    apply (hd.tendsto.mono_left hsub).congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)] with s h
    exact (ite_eq_right (ne_of_gt h)).symm

private lemma defect_step (hk : 0 ≤ k) {r ε : ℝ} (hb : ‖c r‖ ≤ B)
    (hr : R.regular (c r)) (hd : HasDerivAt c (k • V.L (c r) + V.ν • (c r-(c r)^2)) r)
    (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      defect V (c (r+h)) ≤ exp (V.ν*(1+B)*h)*defect V (c r) + ε*h := by
  let S := fun h => (R.act (k*h)).toLinearMap
  have hz : ∀ v, S 0 v = v := by
    intro v
    change R.act (k*0) v = v
    rw [mul_zero,R.zero]
  have hc (v : C(Ω,ℝ)) : Tendsto (fun h => S h v) (𝓝[>] 0) (𝓝 v) := by
    have hh : Tendsto (fun h => (k*h,v)) (𝓝[>] (0:ℝ)) (𝓝[Ici 0 ×ˢ univ] (0,v)) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have hh : Continuous (fun h : ℝ => (k*h,v)) := by fun_prop
        simpa using hh.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
      · filter_upwards [self_mem_nhdsWithin] with h hp
        exact ⟨mul_nonneg hk (le_of_lt hp),trivial⟩
    have hlim := (R.joint (0,v) ⟨le_rfl,trivial⟩).tendsto.comp hh
    simpa only [Function.comp_def,R.zero] using! hlim
  have hg : HasDerivWithinAt (fun h => S h (c r)) (k • V.L (c r)) (Ici 0) 0 := by
    have h1 : HasDerivWithinAt (fun h => R.act h (c r)) (V.L (c r))
        (Ici 0) (k*0) := by rw [mul_zero]; exact hr
    have h2 : HasDerivAt (fun h : ℝ => k*h) k 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).const_mul k
    exact h1.scomp 0 h2.hasDerivWithinAt (fun _ h => mul_nonneg hk h)
  filter_upwards [split_step hz (hc _) hg hd he,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (one_div_pos.mpr V.growth))] with h herr hp hu
  have hh := le_of_lt hp
  have hs := (le_div_iff₀ V.growth).mp (le_of_lt hu)
  apply (defect_add V _ _).trans
  exact add_le_add ((R.defect_heat (mul_nonneg hk hh) _).trans (defect_euler V _ hb hh hs)) herr

/-- The invariant interval follows from the measurable seed trace and
boundedness of the classical solution on the positive time interval. No
nonnegativity or unit bound is assumed on the solution there. -/
theorem invariant_until [Measure.IsOpenPosMeasure V.μ] (hk : 0 ≤ k)
    (hf : CappedSeed V.μ (exp (-(V.ν*T))) f) (hs : SeedTrace V T f c)
    (hc : ContinuousOn c (Ioc 0 U)) (hb : ∀ t ∈ Ioc 0 U, ‖c t‖ ≤ B)
    (hr : ∀ t ∈ Ioo 0 U, R.regular (c t))
    (hd : ∀ t ∈ Ioo 0 U, HasDerivAt c (k • V.L (c t) + V.ν • (c t-(c t)^2)) t)
    (t : ℝ) (ht : t ∈ Ioc 0 U) (x : Ω) : c t x ∈ Icc 0 1 := by
  let K := V.ν*(1+B)
  have hB := (norm_nonneg _).trans (hb t ht)
  have hK : 0 ≤ K := mul_nonneg V.growth.le (by linarith)
  let D := fun r => exp (-K*r)*defectAt V c r
  have hcont : ContinuousOn D (Icc 0 t) :=
    (show ContinuousOn (fun r => exp (-K*r)) (Icc 0 t) by fun_prop).mul
      ((defect_continuous hf hs hc).mono (Icc_subset_Icc le_rfl ht.2))
  have hdec : D t ≤ D 0 := by
    apply right_decrease ht.1 hcont
    intro r hrt ε he
    have h : r ∈ Ioo 0 U := ⟨hrt.1,hrt.2.trans_le ht.2⟩
    filter_upwards [R.defect_step hk (hb r (Ioo_subset_Ioc_self h)) (hr r h) (hd r h) he,
      self_mem_nhdsWithin] with u hu hp
    have hp' : 0 < u := hp
    have hru := add_pos h.1 hp'
    simp only [D,defectAt,ite_eq_right hru.ne',ite_eq_right h.1.ne']
    apply (mul_le_mul_of_nonneg_left hu (exp_pos (-K*(r+u))).le).trans
    rw [mul_add,← mul_assoc,← exp_add,show -K*(r+u)+V.ν*(1+B)*u = -K*r by unfold K; ring]
    exact add_le_add le_rfl (mul_le_of_le_one_left (mul_pos he hp').le
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) hru.le)))
  simp only [D,defectAt,ite_eq_right ht.1.ne',ite_true,mul_zero] at hdec
  exact defect_zero (V := V) _ (nonpos_of_mul_nonpos_right hdec (exp_pos _)) x

theorem invariant [Measure.IsOpenPosMeasure V.μ] (hk : 0 ≤ k)
    (hf : CappedSeed V.μ (exp (-(V.ν*T))) f) (hs : SeedTrace V T f c)
    (hc : ContinuousOn c (Ioc 0 T)) (hb : ∀ t ∈ Ioc 0 T, ‖c t‖ ≤ B)
    (hr : ∀ t ∈ Ioo 0 T, R.regular (c t))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt c (k • V.L (c t) + V.ν • (c t-(c t)^2)) t)
    (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Ω) : c t x ∈ Icc 0 1 := by
  exact R.invariant_until hk hf hs hc hb hr hd t ht x

end HeatFlow
end PlacementProofs
end
