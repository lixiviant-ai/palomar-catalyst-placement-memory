module
public import Placement.Observation


@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

namespace WindowPath
variable {V : System Ω} {R : HeatFlow V} {T k : ℝ} {w : Initial Ω} {u : Trajectory Ω}

theorem lower_catalyst {d t m : ℝ} (h : WindowPath R T t k w u) (hk : 0 < k)
    (hd : 0 < d) (hdt : d ≤ t) (hm : ∀ r ∈ Ioo d t, ∀ z, m ≤ u.c r z) (z : Ω) :
    exp (V.ν*m*d)*(R.act (k*(t-d)) (u.c d) z - 1) ≤
    exp (V.ν*m*t)*(u.c t z - 1) := by
  let L : C(Ω,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ z
  let f := fun r => exp (V.ν*m*r)*(L (R.act (k*(t-r)) (u.c r)) - 1)
  have hc := R.path_cont (t := t) hk (fun _ (hr : _ ∈ Icc d t) => hr.2)
    (h.cc.mono fun _ hr => ⟨hd.trans_le hr.1,hr.2⟩)
  have cf : ContinuousOn f (Icc d t) :=
    ContinuousOn.mul (by fun_prop) ((L.continuous.comp_continuousOn hc).sub continuousOn_const)
  have deriv_pos (r) (hr : r ∈ interior (Icc d t)) : ∃ v, HasDerivAt f v r ∧ 0 ≤ v := by
    rw [interior_Icc] at hr
    have hi : r ∈ Ioo 0 t := ⟨hd.trans hr.1,hr.2⟩
    have hx := HeatFlow.backward hk hr.2 R.joint
      (fun a ha => R.act_deriv (h.rc r hi) ha) (h.eqn r hi).third
    refine ⟨_,(((hasDerivAt_id' r).const_mul (V.ν*m)).exp).mul
      ((L.hasFDerivAt.comp_hasDerivAt r hx).sub_const 1),?_⟩
    have hs := mul_nonneg hk.le (sub_nonneg.mpr hr.2.le)
    have hg := R.positive _ hs (u.c r - (u.c r)^2 + m • (u.c r - 1)) (by
      intro x
      simp only [ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.pow_apply,
        ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hm r hr x))
        (sub_nonneg.mpr (h.rangeC r ⟨hi.1,hi.2.le⟩ x).2)]) z
    rw [map_add,map_smul,map_sub _ (u.c r) 1,R.constants _ hs] at hg
    simp only [ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
      ContinuousMap.one_apply,smul_eq_mul] at hg
    simp only [map_smul,smul_eq_mul,L,ContinuousMap.evalCLM_apply]
    nlinarith only [mul_nonneg (mul_pos (exp_pos (V.ν*m*r)) V.growth).le hg]
  have ha := monotoneOn_of_deriv_nonneg (convex_Icc d t) cf
    (fun r hr => (deriv_pos r hr).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun r hr => by obtain ⟨_,hv,hv'⟩ := deriv_pos r hr; rwa [hv.deriv])
    (left_mem_Icc.mpr hdt) (right_mem_Icc.mpr hdt) hdt
  unfold f at ha
  rw [sub_self,mul_zero,R.zero] at ha
  exact ha


theorem saturation (h : ∀ t > 0, WindowPath R T t k w u)
    (hk : 0 < k) (hw : w ∈ admissible V T) : Tendsto u.c atTop (𝓝 1) := by
  have htr := (h 1 one_pos).trace.moment_limit hw.1.1 1
  simp only [ContinuousMap.one_apply,mul_one,hw.1.2.2] at htr
  obtain ⟨d,hd,hm⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and (htr.eventually (lt_mem_nhds
    (exp_pos _)))).exists
  change 0 < d at hd
  let a := average V.μ (u.c d)
  have ha : 0 < a := hm
  let v := removeMean V.μ (u.c d)
  have hv : average V.μ v = 0 := by
    change moment V.μ 1 (u.c d - moment V.μ 1 (u.c d) • (1:C(Ω,ℝ))) = 0
    rw [map_sub,map_smul,moment_one,smul_eq_mul,mul_one,sub_self]
  have hg : Tendsto (fun t : ℝ => k*(t-d)) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact (tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop hk
  have ht := ((tendsto_exp_neg_atTop_nhds_zero.comp hg).const_mul (V.M/2)).mul_const ‖v‖
  rw [mul_zero,zero_mul] at ht
  have he : ∀ᶠ t in atTop, ∀ z, a/2 ≤ u.c t z := by
    filter_upwards [eventually_ge_atTop d, ht.eventually (gt_mem_nhds (half_pos ha))] with t hdt hx z
    have hs := mul_nonneg hk.le (sub_nonneg.mpr hdt)
    have hu := h t (hd.trans_le hdt)
    have hl := hu.lower_catalyst hk hd hdt (m := 0)
      (fun r hr y => (hu.rangeC r ⟨hd.trans hr.1,hr.2.le⟩ y).1) z
    simp only [mul_zero,zero_mul,exp_zero,one_mul] at hl
    have hb := ((R.act (k*(t-d)) v).norm_coe_le_norm z).trans_lt
      ((R.gap _ hs v hv).trans_lt hx)
    change ‖R.act (k*(t-d)) (u.c d - a • (1:C(Ω,ℝ))) z‖ < a/2 at hb
    rw [map_sub,map_smul,R.constants _ hs,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
      ContinuousMap.one_apply,smul_eq_mul,mul_one,Real.norm_eq_abs] at hb
    linarith [(abs_lt.mp hb).1]
  obtain ⟨s,hs⟩ := eventually_atTop.1 (he.and (eventually_gt_atTop (0:ℝ)))
  have hs0 := (hs s le_rfl).2
  have hp := mul_pos V.growth (half_pos ha)
  have hh := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hp)).const_mul
    (exp (V.ν*(a/2)*s))
  rw [mul_zero] at hh
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hh
  filter_upwards [eventually_ge_atTop s] with t hst
  have hu := h t (hs0.trans_le hst)
  change ‖u.c t - 1‖ ≤ exp (V.ν*(a/2)*s)*exp (-(V.ν*(a/2)*t))
  rw [exp_neg,← div_eq_mul_inv]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  have hl := hu.lower_catalyst hk hs0 hst (m := a/2) (fun r hr => (hs r hr.1.le).1) z
  have hz := R.positive _ (mul_nonneg hk.le (sub_nonneg.mpr hst)) (u.c s)
    (fun y => (hu.rangeC s ⟨hs0,hst⟩ y).1) z
  rw [Real.norm_eq_abs,ContinuousMap.sub_apply,ContinuousMap.one_apply,
    abs_of_nonpos (sub_nonpos.mpr (hu.rangeC t ⟨hs0.trans_le hst,le_rfl⟩ z).2),
    le_div_iff₀ (exp_pos _)]
  nlinarith only [hl,mul_nonneg (exp_pos (V.ν*(a/2)*s)).le hz]

end WindowPath

open CatalystPlacement
theorem Continuation.catalyst {V : Vessel Ω} {H : Heat V} {b : Trials H}
    {w : ℕ → (Ω → ℝ) × ℝ} {u : ℕ → CatalystPlacement.Fields Ω}
    (h : Continuation b w u) (i : ℕ) (hw : w i ∈ seeds V (b.T i)) :
    Tendsto (u i).c atTop (𝓝 1) :=
  WindowPath.saturation (h.path i) (b.rate i) hw

end PlacementProofs
