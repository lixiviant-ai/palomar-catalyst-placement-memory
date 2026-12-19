module
public import Placement.MildTime
public import Placement.Restart

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]


variable {V : System Ω} {R : HeatFlow V}

/-- The heat evolution is differentiable away from zero, with a scale
invariant norm estimate. The derivative is in the operator norm. -/
structure HeatSmooth (R : HeatFlow V) where
  D : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)
  K : ℝ
  pos : 0 ≤ K
  deriv : ∀ t > 0, HasDerivAt R.act (D t) t
  estimate : ∀ t > 0, ‖D t‖ ≤ K/t

variable (H : HeatSmooth R)

theorem HeatSmooth.scale {t c : ℝ} (ht : 0 ≤ t) (hc : 1 ≤ c) (v : C(Ω,ℝ)) :
    ‖R.act (c*t) v - R.act t v‖ ≤ H.K*(c-1)*‖v‖ := by
  have hp := H.pos
  have hc' := sub_nonneg.mpr hc
  rcases ht.eq_or_lt with ht|ht
  · rw [← ht,mul_zero,sub_self,norm_zero]
    positivity
  have he := norm_image_sub_le_of_norm_deriv_le_segment' (a := t) (b := c*t) (f := R.act) (f' := H.D) (C := H.K/t)
    (fun s hs => (H.deriv s (ht.trans_le hs.1)).hasDerivWithinAt)
    (fun s hs => (H.estimate s (ht.trans_le hs.1)).trans
      (div_le_div_of_nonneg_left hp ht hs.1)) _ (right_mem_Icc.mpr (le_mul_of_one_le_left ht.le hc))
  rw [← sub_apply]
  apply ((R.act (c*t) - R.act t).le_opNorm v).trans
  exact mul_le_mul_of_nonneg_right (he.trans_eq (by field_simp)) (norm_nonneg _)

namespace LocalMild
variable {k T : ℝ} {u : ℝ → State Ω}

theorem flow_scale (hk : 0 ≤ k) (t : ℝ) (ht : 0 ≤ t) (c : ℝ) (hc : 1 ≤ c) (v : State Ω) :
    ‖flow R k (c*t) v - flow R k t v‖ ≤ H.K*(c-1)*‖v‖ := by
  have h0 := mul_nonneg H.pos (sub_nonneg.mpr hc)
  have hx (x : ℝ) (hx : 0 ≤ x) (f : C(Ω,ℝ)) (hf : ‖f‖ ≤ ‖v‖) :
      ‖R.act (x*(c*t)) f - R.act (x*t) f‖ ≤ H.K*(c-1)*‖v‖ := by
    rw [mul_left_comm]
    exact (H.scale (mul_nonneg hx ht) hc f).trans (mul_le_mul_of_nonneg_left hf h0)
  have hv : ‖v‖ ≤ ‖v‖ := le_rfl
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff] at hv
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
  exact ⟨hx _ V.slow.le _ hv.1,hx _ (V.slow.le.trans V.order) _ hv.2.1,hx _ hk _ hv.2.2⟩

include H in
theorem Mild.time_bound (m : Mild R k T u) {a : ℝ} (ha : 0 < a) (hat : a ≤ T) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc a T, ∀ s ∈ Icc a T,
      ‖u s-u t‖ ≤ D*|s-t| := by
  obtain ⟨B,hB⟩ := m.bounded
  have hb := (norm_nonneg _).trans (hB a ⟨ha,hat⟩)
  let d := a/2
  have hd : 0 < d := by unfold d; positivity
  have hda : d < a := by unfold d; linarith
  let w := fun r => u (d+r)
  have hs : MapsTo (fun r => d+r) (Icc 0 (T-d)) (Ioc 0 T) :=
    fun r hr => ⟨add_pos_of_pos_of_nonneg hd hr.1,by linarith [hr.2]⟩
  have hw : ContinuousOn w (Icc 0 (T-d)) :=
    m.cont.comp (continuousOn_const.add continuousOn_id) hs
  have hL : 0 ≤ lip V.ν B := by unfold lip; positivity
  have hx : MildTime.Bounds (fun t => flow R k (max 0 t)) (force V.ν) w (u d)
      (T-d) H.K (lip V.ν B*B) (lip V.ν B) := by
    refine ⟨H.pos,mul_nonneg hL hb,hL,hw,?_,?_,?_,flow_cont R k m.rate,?_,?_,?_,?_⟩
    · have hf : Continuous (force (Ω := Ω) V.ν) := by unfold force; fun_prop
      exact hf.comp_continuousOn hw
    · intro r hr
      have he := force_lip (ν := V.ν) _ (hB _ (hs hr)) 0 (by simpa using hb)
      rw [show force V.ν (0:State Ω) = 0 by simp [force],sub_zero,sub_zero] at he
      exact he.trans (mul_le_mul_of_nonneg_left (hB _ (hs hr)) hL)
    · exact fun t ht s hst => force_lip _ (hB _ (hs ht)) _ (hB _ (hs hst))
    · exact fun t _ => flow_norm R m.rate (le_max_left 0 t)
    · intro t _
      simp [flow]
    · intro t ht c hc v
      rw [max_eq_right ht,max_eq_right (mul_nonneg (zero_le_one.trans hc) ht)]
      exact flow_scale H m.rate t ht c hc v
    · intro t ht
      rw [max_eq_right ht.1]
      apply (m.restart d hd t ht.1 (hs ht).2).trans
      congr 1
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le ht.1] at hr
      simp only [w,max_eq_right (sub_nonneg.mpr hr.2)]
  obtain ⟨D,hD,h⟩ := MildTime.lipschitz hx (sub_pos.mpr hda) (by linarith)
  refine ⟨D,hD,?_⟩
  intro t ht s hs'
  have hr (x : ℝ) (hx : x ∈ Icc a T) : x-d ∈ Icc (a-d) (T-d) :=
    ⟨by linarith [hx.1],by linarith [hx.2]⟩
  simpa only [w,add_sub_cancel,sub_sub_sub_cancel_right,show ∀ x : ℝ, d+(x-d)=x by intro; ring] using h _ (hr t ht) _ (hr s hs')

end LocalMild
end PlacementProofs

