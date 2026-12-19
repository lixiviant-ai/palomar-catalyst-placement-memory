module
public import Placement.Markov

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

namespace HeatFlow
variable {V : System Ω} (R : HeatFlow V)

omit [MeasurableSpace Ω] [BorelSpace Ω] in
theorem backward {P : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)} {c : ℝ → C(Ω,ℝ)}
    {F : C(Ω,ℝ)} {k t : ℝ}  {L : C(Ω,ℝ) → C(Ω,ℝ)} {r : ℝ} (hk : 0 < k) (hrt : r < t)
    (hjoint : ContinuousOn (fun z : ℝ × C(Ω,ℝ) => P z.1 z.2) (Ici 0 ×ˢ univ))
    (hgen : ∀ u > 0, HasDerivAt (fun v => P v (c r)) (P u (L (c r))) u)
    (hc : HasDerivAt c (k • L (c r) + F) r) :
    HasDerivAt (fun s => P (k*(t-s)) (c s)) (P (k*(t-r)) F) r := by
  let u := fun s => k*(t-s)
  have hp : 0 < u r := mul_pos hk (sub_pos.mpr hrt)
  have hu : Tendsto (fun h => u (r+h)) (𝓝[≠] 0) (𝓝 (u r)) := by
    have hl : Continuous (fun h => u (r+h)) := by unfold u; fun_prop
    simpa only [ContinuousWithinAt,add_zero] using hl.continuousWithinAt (s := {0}ᶜ) (x := 0)
  have hm := hu.prodMk_nhds hc.tendsto_slope_zero
  have h₁ := (hjoint _ (show (u r,k • L (c r) + F) ∈ Ici 0 ×ˢ univ
    from ⟨hp.le,trivial⟩)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hm,(hu.eventually (lt_mem_nhds hp)).mono
        (fun _ hh => ⟨hh.le,trivial⟩)⟩)
  have h₂ := ((hgen (u r) hp).scomp r
    (((hasDerivAt_id' r).const_sub t).const_mul k)).tendsto_slope_zero
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hsum := h₁.add h₂
  rw [map_add,map_smul,mul_neg_one,neg_smul,add_right_comm,
    add_neg_cancel,zero_add] at hsum
  apply hsum.congr'
  filter_upwards with h
  simp only [Function.comp_apply,u,map_smul,map_sub,← smul_add,sub_add_sub_cancel]


variable {T k t : ℝ} {a c G : ℝ → C(Ω,ℝ)}

theorem path_cont {I : Set ℝ} (hk : 0 < k) (hI : ∀ r ∈ I, r ≤ t)
    (hc : ContinuousOn c I) :
    ContinuousOn (fun r => R.act (k*(t-r)) (c r)) I :=
  R.joint.comp (f := fun r => (k*(t-r),c r))
    (ContinuousOn.prodMk (by fun_prop) hc)
    (fun r hr => ⟨mul_nonneg hk.le (sub_nonneg.mpr (hI r hr)),trivial⟩)

theorem represent (hk : 0 < k) (ht : t ∈ Icc 0 T)
    (ha : ContinuousOn a (Icc 0 T)) (hc : ContinuousOn c (Ioc 0 T))
    (hb : ∀ r ∈ Ioc 0 T, ‖c r‖ ≤ 1) (hG : ContinuousOn G (Icc 0 T))
    (hg : ∀ r ∈ Ioo 0 T, ∀ u > 0, HasDerivAt (fun v => R.act v (a r))
      (R.act u (V.L (a r))) u)
    (hd : ∀ r ∈ Ioo 0 T, HasDerivAt a (k • V.L (a r) + c r * G r) r) :
    IntervalIntegrable (fun r => V.S (k*(t-r)) (c r * G r)) volume 0 t ∧
    a t - V.S (k*t) (a 0) = ∫ r in (0:ℝ)..t, V.S (k*(t-r)) (c r * G r) := by
  simp only [R.full]
  have hs : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have ho : Ioc (0:ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hg' := hG.mono hs
  have hct := R.path_cont hk (t := t) (fun _ (h : _ ∈ Ioc 0 t) => h.2)
    ((hc.mono ho).mul (hg'.mono Ioc_subset_Icc_self))
  have hi : IntervalIntegrable (fun r => R.act (k*(t-r)) (c r * G r)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    apply ((hg'.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self).mono'
      (hct.aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (R.contraction (mul_nonneg hk.le (sub_nonneg.mpr hr.2)) _).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hb r (ho hr))))
  refine ⟨hi,?_⟩
  have hct' := R.path_cont hk (t := t) (fun _ (h : _ ∈ Icc 0 t) => h.2) (ha.mono hs)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hct'
    (fun r hr => backward hk hr.2 R.joint (hg r ⟨hr.1,hr.2.trans_le ht.2⟩)
      (hd r ⟨hr.1,hr.2.trans_le ht.2⟩)) hi
  simpa only [sub_self,mul_zero,R.zero,sub_zero] using he.symm

end HeatFlow
end PlacementProofs

