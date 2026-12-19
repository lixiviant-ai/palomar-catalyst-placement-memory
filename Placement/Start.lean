module
public import Placement.Restart

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace PlacementProofs.LocalMild
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : System Ω} {R : HeatFlow V} {k T K : ℝ}
  {a b : C(Ω,ℝ)} {c : ℝ → C(Ω,ℝ)}

structure Started (R : HeatFlow V) (k T : ℝ) (a b : C(Ω,ℝ))
    (c : ℝ → C(Ω,ℝ)) (u : ℝ → State Ω)  : Prop extends Mild R k T u where
  initialA : (u 0).1 = a
  initialB : (u 0).2.1 = b
  initialC : (u 0).2.2 = c 0
  ca : ContinuousOn (fun r => (u r).1) (Icc 0 T)
  cb : ContinuousOn (fun r => (u r).2.1) (Icc 0 T)
  correction : ContinuousAt (fun r => (u r).2.2 - c r) 0
  equation : ∀ t ∈ Icc 0 T, u t = orbit R a b c t +
    ∫ r in (0:ℝ)..t, flow R k (t-r) (force V.ν (u r))

theorem start_orbit (R : HeatFlow V) (hT : 0 ≤ T) (hk : 0 ≤ k)
    (ht : T ≤ horizon V.ν K)
    (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ K)
    (hc : ContinuousOn c (Ioc 0 T)) (hcap : ∀ r ∈ Ioc 0 T, ‖c r‖ ≤ K)
    (hc' : ∀ d > 0, ∀ t ≥ 0, d+t ≤ T → c (d+t) = R.act (k*t) (c d)) :
    ∃ u, Started R k T a b c u ∧ ∀ t ∈ Ioc 0 T, ‖u t‖ ≤ 2*K := by
  obtain ⟨v,hv,h₀,he⟩ := start R hT hk ht ha hb hc hcap
  let w := orbit R a b c
  let u (t : ℝ) := w t + v t
  have hw (d : ℝ) (hd : 0 < d) (t : ℝ) (ht : 0 ≤ t) (he : d+t ≤ T) :
      w (d+t) = flow R k t (w d) := by
    have hx := V.slow.le
    have hy := hx.trans V.order
    unfold w orbit flow
    rw [hc' d hd t ht he,mul_add,mul_add,add_comm (V.x*d),add_comm (V.y*d),
      R.evolution _ (mul_nonneg hx hd.le) _ (mul_nonneg hx ht),
      R.evolution _ (mul_nonneg hy hd.le) _ (mul_nonneg hy ht)]
  have aux (z : C(Ω,ℝ)) (d : ℝ) (hd : 0 ≤ d) :
      ContinuousOn (fun t => R.act (d*t) z) (Icc 0 T) :=
    R.joint.comp ((continuousOn_const.mul continuousOn_id).prodMk continuousOn_const)
      fun _ h => ⟨mul_nonneg hd h.1,trivial⟩
  have ha' := aux a _ V.slow.le
  have hb' := aux b _ (V.slow.le.trans V.order)
  have hu : ContinuousOn u (Ioc 0 T) := ((ha'.mono Ioc_subset_Icc_self).prodMk
    ((hb'.mono Ioc_subset_Icc_self).prodMk hc)).add hv.continuousOn
  have hbnd : ∀ t ∈ Ioc 0 T, ‖u t‖ ≤ 2*K := by
    intro t h
    rw [two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (he t ⟨h.1.le,h.2⟩).1)
    simp only [w,orbit,Prod.norm_def,max_le_iff]
    exact ⟨(R.contraction (mul_nonneg V.slow.le h.1.le) _).trans ha,
      (R.contraction (mul_nonneg (V.slow.le.trans V.order) h.1.le) _).trans hb,hcap t h⟩
  have heq (t : ℝ) (h : t ∈ Icc 0 T) : u t = w t +
      ∫ r in (0:ℝ)..t, flow R k (t-r) (force V.ν (u r)) :=
    congrArg (w t + ·) (he t h).2
  refine ⟨u,⟨restart_of_free hk hu ⟨_,hbnd⟩ hw (fun t h => heq t ⟨h.1.le,h.2⟩),
    ?_,?_,?_,ha'.add hv.fst.continuousOn,hb'.add hv.snd.fst.continuousOn,?_,heq⟩,hbnd⟩
  · simp [u,w,h₀,orbit,R.zero]
  · simp [u,w,h₀,orbit,R.zero]
  · simp [u,w,h₀,orbit]
  · simpa [u,w,orbit] using hv.snd.snd.continuousAt (x := 0)

theorem start_continuous (R : HeatFlow V) (hT : 0 ≤ T) (hk : 0 ≤ k)
    (ht : T ≤ horizon V.ν K) (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ K)
    {z : C(Ω,ℝ)} (hz : ‖z‖ ≤ K) :
    ∃ u, Started R k T a b (fun t => R.act (k*t) z) u ∧ u 0 = (a,b,z) ∧
      ContinuousOn u (Icc 0 T) ∧ ∀ t ∈ Ioc 0 T, ‖u t‖ ≤ 2*K := by
  have hc : ContinuousOn (fun t => R.act (k*t) z) (Icc 0 T) :=
    R.joint.comp ((continuousOn_const.mul continuousOn_id).prodMk continuousOn_const)
      fun _ h => ⟨mul_nonneg hk h.1,trivial⟩
  obtain ⟨u,hu,hbnd⟩ := start_orbit R hT hk ht ha hb (hc.mono Ioc_subset_Icc_self)
    (fun t h => (R.contraction (mul_nonneg hk h.1.le) _).trans hz)
    (fun d hd t h _ => by
      rw [mul_add,add_comm,R.evolution _ (mul_nonneg hk hd.le) _ (mul_nonneg hk h)])
  refine ⟨u,hu,Prod.ext hu.initialA (Prod.ext hu.initialB ?_),?_,hbnd⟩
  · simpa [R.zero] using hu.initialC
  have hcc : ContinuousOn (fun r => (u r).2.2) (Icc 0 T) := by
    intro r hr
    rcases hr.1.eq_or_lt with e|e
    · subst r
      simpa only [Pi.add_def,sub_add_cancel] using hu.correction.continuousWithinAt.add (hc 0 hr)
    · exact ((hu.cont.snd.snd r ⟨e,hr.2⟩).mono_of_mem_nhdsWithin (by
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds e)] with s hs ht
        exact ⟨ht,hs.2⟩))
  exact hu.ca.prodMk (hu.cb.prodMk hcc)

open HeatExtension
theorem start_rough [NormalSpace Ω] [V.μ.WeaklyRegular] [Measure.IsOpenPosMeasure V.μ]
    (E : HeatExtension R) (hT : 0 ≤ T) (hk : 0 < k)
    (ht : T ≤ horizon V.ν K) (hK : 1 ≤ K)
    (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ K)
    {f : Ω → ℝ} (hf : Integrable f V.μ) (hf' : ∀ᵐ z ∂V.μ, f z ∈ Icc 0 1) :
    let w := fun t => E.op (k*t) (hf.toL1 f)
    ∃ u, Started R k T a b w u ∧ (∀ t ∈ Ioc 0 T, ‖u t‖ ≤ 2*K) ∧
      Tendsto (fun t => embed V (u t).2.2) (𝓝[>] 0) (𝓝 (hf.toL1 f)) := by
  intro w
  obtain ⟨hc,hc',hl⟩ := E.rough_data hf hf' hk
  have hcap (r : ℝ) (hr : r ∈ Ioc 0 T) : ‖w r‖ ≤ K := by
    apply (ContinuousMap.norm_le _ (zero_le_one.trans hK)).mpr
    intro z
    rw [Real.norm_eq_abs,abs_of_nonneg (hc' r hr.1 z).1]
    exact (hc' r hr.1 z).2.trans hK
  obtain ⟨u,hu,hbnd⟩ := start_orbit R hT hk.le ht ha hb
    (hc.mono fun _ h => h.1) hcap (fun d hd t h _ => by
      rw [mul_add,add_comm,E.evolution _ (mul_pos hk hd) _ (mul_nonneg hk.le h)])
  refine ⟨u,hu,hbnd,?_⟩
  have hu' := ((embed V).continuous.continuousAt.comp hu.correction).continuousWithinAt
    (s := Ioi 0) |>.tendsto
  simpa only [Function.comp_apply,hu.initialC,sub_self,map_zero,zero_add,map_sub,
    sub_add_cancel] using hu'.add hl

end PlacementProofs.LocalMild
end
