module
public import Placement.Start
public import Placement.Rough

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace PlacementProofs.LocalMild
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : System Ω} {R : HeatFlow V} {k T U : ℝ}
  {a b : C(Ω,ℝ)} {w : Initial Ω} {u : ℝ → State Ω}

def seedInput (V : System Ω) (T : ℝ) (w : Initial Ω) : Ω → ℝ :=
  fun x => exp (-V.ν*T)*w.1 x

theorem seed_integrable (hw : w ∈ admissible V T) : Integrable (seedInput V T w) V.μ :=
  hw.1.1.const_mul _

theorem seed_range (hw : w ∈ admissible V T) :
    ∀ᵐ x ∂V.μ, seedInput V T w x ∈ Icc 0 1 := by
  filter_upwards [hw.1.2.1] with x hx
  refine ⟨mul_nonneg (exp_pos _).le hx.1,?_⟩
  unfold seedInput
  rw [neg_mul]
  exact (mul_le_mul_of_nonneg_left hx.2 (exp_pos _).le).trans_eq (mul_inv_cancel₀ (exp_pos _).ne')

def heatInput (E : HeatExtension R) (k : ℝ) (hw : w ∈ admissible V T) (t : ℝ) :=
  E.op (k*t) ((seed_integrable hw).toL1 (seedInput V T w))

variable {E : HeatExtension R} {hw : w ∈ admissible V T}

theorem heatInput_continuous_seed {f : C(Ω,ℝ)} (hf : w.1 = ⇑f)
    (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    heatInput E k hw t = R.act (k*t) (exp (-V.ν*T) • f) := by
  unfold heatInput
  rw [← E.agrees _ (mul_pos hk ht)]
  have he : seedInput V T w = ⇑(exp (-V.ν*T) • f) := by
    funext x
    simp [seedInput,hf]
  congr 1
  exact (Integrable.toL1_eq_toL1_iff _ _ _ _).mpr (Eventually.of_forall (congrFun he))

theorem Started.smooth (s : Started R k U a b (heatInput E k hw) u)
    (hU : 0 < U) (hk : 0 < k) (f : C(Ω,ℝ)) (hf : w.1 = ⇑f) :
    ∃ v : ℝ → C(Ω,ℝ), Continuous v ∧ v 0 = exp (-V.ν*T) • f ∧
      EqOn (fun t => if t = 0 then 0 else (u t).2.2) v (Ioc 0 U) := by
  let z := exp (-V.ν*T) • f
  let v := fun t => (u t).2.2 - heatInput E k hw t + R.act (k*t) z
  have he (t) (ht : 0 < t) : v t = (u t).2.2 := by
    unfold v
    rw [heatInput_continuous_seed hf hk ht]
    exact sub_add_cancel _ _
  have hc : ContinuousOn v (Icc 0 U) := by
    intro r hr
    rcases hr.1.eq_or_lt with h|h
    · subst r
      have hx : ContinuousOn (fun t => R.act (k*t) z) (Icc 0 U) :=
        R.joint.comp ((continuousOn_const.mul continuousOn_id).prodMk continuousOn_const)
          fun _ h => ⟨mul_nonneg hk.le h.1,trivial⟩
      exact s.correction.continuousWithinAt.add (hx 0 hr)
    · have hsub : Ioc 0 U ∈ 𝓝[Icc 0 U] r := by
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)]
          with y hy h'
        exact ⟨h',hy.2⟩
      have ht := (s.cont.snd.snd r ⟨h,hr.2⟩).tendsto.mono_left (nhdsWithin_le_of_mem hsub)
      rw [ContinuousWithinAt,he r h]
      apply ht.congr'
      filter_upwards [hsub] with y hy
      exact (he y hy.1).symm
  let stop := fun t => max 0 (min U t)
  refine ⟨v ∘ stop,hc.comp_continuous (by unfold stop; fun_prop)
    (fun _ => ⟨le_max_left _ _,max_le hU.le (min_le_left _ _)⟩),?_,?_⟩
  · simp [v,stop,z,min_eq_right hU.le,s.initialC,R.zero]
  · intro t ht
    simp only [Function.comp_apply,stop,min_eq_right ht.2,max_eq_right ht.1.le,
      he t ht.1,ite_eq_right ht.1.ne']

variable [NormalSpace Ω] [V.μ.WeaklyRegular] [Measure.IsOpenPosMeasure V.μ]

theorem Started.seed_trace (s : Started R k U a b (heatInput E k hw) u)
    (hk : 0 < k) :
    SeedTrace V T w.1 (fun t => if t = 0 then 0 else (u t).2.2) := by
  have hh := (E.rough_data (seed_integrable hw) (seed_range hw) hk).2.2
  have hc := ((HeatExtension.embed V).continuous.continuousAt.comp
    s.correction).continuousWithinAt (s := Ioi 0) |>.tendsto
  simp only [Function.comp_def,s.initialC,sub_self,map_zero] at hc
  have hm := hc.add hh
  simp only [map_sub,zero_add] at hm
  change Tendsto (fun t => HeatExtension.embed V (u t).2.2 - HeatExtension.embed V (heatInput E k hw t) +
    HeatExtension.embed V (heatInput E k hw t)) (𝓝[>] 0)
      (𝓝 ((seed_integrable hw).toL1 (seedInput V T w))) at hm
  simp only [sub_add_cancel] at hm
  rw [tendsto_iff_norm_sub_tendsto_zero] at hm
  refine hm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn := (field_integrable V.μ (u t).2.2).sub (seed_integrable hw)
  rw [HeatExtension.embed_eq,← Integrable.toL1_sub,Integrable.norm_toL1]
  simp only [ite_eq_right (ne_of_gt ht)]
  simpa only [Real.norm_eq_abs,Pi.sub_apply,seedInput,edist_zero_right] using
    (integral_norm_eq_lintegral_enorm hn.aestronglyMeasurable).symm

theorem Started.traces (s : Started R k U a b (heatInput E k hw) u)
    (hU : 0 < U) (hk : 0 < k) :
    SeedTrace V T w.1 (fun t => if t = 0 then 0 else (u t).2.2) ∧
    ∀ f : C(Ω,ℝ), w.1 = ⇑f → ∃ v : ℝ → C(Ω,ℝ), Continuous v ∧
      v 0 = exp (-V.ν*T) • f ∧ EqOn (fun t => if t = 0 then 0 else (u t).2.2) v (Ioc 0 U) :=
  ⟨s.seed_trace hk,s.smooth hU hk⟩

end PlacementProofs.LocalMild
end
