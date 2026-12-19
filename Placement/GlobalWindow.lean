module
public import Placement.Uniqueness
public import Placement.Existence
public import Placement.AfterThreshold

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : System Ω} {R : HeatFlow V}
  {k T U t : ℝ} {w : Initial Ω} {u v : Trajectory Ω}

namespace WindowPath

theorem congr (h : WindowPath R T U k w u) (hU : 0 < U)
    (ha : EqOn v.a u.a (Icc 0 U)) (hb : EqOn v.b u.b (Icc 0 U))
    (hc : EqOn v.c u.c (Icc 0 U)) : WindowPath R T U k w v := by
  have hi := left_mem_Icc.mpr hU.le
  refine ⟨(ha hi).trans h.a₀,(hb hi).trans h.b₀,(hc hi).trans h.dummy,?_,?_,
    h.ca.congr ha,h.cb.congr hb,h.cc.congr (hc.mono Ioc_subset_Icc_self),?_,?_,?_,?_,?_,?_⟩
  · apply h.trace.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hU)] with t ht hb'
    rw [hc (show t ∈ Icc 0 U from ⟨le_of_lt ht,hb'⟩)]
  · intro f hf
    obtain ⟨g,hg,hg₀,hg'⟩ := h.smoothTrace f hf
    exact ⟨g,hg,hg₀,(hc.mono Ioc_subset_Icc_self).trans hg'⟩
  · intro r hr
    rw [ha (Ioo_subset_Icc_self hr)]
    exact h.ra r hr
  · intro r hr
    rw [hb (Ioo_subset_Icc_self hr)]
    exact h.rb r hr
  · intro r hr
    rw [hc (Ioo_subset_Icc_self hr)]
    exact h.rc r hr
  · intro r hr
    have ht := Ioo_subset_Icc_self hr
    have hi' := Icc_mem_nhds hr.1 hr.2
    have h' := h.eqn r hr
    constructor
    · rw [ha ht,hb ht,hc ht]
      exact h'.first.congr_of_eventuallyEq (ha.eventuallyEq_of_mem hi')
    · rw [ha ht,hb ht,hc ht]
      exact h'.second.congr_of_eventuallyEq (hb.eventuallyEq_of_mem hi')
    · rw [hc ht]
      exact h'.third.congr_of_eventuallyEq (hc.eventuallyEq_of_mem hi')
  · intro r hr
    rw [hb (Ioo_subset_Icc_self hr)]
    exact h.positiveB _ hr
  · intro r hr
    rw [hc (Ioc_subset_Icc_self hr)]
    exact h.rangeC _ hr

/-- Finite-horizon solutions with the same physical seed glue uniquely on
positive times. A single resulting trajectory can be used in every observation. -/
theorem global_path (E : HeatExtension R) (hk : 0 < k) (hw : w ∈ admissible V T)
    (hex : ∀ U > 0, ∃ u, WindowPath R T U k w u) :
    ∃ u, ∀ U > 0, WindowPath R T U k w u := by
  choose f hf using fun t : ℝ => hex (max 1 t) (zero_lt_one.trans_le (le_max_left _ _))
  let v : Trajectory Ω := ⟨fun t => (f t).a t,fun t => (f t).b t,fun t => (f t).c t⟩
  refine ⟨v,fun U hU => ?_⟩
  have he (r) (hr : r ∈ Icc 0 U) := (hf r).unique_overlap (hf U) E hk hw
    (show r ∈ Icc 0 (min (max 1 r) (max 1 U)) from
      ⟨hr.1,le_min (le_max_right _ _) (hr.2.trans (le_max_right _ _))⟩)
  exact ((hf U).restrict (le_max_right _ _)).congr hU
    (fun r hr => (he r hr).2.1) (fun r hr => (he r hr).2.2) (fun r hr => (he r hr).1)

end WindowPath


variable (H : HeatSmooth R)
namespace LocalMild
variable {p : ℝ → State Ω} {c : ℝ → C(Ω,ℝ)}
include H in
theorem Started.window [Measure.IsOpenPosMeasure V.μ]
    (m : Started R k U (1+w.2 • V.ψ) 1 c p)
    (hL : R.GeneratorLaw) (hk : 0 < k) (hw : w ∈ admissible V T)
    (htr : SeedTrace V T w.1 (fieldsOf w.2 p).c)
    (hs : ∀ f : C(Ω,ℝ), w.1 = ⇑f → ∃ v : ℝ → C(Ω,ℝ), Continuous v ∧
      v 0 = exp (-V.ν*T) • f ∧ EqOn (fieldsOf w.2 p).c v (Ioc 0 U)) :
    WindowPath R T U k w (fieldsOf w.2 p) := by
  let q := fieldsOf w.2 p
  have hδ := hw.2.1
  have h := fun t ht => m.equations H hL hk hδ (t := t) ht
  obtain ⟨ha,hb⟩ := rescale_initial (A := fun r => (p r).1) (B := fun r => (p r).2.1)
    (V := V) hδ m.initialA m.initialB
  have hca : ContinuousOn q.a (Icc 0 U) := rescale_continuous w.2 m.ca
  have hcb : ContinuousOn q.b (Icc 0 U) := rescale_continuous w.2 m.cb
  have he : EqOn q.c (fun r => (p r).2.2) (Ioc 0 U) := by
    intro r hr
    simp [q,fieldsOf,hr.1.ne']
  have hcc := m.cont.snd.snd.congr he
  have hC := m.range H hL hk hw htr
  have hB' := R.positiveB hb hca hcb (fun r hr => (h r hr).2.1)
    (fun r hr => (h r hr).2.2.2) hC
  exact ⟨ha,hb,by simp [fieldsOf],htr,hs,hca,hcb,hcc,
    fun r hr => (h r hr).1,fun r hr => (h r hr).2.1,fun r hr => (h r hr).2.2.1,
    fun r hr => (h r hr).2.2.2,fun r hr => hB' r (Ioo_subset_Icc_self hr),hC⟩



variable [NormalSpace Ω] [V.μ.WeaklyRegular] [Measure.IsOpenPosMeasure V.μ]
    (E : HeatExtension R)

include H E in
theorem exists_window (hL : R.GeneratorLaw) (hk : 0 < k) (hU : 0 < U)
    (hw : w ∈ admissible V T) (hi : ∀ z, 0 ≤ 1+w.2*V.ψ z) :
    ∃ p, WindowPath R T U k w p := by
  let K := 1+w.2*‖V.ψ‖+U
  have hδ := hw.2.1
  have hK : 1 ≤ K := (le_add_of_nonneg_right (mul_nonneg hδ.le (norm_nonneg _))).trans
    (le_add_of_nonneg_right hU.le)
  have ha : ‖(1:C(Ω,ℝ))+w.2 • V.ψ‖ ≤ K := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    exact (add_le_add unit_norm_bound le_rfl).trans (le_add_of_nonneg_right hU.le)
  have hb : ‖(1:C(Ω,ℝ))‖ ≤ K := unit_norm_bound.trans hK
  have hap (t : ℝ) (ht : t ∈ Ioc 0 U) (p : ℝ → State Ω)
      (m : Started R k t (1+w.2 • V.ψ) 1 (heatInput E k hw) p) :
      ‖p t‖ ≤ K := by
    have hC := m.range H hL hk hw (m.traces ht.1 hk).1
    let q := fieldsOf w.2 p
    have hca : ContinuousOn q.a (Icc 0 t) := rescale_continuous w.2 m.ca
    have hcb : ContinuousOn q.b (Icc 0 t) := rescale_continuous w.2 m.cb
    have he := fun r hr => m.equations H hL hk hδ (t := r) hr
    obtain ⟨ha₀,hb₀⟩ := rescale_initial (A := fun r => (p r).1) (B := fun r => (p r).2.1)
      (V := V) hδ m.initialA m.initialB
    obtain ⟨hA,hB⟩ := R.partial_bound ht.2 hδ hi ha₀ hb₀ hca hcb
      (fun r hr => (he r hr).1) (fun r hr => (he r hr).2.1)
      (fun r hr => (he r hr).2.2.2) hC t ⟨ht.1.le,le_rfl⟩
    change ‖1+w.2 • rescale w.2 (fun r => (p r).1) t‖ ≤ K at hA
    change ‖1+w.2 • rescale w.2 (fun r => (p r).2.1) t‖ ≤ K at hB
    rw [recover hδ] at hA hB
    simp only [Prod.norm_def,max_le_iff]
    refine ⟨hA,hB,?_⟩
    apply (ContinuousMap.norm_le _ (zero_le_one.trans hK)).mpr
    intro z
    have hc : (p t).2.2 z ∈ Icc 0 1 := by
      simpa [fieldsOf,ht.1.ne'] using hC t ⟨ht.1,le_rfl⟩ z
    rw [Real.norm_eq_abs,abs_of_nonneg hc.1]
    exact hc.2.trans hK
  obtain ⟨p,m,_⟩ := global_rough E hU.le hk hK ha hb (seed_integrable hw) (seed_range hw) hap
  have hm : Started R k U (1+w.2 • V.ψ) 1 (heatInput E k hw) p := m
  obtain ⟨htr,hs⟩ := hm.traces hU hk
  exact ⟨fieldsOf w.2 p,hm.window H hL hk hw htr hs⟩


include H E in
theorem global_window (hL : R.GeneratorLaw) (hk : 0 < k)
    (hw : w ∈ admissible V T) (hi : ∀ z, 0 ≤ 1+w.2*V.ψ z) :
    ∃ u, ∀ U > 0, WindowPath R T U k w u :=
  WindowPath.global_path E hk hw (fun _ hU => exists_window H E hL hk hU hw hi)


/-- A solution sequence on all positive observation horizons, built from
heat-flow data and changing admissible initial placements. -/
def tracks (hL : R.GeneratorLaw) {time rate : ℕ → ℝ} {seed : ℕ → Initial Ω}
    (hk : ∀ i, 0 < rate i) (ht : ∀ i, 0 < time i)
    (hg : Tendsto time atTop atTop) (hm : Tendsto (fun i => rate i*time i) atTop atTop)
    (hw : ∀ i, seed i ∈ admissible V (time i))
    (hi : ∀ i z, 0 ≤ 1+(seed i).2*V.ψ z) : Tracks R where
  E := E
  T := time
  k := rate
  w := seed
  u i := (global_window H E hL (hk i) (hw i) (hi i)).choose
  seed := hw
  rate := hk
  time := ht
  grows := hg
  mixing := hm
  path i := (global_window H E hL (hk i) (hw i) (hi i)).choose_spec

end LocalMild
end PlacementProofs
end
