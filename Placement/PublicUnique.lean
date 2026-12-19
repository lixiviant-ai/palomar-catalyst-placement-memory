module
public import Placement.Wellposed
public import Placement.GlobalWindow

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

open CatalystPlacement
variable {V : Vessel Ω} {H : Heat V}


theorem solution_classical {T k : ℝ} (hk : 0 < k) {w} (hw : w ∈ seeds V T)
    {u : CatalystPlacement.Fields Ω} (h : SolutionOn H T k w u) :
    ClassicalPath (flow H) T k w ⟨u.a,u.b,u.c⟩ := by
  have hd : ∀ t ∈ Ioo 0 T, Dynamics H.L V.x V.y k V.ν w.2 t u.a u.b u.c := by
    intro t ht
    obtain ⟨ha,hb,hc⟩ := h.eqn t ht
    exact ⟨ha,hb,hc⟩
  obtain ⟨B,hB⟩ := h.bounded
  let : Measure.IsOpenPosMeasure (system H).μ := V.support
  have hc := (flow H).invariant hk.le hw.1 h.trace h.cc hB h.rc
    (fun t ht => (hd t ht).third)
  have hb := (flow H).positiveB h.b₀ h.ca h.cb h.rb hd hc
  exact ⟨h.a₀,h.b₀,h.dummy,h.trace,h.smoothTrace,h.ca,h.cb,h.cc,h.ra,h.rb,h.rc,hd,
    fun t ht => hb t (Ioo_subset_Icc_self ht),hc⟩

/-- All three stored fields agree throughout the trial. The stored catalyst
value at zero is the common placeholder, and the physical trace is in L¹. -/
theorem solution_unique {T k : ℝ} (hk : 0 < k) {w} (hw : w ∈ seeds V T)
    {u v : CatalystPlacement.Fields Ω} (hu : SolutionOn H T k w u) (hv : SolutionOn H T k w v) :
    EqOn u.a v.a (Icc 0 T) ∧ EqOn u.b v.b (Icc 0 T) ∧ EqOn u.c v.c (Icc 0 T) := by
  have he := fun t (ht : t ∈ Icc 0 T) => (solution_classical hk hw hu).unique
    (solution_classical hk hw hv) (extensionOp H) hk hw ht
  exact ⟨fun t ht => (he t ht).2.1,fun t ht => (he t ht).2.2,fun t ht => (he t ht).1⟩

/-- Any prescribed sequence of admissible observation times and diffusion
rates supports an entire family of trials. -/
theorem has_trials [NormalSpace Ω] [V.μ.WeaklyRegular]
    (hL : ∀ v w, HasDerivWithinAt (fun r => H.S r v) w (Ici 0) 0 → H.L v = w)
    {D : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)} {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ r > 0, HasDerivAt H.S (D r) r) (hD : ∀ r > 0, ‖D r‖ ≤ K/r)
    {T k : ℕ → ℝ} (ht : ∀ i, 0 < T i) (hk : ∀ i, 0 < k i) (hg : Tendsto T atTop atTop) :
    ∃ p : Trials H, p.T = T ∧ p.k = k := by
  classical
  have he (i : ℕ) (w : (Ω → ℝ) × ℝ) :
      ∃ u, w ∈ seeds V (T i) → SolutionOn H (T i) (k i) w u := by
    by_cases hw : w ∈ seeds V (T i)
    · obtain ⟨u,hu⟩ := has_solution hL hK hd hD (ht i) (hk i) hw
      exact ⟨u,fun _ => hu⟩
    · exact ⟨⟨0,0,0⟩,fun h => (hw h).elim⟩
  choose u hu using he
  exact ⟨⟨T,k,ht,hk,hg,u,hu⟩,rfl,rfl⟩

section Monotonicity
variable {W : System Ω} {R : HeatFlow W}

theorem WindowPath.min_mono {T U k a b : ℝ} {w : Initial Ω} {u : Trajectory Ω}
    (h : WindowPath R T U k w u) (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ U) :
    (⨅ x, u.c a x) ≤ ⨅ x, u.c b x := by
  let _ : Nonempty Ω := nonempty_of_isProbabilityMeasure W.μ
  apply le_ciInf
  intro x
  let m := ⨅ z, u.c a z
  let L : C(Ω,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  let f := fun r => L (R.act (k*(b-r)) (u.c r))
  have hs : Icc a b ⊆ Ioc 0 U := fun _ ht => ⟨ha.trans_le ht.1,ht.2.trans hb⟩
  have hc : ContinuousOn f (Icc a b) :=
    L.continuous.comp_continuousOn
      (R.path_cont hk (fun _ (hr : _ ∈ Icc a b) => hr.2) (h.cc.mono hs))
  have hd (r) (hr : r ∈ interior (Icc a b)) :
      HasDerivAt f (L (R.act (k*(b-r)) (W.ν • (u.c r-(u.c r)^2)))) r ∧
      0 ≤ L (R.act (k*(b-r)) (W.ν • (u.c r-(u.c r)^2))) := by
    rw [interior_Icc] at hr
    have hr' : r ∈ Ioo 0 U := ⟨ha.trans hr.1,hr.2.trans_le hb⟩
    have hh := HeatFlow.backward hk hr.2 R.joint (fun _ hu => R.act_deriv (h.rc r hr') hu)
      (h.eqn r hr').third
    refine ⟨L.hasFDerivAt.comp_hasDerivAt r hh,?_⟩
    apply R.positive _ (mul_nonneg hk.le (sub_nonneg.mpr hr.2.le)) _ _ x
    intro y
    simp only [ContinuousMap.smul_apply,ContinuousMap.sub_apply,ContinuousMap.pow_apply,smul_eq_mul]
    apply mul_nonneg W.growth.le
    have hy := h.rangeC r ⟨hr'.1,hr'.2.le⟩ y
    nlinarith [hy.1,hy.2]
  have hf : f a ≤ f b := monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
    (fun t ht => (hd t ht).1.differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd t ht).1.deriv]; exact (hd t ht).2)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simp only [f,L,ContinuousMap.evalCLM_apply,sub_self,mul_zero,R.zero] at hf
  apply le_trans _ hf
  have hp := mul_nonneg hk.le (sub_nonneg.mpr hab)
  have hm (z : Ω) : (m • (1:C(Ω,ℝ))) z ≤ u.c a z := by
    simp only [ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
    exact ciInf_le (isCompact_range (u.c a).continuous).bddBelow z
  have he := R.order hp hm x
  simpa only [map_smul,R.constants _ hp,ContinuousMap.smul_apply,ContinuousMap.one_apply,
    smul_eq_mul,mul_one] using he

theorem Tracks.minimum_mono (s : Tracks R) (i) : MonotoneOn (s.minimum i) (Ioi 0) :=
  fun _ ha b hb hab => (s.path i b hb).min_mono (s.rate i) ha hab le_rfl

theorem Tracks.mean_mono (s : Tracks R) (i) : MonotoneOn (s.mean i) (Ioi 0) :=
  fun _ ha b hb hab => (s.path i b hb).average_mono ha hab le_rfl

end Monotonicity
end PlacementProofs
end
