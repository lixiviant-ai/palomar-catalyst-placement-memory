module
public import Placement.AfterPath
public import Placement.Crossing

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : System Ω} {R : HeatFlow V}

theorem WindowPath.average_mono {T U k : ℝ} {u : Trajectory Ω} {w : Initial Ω}
    (h : WindowPath R T U k w u) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ U) :
    average V.μ (u.c a) ≤ average V.μ (u.c b) := by
  have hc := (testCLM V.μ 1).continuous.comp_continuousOn
    (h.cc.mono (show Icc a b ⊆ Ioc 0 U from fun _ ht => ⟨ha.trans_le ht.1,ht.2.trans hb⟩))
  let f := fun t => moment V.μ 1 (u.c t)
  have hd (t) (ht : t ∈ interior (Icc a b)) :
      HasDerivAt f (V.ν*average V.μ (u.c t-(u.c t)^2)) t ∧
        0 ≤ V.ν*average V.μ (u.c t-(u.c t)^2) := by
    rw [interior_Icc] at ht
    have hi : t ∈ Ioo 0 U := ⟨ha.trans ht.1,ht.2.trans_le hb⟩
    have hh := test_deriv V.μ 1 (h.eqn t hi).third
    rw [map_add,map_smul,map_smul,(R.green (h.rc t hi)).1,smul_zero,zero_add] at hh
    refine ⟨hh,mul_nonneg V.growth.le ?_⟩
    rw [average_eq]
    apply integral_nonneg
    intro x
    have hr := h.rangeC t ⟨hi.1,hi.2.le⟩ x
    simp only [ContinuousMap.sub_apply,ContinuousMap.pow_apply,Pi.zero_apply]
    nlinarith [hr.1,hr.2]
  exact monotoneOn_of_deriv_nonneg (convex_Icc a b) (show ContinuousOn f _ from hc)
    (fun t ht => (hd t ht).1.differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd t ht).1.deriv]; exact (hd t ht).2)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

/-- A seed can change with every experiment. Only the observation horizon
varies in each individual trajectory. -/
structure Tracks (R : HeatFlow V) where
  E : HeatExtension R
  T : ℕ → ℝ
  k : ℕ → ℝ
  w : ℕ → Initial Ω
  u : ℕ → Trajectory Ω
  seed : ∀ i, w i ∈ admissible V (T i)
  rate : ∀ i, 0 < k i
  time : ∀ i, 0 < T i
  grows : Tendsto T atTop atTop
  mixing : Tendsto (fun i => k i*T i) atTop atTop
  path : ∀ i U, 0 < U → WindowPath R (T i) U (k i) (w i) (u i)

namespace Tracks
variable (s : Tracks R)

def minimum (i : ℕ) (t : ℝ) := ⨅ x, (s.u i).c t x
def mean (i : ℕ) (t : ℝ) := average V.μ ((s.u i).c t)
def U (i : ℕ) (t : ℝ) := reading V.μ V.ψ V.x (s.u i).a t
def rho (i : ℕ) := returnScale (V.x-V.ν) (s.T i) (s.k i)
def base (V : System Ω) (lag : ℝ) := (reference V.growth (sub_nonneg.mpr V.order) lag).1
def shiftReturn (i : ℕ) (lag : ℝ) := exp ((V.x-s.k i)*lag)*
  forwardKernel V.ν lag V.x (s.k i) (sub_nonneg.mpr V.order) * (overlap V (s.w i))^2*s.rho i

def Laws (stop : ℕ → ℝ) (lag : ℝ) :=
  (Tendsto (fun i => s.minimum i (stop i)) atTop (𝓝 (gate V.ν lag)) ∧
   Tendsto (fun i => s.mean i (stop i)) atTop (𝓝 (gate V.ν lag))) ∧
  (V.ν ≤ V.x → (∀ i, s.k i ≤ V.x-V.ν+V.ν/2) →
    Tendsto (fun i => (s.U i (stop i) - base V lag - s.shiftReturn i lag)/(1+s.rho i))
      atTop (𝓝 0)) ∧
  ((∀ i, V.x < V.ν ∨ V.x-V.ν+V.ν/2 < s.k i) →
    Tendsto (fun i => s.U i (stop i) - base V lag) atTop (𝓝 0)) ∧
  TendstoUniformly (fun i => ⇑((s.u i).c (stop i))) (fun _ => gate V.ν lag) atTop

theorem laws {stop : ℕ → ℝ} {lag : ℝ}
    (hl : Tendsto (fun i => stop i - s.T i) atTop (𝓝 lag)) :
    s.Laws stop lag := by
  have hg : Tendsto stop atTop atTop := by
    simpa only [sub_add_cancel] using hl.add_atTop s.grows
  have hm : Tendsto (fun i => s.k i*stop i) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (s.mixing.atTop_div_const (by norm_num : (0:ℝ) < 2))
    filter_upwards [hl.eventually (le_mem_nhds (show lag-1 < lag by linarith)),
      s.grows.eventually (eventually_ge_atTop (2-2*lag))] with i hi ht
    change lag-1 ≤ stop i-s.T i at hi
    nlinarith [mul_nonneg (s.rate i).le (show 0 ≤ stop i-s.T i/2 by linarith)]
  let Λ := 1+exp (V.ν*lag)+exp (V.ν*(-lag))
  have hΛ : 1 ≤ Λ := by unfold Λ; linarith [exp_pos (V.ν*lag),exp_pos (V.ν*(-lag))]
  have hs := ((continuous_exp.tendsto _).comp (hl.const_mul V.ν)).eventually
    (ge_mem_nhds (show exp (V.ν*lag) < Λ by unfold Λ; linarith [exp_pos (V.ν*(-lag))]))
  have hs' := ((continuous_exp.tendsto _).comp (hl.neg.const_mul V.ν)).eventually
    (ge_mem_nhds (show exp (V.ν*(-lag)) < Λ by unfold Λ; linarith [exp_pos (V.ν*lag)]))
  have hr := ((heatRemainder_zero V.dim (V.C*Λ) V.growth).comp hg).eventually
    (ge_mem_nhds zero_lt_one)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((hg.eventually (eventually_gt_atTop 0)).and (hs.and (hs'.and
      ((hm.eventually (eventually_ge_atTop 1)).and hr))))
  let φ := fun i : ℕ => i+N
  have hφ : Tendsto φ atTop atTop := tendsto_add_atTop_nat N
  have aux (i : ℕ) := hN (φ i) (Nat.le_add_left _ _)
  let a := WindowPath.runs (time := s.T ∘ φ) (stop := stop ∘ φ) (rate := s.k ∘ φ)
    (seed := s.w ∘ φ) (path := s.u ∘ φ) s.E
    (fun i => s.path _ _ (aux i).1) (fun i => s.rate _) (fun i => s.seed _)
    (fun i => s.time _) (fun i => (aux i).1) hΛ (fun i => (aux i).2.1)
    (fun i => by simpa only [neg_sub,Function.comp_apply] using (aux i).2.2.1)
    (fun i => (aux i).2.2.2.1) (fun i => (aux i).2.2.2.2)
    (hg.comp hφ) (hl.comp hφ) (hm.comp hφ)
  have hμ : Tendsto (fun i => a.m i (a.T i)) atTop (𝓝 (gate V.ν lag)) := by
    simpa only [sub_zero] using! (a.lag_limits (le_refl (0:ℝ))).1
  have he := ((tendsto_exp_neg_atTop_nhds_zero.comp a.mixing).const_mul
    (WindowPath.D V Λ)).add (hμ.sub_const (gate V.ν lag)).abs
  rw [mul_zero,sub_self,abs_zero,zero_add] at he
  have hu : TendstoUniformly (fun i => ⇑(a.c i (a.T i))) (fun _ => gate V.ν lag) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [he.eventually (gt_mem_nhds hε)] with i hi
    intro x
    rw [dist_comm,Real.dist_eq]
    apply lt_of_le_of_lt _ hi
    apply (abs_sub_le _ (a.m i (a.T i)) _).trans
    refine add_le_add ?_ le_rfl
    have heq : a.m i (a.T i) = moment V.μ 1 (a.c i (a.T i)) := by
      change seedMoment _ _ _ _ _ (a.T i) = _
      rw [seedMoment,ite_eq_right (a.time i).ne']
      rfl
    rw [heq]
    have hx := ((removeMean V.μ (a.c i (a.T i))).norm_coe_le_norm x).trans
      (a.deviation i _ (right_mem_Icc.mpr (a.time i).le))
    simp only [removeMean,LinearMap.coe_mk,AddHom.coe_mk,ContinuousMap.sub_apply,
      ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one,Real.norm_eq_abs] at hx
    refine hx.trans (mul_le_mul_of_nonneg_left ?_ (WindowPath.enlarged V hΛ lag).fluct)
    exact mul_le_of_le_one_left (exp_pos _).le (by unfold heatCap; split; exact min_le_left _ _; exact le_rfl)
  refine ⟨?_,?_,?_,?_⟩
  · have ho := spatial_observations (μ := V.μ) (fun i => field_integrable _ (a.c i (a.T i))) hu
    constructor
    · exact (tendsto_add_atTop_iff_nat N).mp ho.1
    · apply (tendsto_add_atTop_iff_nat N).mp
      simp only [mean,average_eq]
      exact ho.2
  · intro hν hcut
    apply (tendsto_add_atTop_iff_nat N).mp
    have ha := a.expansion hν (fun i => hcut _)
    simpa only [After.Run.centerR,After.Run.center,a,WindowPath.runs,Function.comp_apply,
      sub_sub_cancel] using! ha
  · intro hh
    apply (tendsto_add_atTop_iff_nat N).mp
    exact a.collapse (fun i => hh _)
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    obtain ⟨M,hM⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hu ε hε)
    refine eventually_atTop.mpr ⟨M+N,fun i hi => ?_⟩
    have heq : i = i-N+N := by omega
    rw [heq]
    exact hM (i-N) (by omega)


theorem fixed (a : ℝ) : s.Laws (fun i => s.T i+a) a :=
  s.laws (by simp only [add_sub_cancel_left]; exact tendsto_const_nhds)

theorem min_le_mean (i : ℕ) (t : ℝ) : s.minimum i t ≤ s.mean i t := by
  have hb := (isCompact_range ((s.u i).c t).continuous).bddBelow
  have hi := integral_mono (integrable_const (s.minimum i t)) (field_integrable V.μ ((s.u i).c t))
    (fun x => ciInf_le hb x)
  unfold mean
  rw [average_eq]
  simpa using hi

omit [MeasurableSpace Ω] [BorelSpace Ω] in
theorem inf_cont [Nonempty Ω] : Continuous (fun f : C(Ω,ℝ) => ⨅ x, f x) := by
  have hm (f g : C(Ω,ℝ)) : (⨅ x, f x) - ‖f-g‖ ≤ ⨅ x, g x := by
    apply le_ciInf
    intro x
    have h1 := ciInf_le (isCompact_range f.continuous).bddBelow x
    have h2 := (f-g).norm_coe_le_norm x
    rw [ContinuousMap.sub_apply,Real.norm_eq_abs] at h2
    linarith [le_abs_self (f x - g x)]
  refine Metric.continuous_iff.mpr fun f ε hε => ⟨ε,hε,fun g hg => ?_⟩
  rw [dist_eq_norm] at hg
  rw [Real.dist_eq,abs_lt]
  have hf := hm f g
  rw [norm_sub_rev] at hf
  constructor <;> linarith [hm g f]

private theorem crossing_on {f : ℝ → ℝ} {a b θ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hl : ∀ r ∈ Icc 0 a, f r < θ) (hr : θ < f b) :
    IsLeast {t ∈ Ici (0:ℝ) | θ ≤ f t} (crossingTime θ f) ∧
      f (crossingTime θ f) = θ ∧ crossingTime θ f ∈ Icc a b := by
  let S := {t ∈ Icc a b | θ ≤ f t}
  have hs : IsClosed S := isClosed_Icc.isClosed_le continuousOn_const hc
  have hb : b ∈ S := ⟨right_mem_Icc.mpr hab,hr.le⟩
  have ht := hs.csInf_mem ⟨b,hb⟩ (show BddBelow S from ⟨a,fun _ h => h.1.1⟩)
  have he : IsLeast {t ∈ Ici (0:ℝ) | θ ≤ f t} (sInf S) := by
    refine ⟨⟨ha.le.trans ht.1.1,ht.2⟩,?_⟩
    intro r h
    have hr₀ : a ≤ r := le_of_not_gt (fun h' => (hl _ ⟨h.1,h'.le⟩).not_ge h.2)
    rcases le_total b r with h'|h'
    · exact ht.1.2.trans h'
    exact csInf_le (show BddBelow S from ⟨a,fun _ h => h.1.1⟩)
      (show r ∈ S from ⟨⟨hr₀,h'⟩,h.2⟩)
  rw [crossingTime,he.csInf_eq]
  refine ⟨he,?_,ht.1⟩
  obtain ⟨r,hr₀,hr₁⟩ := intermediate_value_Icc ht.1.1
    (hc.mono (Icc_subset_Icc le_rfl ht.1.2)) (show θ ∈ Icc (f a) (f (sInf S)) from
      ⟨(hl a (right_mem_Icc.mpr ha.le)).le,ht.2⟩)
  exact (le_antisymm hr₀.2 (he.2 ⟨ha.le.trans hr₀.1,hr₁.ge⟩)) ▸ hr₁

theorem threshold {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {c : ℕ → ℝ → ℝ}
    (hc : c = s.minimum ∨ c = s.mean) :
    (∀ᶠ i in atTop, IsLeast {t ∈ Ici (0:ℝ) | θ ≤ c i t} (crossingTime θ (c i)) ∧
      c i (crossingTime θ (c i)) = θ) ∧
    Tendsto (fun i => crossingTime θ (c i) - s.T i) atTop (𝓝 (thresholdShift V.ν θ)) ∧
    s.Laws (fun i => crossingTime θ (c i)) (thresholdShift V.ν θ) := by
  let z := thresholdShift V.ν θ
  have hz : gate V.ν z = θ := gate_inverse V.growth hθ
  have hc' (i t) : c i t ≤ s.mean i t :=
    hc.elim (fun he => he.symm ▸ s.min_le_mean i t) (fun he => by rw [he])
  have hw (r) : Tendsto (fun i => c i (s.T i+r)) atTop (𝓝 (gate V.ν r)) := by
    rcases hc with he|he
    · rw [he]; exact (s.fixed r).1.1
    · rw [he]; exact (s.fixed r).1.2
  have h (a b : ℝ) (ha : a < z) (hb : z < b) :
      ∀ᶠ i in atTop, IsLeast {t ∈ Ici (0:ℝ) | θ ≤ c i t} (crossingTime θ (c i)) ∧
        c i (crossingTime θ (c i)) = θ ∧
        crossingTime θ (c i) ∈ Icc (s.T i+a) (s.T i+b) := by
    filter_upwards [s.grows.eventually (eventually_gt_atTop (-a)),
      (s.fixed a).1.2.eventually (gt_mem_nhds ((gate_strict V.growth ha).trans_eq hz)),
      (hw b).eventually (lt_mem_nhds (hz.symm.trans_lt (gate_strict V.growth hb)))]
      with i hi hl hr
    have ha' : 0 < s.T i+a := by linarith
    have hb' := s.path i (s.T i+b) (by linarith)
    apply crossing_on ha' (by linarith) _ _ hr
    · have hh := hb'.cc.mono (show Icc (s.T i+a) (s.T i+b) ⊆ Ioc 0 (s.T i+b) from
        fun _ ht => ⟨ha'.trans_le ht.1,ht.2⟩)
      rcases hc with he|he
      · rw [he]
        let _ : Nonempty Ω := nonempty_of_isProbabilityMeasure V.μ
        exact inf_cont.comp_continuousOn hh
      · rw [he]
        exact (testCLM V.μ 1).continuous.comp_continuousOn hh
    · intro r hrt
      apply lt_of_le_of_lt (hc' i r)
      rcases hrt.1.eq_or_lt with he|he
      · rw [← he,mean,hb'.dummy,average,map_zero]
        exact hθ.1
      exact (hb'.average_mono he hrt.2 (by linarith)).trans_lt hl
  have hx : Tendsto (fun i => crossingTime θ (c i) - s.T i) atTop (𝓝 z) := by
    refine tendsto_order.2 ⟨fun a ha => ?_,fun b hb => ?_⟩
    · obtain ⟨a',ha',ha''⟩ := exists_between ha
      filter_upwards [h a' (z+1) ha'' (by linarith)] with i hi
      linarith [hi.2.2.1]
    · obtain ⟨b',hb',hb''⟩ := exists_between hb
      filter_upwards [h (z-1) b' (by linarith) hb'] with i hi
      linarith [hi.2.2.2]
  refine ⟨?_,hx,s.laws hx⟩
  filter_upwards [h (z-1) (z+1) (by linarith) (by linarith)] with i hi
  exact ⟨hi.1,hi.2.1⟩


/-- The readout uses the free decay at the fixed physical center. -/
def fixedReading (i : ℕ) (t : ℝ) :=
  exp (V.x*s.T i)*moment V.μ V.ψ ((s.u i).a t)

theorem fixed_eq (i : ℕ) (t : ℝ) :
    s.fixedReading i t = exp (-V.x*(t-s.T i))*s.U i t := by
  unfold fixedReading U reading
  rw [← mul_assoc,← exp_add,show -V.x*(t-s.T i)+V.x*t = V.x*s.T i by ring]

theorem fixed_flat {stop : ℕ → ℝ} {lag : ℝ}
    (hl : Tendsto (fun i => stop i - s.T i) atTop (𝓝 lag))
    (hk : ∀ i, V.x < V.ν ∨ V.x-V.ν+V.ν/2 < s.k i) :
    Tendsto (fun i => s.fixedReading i (stop i) - exp (-V.x*lag)*base V lag)
      atTop (𝓝 0) := by
  have hu := ((s.laws hl).2.2.1 hk).add_const (base V lag)
  simp only [sub_add_cancel,zero_add] at hu
  have hx := (((continuous_exp.tendsto _).comp (hl.const_mul (-V.x))).mul hu).sub_const
    (exp (-V.x*lag)*base V lag)
  rw [sub_self] at hx
  simpa only [Function.comp_apply,s.fixed_eq] using hx

theorem fixed_return {stop : ℕ → ℝ} {lag : ℝ}
    (hl : Tendsto (fun i => stop i - s.T i) atTop (𝓝 lag))
    (hν : V.ν ≤ V.x) (hk : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2) :
    Tendsto (fun i => (s.fixedReading i (stop i) -
      exp (-V.x*lag)*(base V lag+s.shiftReturn i lag))/(1+s.rho i))
      atTop (𝓝 0) := by
  have hu := (s.laws hl).2.1 hν hk
  have he := (continuous_exp.tendsto _).comp (hl.const_mul (-V.x))
  have hx := he.mul hu
  rw [mul_zero] at hx
  suffices hh : Tendsto (fun i => (exp (-V.x*(stop i-s.T i))-exp (-V.x*lag))*
      ((base V lag+s.shiftReturn i lag)/(1+s.rho i))) atTop (𝓝 0) by
    have hy := hx.add hh
    rw [add_zero] at hy
    refine hy.congr fun i => ?_
    rw [s.fixed_eq]
    simp only [Function.comp_apply]
    ring
  let d := sub_nonneg.mpr V.order
  let F := fun b => exp ((V.x-b)*lag)*forwardKernel V.ν lag V.x b d
  have hf : ContinuousOn F (Icc 0 (V.x-V.ν/2)) := by
    apply ContinuousOn.mul (by fun_prop)
    exact fun b hb => (forwardKernel_continuousAt lag V.growth d
      (show b < V.x by linarith [V.growth,hb.2])).continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hE := (he.sub_const (exp (-V.x*lag))).abs.mul_const (|base V lag|+|B| * ‖V.ψ‖^2)
  rw [sub_self,abs_zero,zero_mul] at hE
  refine squeeze_zero_norm ?_ hE
  intro i
  have hp : 0 < s.rho i := returnScale_pos (sub_nonneg.mpr hν) (s.time i) (s.rate i)
  rw [Real.norm_eq_abs,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_div,abs_of_pos (by positivity : 0 < 1+s.rho i)]
  apply (div_le_iff₀ (by positivity : 0 < 1+s.rho i)).mpr
  apply (abs_add_le _ _).trans
  have hb := hB (s.k i) ⟨(s.rate i).le,by linarith [hk i]⟩
  rw [Real.norm_eq_abs] at hb
  have h₁ : |s.shiftReturn i lag| ≤ |B| * ‖V.ψ‖^2*s.rho i := by
    change |F (s.k i)*(overlap V (s.w i))^2*s.rho i| ≤ _
    rw [abs_mul,abs_mul,abs_pow,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hb.trans (le_abs_self _))
      (pow_le_pow_left₀ (abs_nonneg _) (overlap_bound (s.seed i)) _) (sq_nonneg _)
      (abs_nonneg _)) hp.le
  linarith only [h₁,mul_nonneg (abs_nonneg (base V lag)) hp.le,
    mul_nonneg (abs_nonneg B) (sq_nonneg ‖V.ψ‖)]


def pick (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) : Tracks R where
  E := s.E
  T := s.T ∘ φ
  k := s.k ∘ φ
  w := s.w ∘ φ
  u := s.u ∘ φ
  seed i := s.seed (φ i)
  rate i := s.rate (φ i)
  time i := s.time (φ i)
  grows := s.grows.comp hφ
  mixing := s.mixing.comp hφ
  path i := s.path (φ i)

theorem catalyst_window {J : Set ℝ} (hJ : IsCompact J) :
    TendstoUniformlyOn (fun i p => (s.u i).c (s.T i+p.1) p.2)
      (fun p => gate V.ν p.1) atTop (J ×ˢ (univ : Set Ω)) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra hbad
  obtain ⟨φ,hφ,h⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  push Not at h
  choose p hp hp' using h
  obtain ⟨z,_,j,hj,hz⟩ := hJ.tendsto_subseq (x := fun i => (p i).1) (fun i => (hp i).1)
  let a := s.pick (φ ∘ j) (hφ.comp hj).tendsto_atTop
  have hs : Tendsto (fun i => a.T i+(p (j i)).1-a.T i) atTop (𝓝 z) := by
    simp only [add_sub_cancel_left]
    exact hz
  have hu := (a.laws hs).2.2.2
  have hg : Continuous (gate V.ν) := by unfold gate; fun_prop (disch := intros; positivity)
  obtain ⟨i,hi,hi'⟩ := ((Metric.tendstoUniformly_iff.mp hu _ (half_pos hε)).and
    (Metric.tendsto_nhds.mp ((hg.tendsto _).comp hz) _ (half_pos hε))).exists
  exact (hp' (j i)).not_gt (lt_of_le_of_lt (dist_triangle _ (gate V.ν z) _)
    ((add_lt_add hi' (hi (p (j i)).2)).trans_eq (add_halves ε)))

end Tracks

/-- Joint continuity in the centered shift and the catalyst diffusion rate.
The history coefficients converge on each fixed return interval. The gap to
the slow substrate rate supplies a single integrable majorant. -/
theorem forwardKernel_joint {ν x d s b : ℝ} (hν : 0 < ν) (hd : 0 ≤ d) (hb : b < x) :
    ContinuousAt (fun a : ℝ × ℝ => forwardKernel ν a.1 x a.2 hd) (s,b) := by
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro a ha
  obtain ⟨u,hbu,hux⟩ := exists_between hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((ha.fst_nhds.eventually
    (ge_mem_nhds (show s < s+1 by linarith))).and (ha.snd_nhds.eventually (gt_mem_nhds hbu)))
  let v := fun i => (a (i+N)).1
  let k := fun i => (a (i+N)).2
  have hv : Tendsto v atTop (𝓝 s) := ha.fst_nhds.comp (tendsto_add_atTop_nat N)
  have hk : Tendsto k atTop (𝓝 b) := ha.snd_nhds.comp (tendsto_add_atTop_nat N)
  have h₁ (i) : v i ≤ s+1 := (hN (i+N) (Nat.le_add_left _ _)).1
  have h₂ (i) : k i < u := (hN (i+N) (Nat.le_add_left _ _)).2
  choose p q h using fun i => adjoint_exists ν (v i) hd
  obtain ⟨P,Q,H⟩ := adjoint_exists ν s hd
  apply (tendsto_add_atTop_iff_nat N).mp
  change Tendsto (fun i => forwardKernel ν (v i) x (k i) hd) atTop
    (𝓝 (forwardKernel ν s x b hd))
  simp_rw [fun i => forwardKernel_eq hd (h i) x (k i), forwardKernel_eq hd H]
  have he := integrableOn_exp_mul_Ioi (a := -(x-u)) (by linarith) 0
  refine tendsto_integral_of_dominated_convergence (fun r =>
    4*(exposure ν (s+1)+1)*exp (-(x-u)*r))
    (fun i => (density_integrable hν hd (h i) ((h₂ i).trans hux)).aestronglyMeasurable)
    (he.const_mul _) ?_ ?_
  · intro i
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := hr
    have hh := density_bounds (x := x) (b := k i) hν hd (h i) hr'.le
    rw [Real.norm_of_nonneg hh.1.le]
    have he' := exposure_pos hν (s+1)
    exact hh.2.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (add_le_add_left (exposure_mono hν (h₁ i)) _) (by norm_num))
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [h₂ i]) hr'.le))
      (exp_pos _).le (by positivity))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := hr
    have hg : Continuous (gate ν) := by unfold gate; fun_prop (disch := intros; positivity)
    have hx : Continuous (exposure ν) := by unfold exposure; fun_prop (disch := intros; positivity)
    have hh := row_limit hd (A := fun i t => gate ν (v i-t)) (fun _ => by fun_prop)
      (fun i t _ => ⟨(gate_bounds _ _).1.le,(gate_bounds _ _).2.le⟩)
      (fun t _ => (hg.tendsto _).comp (hv.sub_const t)) h H hr'.le
    have ht := (hg.tendsto _).comp (hv.sub_const r)
    have hu := (hx.tendsto _).comp (hv.sub_const r)
    have hc := ((continuous_exp.tendsto _).comp (hu.const_mul (-2))).const_mul 4
    have hw := hc.mul ((hu.mul (hh.fst_nhds.sub hh.snd_nhds)).add hh.snd_nhds)
    have hb' := (continuous_exp.tendsto _).comp ((hk.const_sub x).neg.mul_const r)
    simp only [kernelDensity,coupling_eq]
    exact ((hb'.mul ht).mul (ht.const_sub 1)).mul hw

namespace Tracks

theorem base_cont (V : System Ω) : Continuous (base V) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hh := reference_solves V.growth (sub_nonneg.mpr V.order) t
  unfold ModeAt at hh
  exact hh.continuousAt.fst


variable (s : Tracks R)

theorem flat_window {J : Set ℝ} (hJ : IsCompact J)
    (hk : ∀ i, V.x < V.ν ∨ V.x-V.ν+V.ν/2 < s.k i) :
    TendstoUniformlyOn (fun i z => s.U i (s.T i+z)) (base V) atTop J := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra hbad
  obtain ⟨φ,hφ,h⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  push Not at h
  choose p hp hp' using h
  obtain ⟨z,_,j,hj,hz⟩ := hJ.tendsto_subseq hp
  let a := s.pick (φ ∘ j) (hφ.comp hj).tendsto_atTop
  have hs : Tendsto (fun i => a.T i+p (j i)-a.T i) atTop (𝓝 z) := by
    simp only [add_sub_cancel_left]
    exact hz
  have hu := ((a.laws hs).2.2.1 (fun i => hk _)).add_const (base V z)
  simp only [sub_add_cancel,zero_add] at hu
  have hx := (((base_cont V).tendsto _).comp hz).dist hu
  rw [dist_self] at hx
  obtain ⟨i,hi⟩ := (hx.eventually (gt_mem_nhds hε)).exists
  exact (hp' (j i)).not_gt hi

theorem return_window {J : Set ℝ} (hJ : IsCompact J)
    (hν : V.ν ≤ V.x) (hk : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2) :
    TendstoUniformlyOn (fun i z => (s.U i (s.T i+z) - base V z - s.shiftReturn i z) /
      (1+s.rho i)) (fun _ => 0) atTop J := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra hbad
  obtain ⟨φ,hφ,h⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  push Not at h
  choose p hp hp' using h
  have hc : IsCompact (J ×ˢ (Icc (0:ℝ) (V.x-V.ν/2) ×ˢ
      (Icc (-‖V.ψ‖) ‖V.ψ‖ ×ˢ Icc (0:ℝ) 1))) :=
    hJ.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hr (i) : 0 < s.rho i := returnScale_pos (sub_nonneg.mpr hν) (s.time i) (s.rate i)
  obtain ⟨⟨z,b,f,w⟩,hmem,j,hj,hlim⟩ := hc.tendsto_subseq (x := fun i =>
    (p i,s.k (φ i),overlap V (s.w (φ i)),s.rho (φ i)/(1+s.rho (φ i)))) (fun i =>
      ⟨hp i,⟨(s.rate _).le,by linarith [hk (φ i)]⟩,abs_le.mp (overlap_bound (s.seed _)),
        div_nonneg (hr _).le (by linarith [hr (φ i)]),
        div_le_one_of_le₀ (by linarith) (by linarith [hr (φ i)])⟩)
  have hbx : b < V.x := by linarith [show b ≤ V.x-V.ν/2 from hmem.2.1.2,V.growth]
  let a := s.pick (φ ∘ j) (hφ.comp hj).tendsto_atTop
  have hz : Tendsto (fun i => p (j i)) atTop (𝓝 z) := hlim.fst_nhds
  have hb : Tendsto a.k atTop (𝓝 b) := hlim.snd_nhds.fst_nhds
  have hf : Tendsto (fun i => overlap V (a.w i)) atTop (𝓝 f) := hlim.snd_nhds.snd_nhds.fst_nhds
  have hw : Tendsto (fun i => a.rho i/(1+a.rho i)) atTop (𝓝 w) := hlim.snd_nhds.snd_nhds.snd_nhds
  have hs : Tendsto (fun i => a.T i+p (j i)-a.T i) atTop (𝓝 z) := by
    simp only [add_sub_cancel_left]
    exact hz
  have hu := (a.laws hs).2.1 hν (fun i => hk _)
  have hn := ((base_cont V).tendsto _).comp hz
  have hv := (hn.const_sub (base V z)).mul (hw.const_sub 1)
  rw [sub_self,zero_mul] at hv
  let d := sub_nonneg.mpr V.order
  have hl := ((continuous_exp.tendsto _).comp ((hb.const_sub V.x).mul_const z)).mul
    ((forwardKernel_continuousAt z V.growth d hbx).tendsto.comp hb)
  have hm := ((continuous_exp.tendsto _).comp ((hb.const_sub V.x).mul hz)).mul
    ((forwardKernel_joint V.growth d hbx).tendsto.comp (hz.prodMk_nhds hb))
  have hx := ((hl.sub hm).mul (hf.pow 2)).mul hw
  simp only [sub_self,zero_mul] at hx
  have hy := (hu.add hv).add hx
  rw [add_zero,add_zero] at hy
  have he : Tendsto (fun i =>
      (a.U i (a.T i+p (j i)) - base V (p (j i)) - a.shiftReturn i (p (j i))) /
        (1+a.rho i)) atTop (𝓝 0) := by
    refine hy.congr fun i => ?_
    have hn' : 0 < a.rho i := hr _
    rw [show 1-a.rho i/(1+a.rho i) = 1/(1+a.rho i) by field_simp; ring]
    simp only [Function.comp_apply,shiftReturn]
    ring
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp he ε hε).exists
  rw [dist_comm] at hi
  exact (hp' (j i)).not_gt hi

end Tracks
end PlacementProofs
end
