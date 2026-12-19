module
public import Placement.AfterSeries
public import Placement.Estimate

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.After
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {C M ν x y T k δ a₀ Λ : ℝ} {L : C(Ω,ℝ) → C(Ω,ℝ)}
  {P : ℝ → C(Ω,ℝ) → C(Ω,ℝ)} {ψ : C(Ω,ℝ)} {a b c : ℝ → C(Ω,ℝ)}
  {H : ℝ → Ω → ℝ} {m z : ℝ → ℝ}

theorem Observation.readoutRates (h : Observation μ ν x y T k δ Λ L ψ a b c m z)
    (hψ : moment μ ψ 1 = 0) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    let u := average μ (a t)
    let v := average μ (b t)
    let A := reading μ ψ x a
    let B := reading μ ψ x b
    let r := restA (m t) u v δ (a t) (b t) (c t)
    let s := restB (m t) u v δ (a t) (b t) (c t)
    HasDerivAt A (-m t*(A t+B t) + exp (x*t)*z t*(-u-v) + exp (x*t)*moment μ ψ r) t ∧
    HasDerivAt B (m t*(A t-3*B t) - (y-x)*B t + exp (x*t)*z t*(u-3*v) +
      exp (x*t)*moment μ ψ s) t := by
  intro u v A B r s
  obtain ⟨ea,eb⟩ := readout_equations _ (h.modeTest ht) hψ (m t) u v
  have ha := reading_deriv (μ := μ) (h.eqn t ht).first.differentiableAt ψ x
  have hb := reading_deriv (μ := μ) (h.eqn t ht).second.differentiableAt ψ x
  rw [ea,← h.mode t ht] at ha
  rw [eb,← h.mode t ht] at hb
  constructor
  · convert ha using 1
    dsimp only [A,B,reading,r]
    ring
  · convert hb using 1
    dsimp only [A,B,reading,s]
    ring

theorem Observation.response_deriv
    (h : Observation μ ν x y T k δ Λ L ψ a b c m z)
    (hψ : moment μ ψ 1 = 0) {p q : ℝ → ℝ}
    (had : Adjoint (fun r => m (T-r)) p q (y-x))
    (hxy : x ≤ y) (hm : ∀ r ≥ 0, 0 ≤ m (T-r))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    let u := fun r => average μ (a r)
    let v := fun r => average μ (b r)
    let r := restA (m t) (u t) (v t) δ (a t) (b t) (c t)
    let s := restB (m t) (u t) (v t) δ (a t) (b t) (c t)
    ∃ e, HasDerivAt (response p q (reading μ ψ x a) (reading μ ψ x b) T)
      (feedback x T z p q u v t + e) t ∧
      |e| ≤ exp (x*t) * (|moment μ ψ r| + |moment μ ψ s|) := by
  intro u v r s
  obtain ⟨ha,hb⟩ := h.readoutRates hψ ht
  rw [add_assoc] at ha hb
  have hd := pair_forced had ht.2.le ha hb
  refine ⟨exp (x*t)*(p (T-t)*moment μ ψ r - q (T-t)*moment μ ψ s),?_,?_⟩
  · convert hd using 1
    · rfl
    dsimp only [feedback,u,v,r,s]
    ring
  · obtain ⟨hp,hq⟩ := row_unit (sub_nonneg.mpr hxy) hm had (sub_nonneg.mpr ht.2.le)
    rw [abs_mul,abs_of_pos (exp_pos _)]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hp)
      (mul_le_of_le_one_left (abs_nonneg _) hq)

theorem Observation.response_bound
    (h : Observation μ ν x y T k δ Λ L ψ a b c m z)
    (hψ : moment μ ψ 1 = 0) (ht : 0 ≤ T) {p q G : ℝ → ℝ}
    (had : Adjoint (fun r => m (T-r)) p q (y-x))
    (hxy : x ≤ y) (hm : ∀ r ≥ 0, 0 ≤ m (T-r))
    (ha : ContinuousOn a (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hg : ContinuousOn G (Icc 0 T))
    (herr : ∀ t ∈ Ioo 0 T,
      let u := average μ (a t)
      let v := average μ (b t)
      exp (x*t) * (|moment μ ψ (restA (m t) u v δ (a t) (b t) (c t))| +
        |moment μ ψ (restB (m t) u v δ (a t) (b t) (c t))|) ≤ G t) :
    |reading μ ψ x a T - p T * moment μ ψ ψ -
      ∫ t in (0:ℝ)..T, feedback x T z p q (fun r => average μ (a r))
        (fun r => average μ (b r)) t| ≤ ∫ t in (0:ℝ)..T, G t := by
  have hp : ContinuousOn (fun t => p (T-t)) (Icc 0 T) := by
    intro t ht'
    exact ((had.2.2.1 _ (sub_nonneg.mpr ht'.2)).continuousAt.comp
      (show ContinuousAt (fun r => T-r) t by fun_prop)).continuousWithinAt
  have hq : ContinuousOn (fun t => q (T-t)) (Icc 0 T) := by
    intro t ht'
    exact ((had.2.2.2 _ (sub_nonneg.mpr ht'.2)).continuousAt.comp
      (show ContinuousAt (fun r => T-r) t by fun_prop)).continuousWithinAt
  have he : ContinuousOn (fun t => exp (x*t)) (Icc 0 T) := by fun_prop
  have hu : ContinuousOn (fun t => average μ (a t)) (Icc 0 T) :=
    (testCLM μ 1).continuous.comp_continuousOn ha
  have hv : ContinuousOn (fun t => average μ (b t)) (Icc 0 T) :=
    (testCLM μ 1).continuous.comp_continuousOn hb
  have hA : ContinuousOn (reading μ ψ x a) (Icc 0 T) :=
    he.mul ((testCLM μ ψ).continuous.comp_continuousOn ha)
  have hB : ContinuousOn (reading μ ψ x b) (Icc 0 T) :=
    he.mul ((testCLM μ ψ).continuous.comp_continuousOn hb)
  have hr : ContinuousOn (response p q (reading μ ψ x a) (reading μ ψ x b) T)
      (Icc 0 T) := (hp.mul hA).sub (hq.mul hB)
  have hf : ContinuousOn (feedback x T z p q (fun r => average μ (a r))
      (fun r => average μ (b r))) (Icc 0 T) :=
    (he.mul h.modeCont).mul ((hp.mul (hu.neg.sub hv)).sub
      (hq.mul (hu.sub (continuousOn_const.mul hv))))
  have hs := integral_defect ht hr hf hg (by
    intro t ht'
    obtain ⟨e,hd,he'⟩ := h.response_deriv hψ had hxy hm ht'
    exact ⟨e,hd,he'.trans (herr t ht')⟩)
  simpa only [response,sub_self,had.1,had.2.1,one_mul,zero_mul,sub_zero,
    reading,mul_zero,exp_zero,h.traceA,h.traceB,map_zero] using hs


theorem Observation.return_estimate
    (h : Observation μ ν x y T k δ Λ L ψ a b c m z)
    (hψ : moment μ ψ 1 = 0) (ht : 0 ≤ T) {p q G g U : ℝ → ℝ} {D M₀ δ₀ : ℝ}
    (had : Adjoint (fun r => m (T-r)) p q (y-x))
    (hxy : x ≤ y) (hm : ∀ r ≥ 0, 0 ≤ m (T-r))
    (ha : ContinuousOn a (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hG : ContinuousOn G (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hu : ContinuousOn U (Icc 0 T)) (hd : |δ| ≤ δ₀)
    (hs : ∀ t ∈ Ioo 0 T, ‖c t‖ ≤ g t ∧ ‖removeMean μ (c t)‖ ≤ G t)
    (hZ : ∀ t ∈ Ioo 0 T, exp (x*t)*‖removeMean μ (a t)‖ ≤ D ∧
      exp (x*t)*‖removeMean μ (b t)‖ ≤ D)
    (hM : ∀ t ∈ Ioo 0 T, |average μ (a t)| ≤ M₀ ∧ |average μ (b t)| ≤ M₀)
    (hU : ∀ t ∈ Ioo 0 T, ‖a t‖ ≤ U t ∧ ‖b t‖ ≤ U t) :
    |reading μ ψ x a T - p T * moment μ ψ ψ -
      ∫ t in (0:ℝ)..T, feedback x T z p q (fun r => average μ (a r))
        (fun r => average μ (b r)) t| ≤
      ‖ψ‖ * (6*D*(∫ r in (0:ℝ)..T, G r) + 4*δ₀ *
        (M₀^2 * returnHistory x G T + 2*D*(∫ r in (0:ℝ)..T, g r*U r))) := by
  rw [← readoutCost_integral ht hG hg hu]
  apply h.response_bound hψ ht had hxy hm ha hb
  · unfold readoutCost
    fun_prop
  intro t ht'
  rw [h.mean t ht']
  exact readoutCost_bound hψ (hs t ht').1 (hs t ht').2
    (hZ t ht').1 (hZ t ht').2 (hM t ht').1 (hM t ht').2
    ((average_bound μ _).trans (hU t ht').1) ((average_bound μ _).trans (hU t ht').2)
    (hU t ht').2 hd


theorem Observation.mean_bounds (h : Observation μ ν x y T k δ Λ L ψ a b c m z)
    (ht : 0 < T) {t : ℝ} (ho : t ∈ Icc 0 T) :
    m t ∈ Icc 0 1 ∧ m t ≤ Λ*exp (ν*(t-T)) := by
  have hs : IsClosed (Icc (0:ℝ) T) := isClosed_Icc
  have hc : IsClosed {r ∈ Icc 0 T | m r ∈ Icc 0 1 ∧ m r ≤ Λ*exp (ν*(r-T))} := by
    have h1 := hs.isClosed_le (continuousOn_const (c := (0:ℝ))) h.meanCont
    have h2 := hs.isClosed_le h.meanCont (continuousOn_const (c := (1:ℝ)))
    have h3 := hs.isClosed_le h.meanCont
      (show ContinuousOn (fun r => Λ*exp (ν*(r-T))) (Icc 0 T) by fun_prop)
    convert (h1.inter h2).inter h3 using 1
    ext r
    simp only [mem_ofPred_eq,mem_inter_iff,mem_Icc]
    tauto
  have ht' : t ∈ closure (Ioo 0 T) := by rwa [closure_Ioo ht.ne]
  suffices he : Ioo 0 T ⊆ {r ∈ Icc 0 T | m r ∈ Icc 0 1 ∧ m r ≤ Λ*exp (ν*(r-T))} from
    (closure_minimal he hc ht').2
  intro r hr
  have hi := Ioo_subset_Icc_self hr
  rw [mem_ofPred_eq,h.mean r hr,← show average μ (c r) = moment μ 1 (c r) from rfl]
  refine ⟨hi,⟨?_,(le_abs_self _).trans ((average_bound μ _).trans (h.cap _ hi))⟩,h.comparison _ hi⟩
  rw [average_eq]
  exact integral_nonneg (h.positive _ hi)

namespace Run
variable {V : System Ω} (s : Run V)

def past (i : ℕ) (r : ℝ) := s.m i (max 0 (min (s.T i) (s.T i-r)))

theorem past_cont (i : ℕ) : Continuous (s.past i) := by
  apply (s.experiment i).meanCont.comp_continuous
    (show Continuous (fun r => max 0 (min (s.T i) (s.T i-r))) by fun_prop)
  exact fun r => ⟨le_max_left _ _,max_le (s.time i).le (min_le_left _ _)⟩

theorem past_eq (i) {r : ℝ} (hr : r ∈ Icc 0 (s.T i)) :
    s.past i r = s.m i (s.T i-r) := by
  simp only [past,min_eq_right (sub_le_self _ hr.1),
    max_eq_right (sub_nonneg.mpr hr.2)]

theorem past_range (i : ℕ) (r : ℝ) : s.past i r ∈ Icc (0:ℝ) 1 := by
  have h := (s.experiment i).mean_bounds (s.time i) (t := max 0 (min (s.T i) (s.T i-r)))
    ⟨le_max_left _ _,max_le (s.time i).le (min_le_left _ _)⟩
  exact h.1

theorem past_lag {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => s.past i r) atTop (𝓝 (gate V.ν (V.lag-r))) := by
  refine (s.lag_limits hr.le).1.congr' ?_
  filter_upwards [s.grows.eventually (eventually_ge_atTop r)] with i hi
  exact (s.past_eq i ⟨hr.le,hi⟩).symm

def p (i : ℕ) := (actual_adjoint_exists (sub_nonneg.mpr V.order)
  (s.past_cont i) (s.past_range i)).choose

def qrow (i : ℕ) := (actual_adjoint_exists (sub_nonneg.mpr V.order)
  (s.past_cont i) (s.past_range i)).choose_spec.choose

theorem dual (i : ℕ) : Adjoint (s.past i) (s.p i) (s.qrow i) (V.y-V.x) :=
  (actual_adjoint_exists (sub_nonneg.mpr V.order)
    (s.past_cont i) (s.past_range i)).choose_spec.choose_spec

def direct (i : ℕ) := s.p i (s.T i)

def baseline (V : System Ω) := (reference V.growth (sub_nonneg.mpr V.order) V.lag).1

theorem direct_limit : Tendsto s.direct atTop (𝓝 (baseline V)) := by
  let B := max V.lag (log V.Λ / V.ν)
  apply shifted_direct (le_max_left V.lag (log V.Λ / V.ν)) V.growth (sub_nonneg.mpr V.order) (fun i => (s.time i).le)
    s.grows s.past_cont _ (fun _ hr => s.past_lag hr) s.dual
  intro i t ht
  rw [s.past_eq i ht]
  have hx := (s.experiment i).mean_bounds (s.time i) (t := s.T i - t)
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  rw [show V.ν*(s.T i-t-s.T i) = -V.ν*t by ring] at hx
  refine ⟨hx.1.1,hx.2.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)⟩
  rw [← log_le_iff_le_exp (zero_lt_one.trans_le V.bound),mul_comm]
  exact (div_le_iff₀ V.growth).mp (le_max_right _ _)

theorem dual_unit (i : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    |s.p i r| ≤ 1 ∧ |s.qrow i r| ≤ 1 :=
  row_unit (sub_nonneg.mpr V.order) (fun t _ => (s.past_range i t).1) (s.dual i) hr

def gain (V : System Ω) := V.D

def amplification (V : System Ω) :=
  let W := Wcost V
  W * exp (W * capBound V)

theorem gain_pos (V : System Ω) : 0 ≤ gain V := by
  exact V.fluct

theorem amp_pos (V : System Ω) : 0 ≤ amplification V := by
  have := V.gap
  have hC := V.smooth
  have hd := V.contrast
  have hD := V.fluct
  unfold amplification Wcost sourceCost
  positivity

def D (i : ℕ) := amplification V * (1+s.peakMean i * s.F i)
def meanA (i : ℕ) (t : ℝ) := average V.μ (s.a i t)
def meanB (i : ℕ) (t : ℝ) := average V.μ (s.b i t)
def injection (i : ℕ) := feedback V.x (s.T i) (s.z i) (s.p i) (s.qrow i) (s.meanA i) (s.meanB i)
def signal (i : ℕ) := ∫ t in (0:ℝ)..s.T i, s.injection i t
def remainder (i : ℕ) := s.U i - s.direct i - s.signal i

theorem estimate {i : ℕ} (hi : s.Ready i) :
    |s.remainder i| ≤ ‖V.ψ‖ * (6*s.D i*(gain V*s.I i) + 4*V.δ₀ *
      (s.peakMean i^2*(gain V*s.F i) + 2*s.D i*s.physical i)) := by
  let A := s.a i
  let B := s.b i
  let m := fun t => s.past i (s.T i-t)
  let r := fun t => fieldSize (A t) (B t)
  let H := fun t => gain V * s.G i t
  have hc : ContinuousOn H (Icc 0 (s.T i)) := continuousOn_const.mul (s.G_cont i)
  have ha : ContinuousOn A (Icc 0 (s.T i)) := (s.mild i).contA
  have hb : ContinuousOn B (Icc 0 (s.T i)) := (s.mild i).contB
  have hu : ContinuousOn r (Icc 0 (s.T i)) := ha.norm.sup hb.norm
  have e := s.experiment i
  have t := (s.time i).le
  have hm : ∀ t ∈ Icc 0 (s.T i), m t = s.m i t := by
    intro u h
    unfold m
    rw [s.past_eq i ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩,sub_sub_cancel]
  have ex : Observation V.μ V.ν V.x V.y (s.T i) (s.k i) (s.δ i) V.Λ
      V.L V.ψ A B (s.c i) m (s.z i) :=
    ⟨e.cap,e.positive,e.comparison,e.eqn,e.green,e.traceA,e.traceB,e.meanCont.congr hm,e.modeCont,
      fun u h => (hm u (Ioo_subset_Icc_self h)).trans (e.mean u h),e.mode⟩
  have had : Adjoint (fun r => m (s.T i-r)) (s.p i) (s.qrow i) (V.y-V.x) := by
    simpa only [m,sub_sub_cancel] using s.dual i
  have hp (u : ℝ) (_ : 0 ≤ u) : 0 ≤ m (s.T i-u) := by
    simpa only [m,sub_sub_cancel] using (s.past_range i u).1
  have hf₀ := (s.mild i).physical_of_peak (s.g_cont i) (s.peak i)
    V.slow.le V.order (s.size i) t hi.cap hi.tube
  have hu₀ (r : ℝ) (hr : r ∈ Icc 0 (s.T i)) : fieldSize (A r) (B r) ≤ 1+‖V.ψ‖ :=
    (field_size_free V.x V.ψ A B r).trans (add_le_add ((hf₀.1 r hr).trans hi.tube.le)
      (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg V.slow.le hr.1)))))
  have hz (u : ℝ) := (s.mild i).weighted_of_peak (t := u) (s.g_cont i) (s.peak i) (s.G_cont i)
    (fun r _ => s.G_pos i r) V.fluct (s.deviation i) V.gap V.slow.le V.order (s.size i)
    (by simpa [moment] using V.centered) (s.mean_pos i) hi.cap
    (fun _ h => (s.mild i).meanMajorizes h) hu₀
  have hw (u : ℝ) (h : u ∈ Ioo 0 (s.T i)) :
      exp (V.x*u)*‖removeMean V.μ (A u)‖ ≤ s.D i ∧
      exp (V.x*u)*‖removeMean V.μ (B u)‖ ≤ s.D i := by
    have h' := Ioo_subset_Icc_self h
    have hm' := history_mono (s.G_cont i) (fun r _ => s.G_pos i r) V.x h'
      (right_mem_Icc.mpr t) h.2.le
    have hw' : weightedSize V.μ V.x A B u ≤ s.D i := by
      apply (hz u h').1.trans
      unfold D amplification
      dsimp only
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hm' (s.mean_pos i))) (amp_pos V)
    exact ⟨(mul_le_mul_of_nonneg_left (le_max_left _ _) (exp_pos _).le).trans hw',
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (exp_pos _).le).trans hw'⟩
  have hh := ex.return_estimate V.centered t had V.order hp ha hb hc (s.g_cont i) hu
    (s.size i) (fun u h => ⟨s.peak i u (Ioo_subset_Icc_self h),
      s.deviation i u (Ioo_subset_Icc_self h)⟩) hw
    (fun u h => (s.mild i).meanMajorizes (Ioo_subset_Icc_self h))
    (fun _ _ => ⟨le_max_left _ _,le_max_right _ _⟩)
  have hi' : (∫ t in (0:ℝ)..s.T i, H t) = gain V*s.I i := intervalIntegral.integral_const_mul _ _
  have hf : returnHistory V.x H (s.T i) = gain V*s.F i := by
    unfold F returnHistory H
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    ring
  rw [V.unit,mul_one,hi',hf] at hh
  have hu' : (∫ t in (0:ℝ)..s.T i, s.g i t*r t) ≤ s.physical i :=
    hf₀.2
  apply hh.trans
  have hD := mul_nonneg (amp_pos V) (add_nonneg zero_le_one (mul_nonneg (s.mean_pos i) (s.F_pos i)))
  have hδ := V.contrast
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hu' (mul_nonneg (by norm_num) hD))) (by positivity))) (norm_nonneg _)

theorem peak_zero : Tendsto s.peakMean atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds s.free_zero
    (Eventually.of_forall s.mean_pos) ?_
  filter_upwards [s.ready] with i hi
  obtain ⟨t,ht,hmax,_⟩ := (s.mild i).meanMax (s.time i).le
  have hu := ((s.mild i).physical_of_peak (s.g_cont i) (s.peak i)
    V.slow.le V.order (s.size i) (s.time i).le hi.cap hi.tube).1 t ht
  have hz : average V.μ V.ψ = 0 := by simpa [moment,average] using V.centered
  have hA := average_bound V.μ (s.a i t - freeField V.x V.ψ t)
  have ha : average V.μ (s.a i t - freeField V.x V.ψ t) = average V.μ (s.a i t) := by
    unfold average freeField at *
    rw [map_sub,map_smul,hz,smul_zero,sub_zero]
  rw [ha] at hA
  unfold peakMean
  rw [hmax]
  exact (max_le_max hA (average_bound V.μ (s.b i t))).trans hu

theorem physical_pos (i) : 0 ≤ s.physical i := by
  have hC := V.smooth
  have hν := V.growth
  have hδ := V.contrast
  have h : 0 ≤ ∫ t in (0:ℝ)..s.T i, s.g i t * exp (-(V.x*t)) :=
    intervalIntegral.integral_nonneg (s.time i).le
      (fun t _ => mul_nonneg (s.g_pos i t) (exp_pos _).le)
  unfold physical physicalBudget freeCost freeConstant sourceCost capBound
  positivity

theorem remainder_small {R : ℕ → ℝ} {B : ℝ}
    (hr : ∀ i, 0 ≤ R i)
    (hF : ∀ᶠ i in atTop, s.peakMean i * s.F i ≤ B * (1+R i)) :
    Tendsto (fun i => s.remainder i/(1+R i)) atTop (𝓝 0) := by
  have hi := s.decay.const_mul (gain V)
  rw [mul_zero] at hi
  apply readout_cost_vanish (F := fun i => gain V * s.F i) (D := s.D)
    (A := amplification V*(1+B)) (B := gain V*B)
    (norm_nonneg V.ψ) V.contrast.le _ _ _ _ hi s.physical_zero s.peak_zero
  · exact Eventually.of_forall fun i => ⟨hr i,s.mean_pos i,
      mul_nonneg (gain_pos V) (s.I_pos i),s.physical_pos i⟩
  · filter_upwards [hF] with i h
    unfold D
    rw [mul_assoc (amplification V)]
    exact mul_le_mul_of_nonneg_left (by linarith only [h,hr i]) (amp_pos V)
  · filter_upwards [hF] with i h
    rw [mul_left_comm,mul_assoc (gain V)]
    exact mul_le_mul_of_nonneg_left h (gain_pos V)
  · filter_upwards [s.ready] with i hi' using s.estimate hi'

theorem flat_feedback (h : ∀ i, V.x < V.ν ∨ V.x-V.ν+V.ν/2 < s.k i) :
    Tendsto (fun i => s.peakMean i * s.F i) atTop (𝓝 0) := by
  have hp (i) := mul_nonneg (s.mean_pos i) (s.F_pos i)
  rcases lt_or_ge V.x V.ν with hlt|hle
  · have hu := s.decay.const_mul (K V*(1/(V.ν-V.x)+capBound V))
    rw [mul_zero] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall hp)
    filter_upwards [s.ready] with i hi
    exact (subcritical_growth (s.time i).le V.slow.le hlt (s.rate i).le (s.g_cont i)
      (fun r _ => s.g_pos i r) hi.exp (K_pos V) (s.absorbed hi).2).2
  · have hu := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (s.grows.const_mul_atTop (half_pos V.growth))).const_mul
      (K V * (1/(V.ν/2)+capBound V) * capBound V)
    rw [mul_zero] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall hp)
    filter_upwards [s.ready] with i hi
    have h' := (fast_rate_growth (s.time i).le V.growth hle ((h i).resolve_left (not_lt.mpr hle))
      (s.g_cont i) (fun r _ => s.g_pos i r) hi.exp hi.cap (K_pos V)
      (s.mean_pos i) (s.absorbed hi).2).2
    rw [show -(V.ν*s.T i)/2 = -(V.ν/2*s.T i) by ring] at h'
    exact h'

theorem bounded_remainder (hν : V.ν ≤ V.x) (hcut : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2) :
    Tendsto (fun i => s.remainder i / (1+s.R i)) atTop (𝓝 0) := by
  let B := K V * (1 + capBound V / exp (-(2*(V.x-V.ν)+V.ν/2))) * capBound V
  have hc := V.smooth
  have hg := V.growth
  have hk := K_pos V
  have hB : 0 ≤ B := by unfold B capBound; positivity
  have hr (i) : 0 ≤ s.R i := (returnScale_pos (sub_nonneg.mpr hν) (s.time i) (s.rate i)).le
  apply s.remainder_small (B := B) hr
  filter_upwards [s.ready] with i hi
  exact (bounded_rate_growth hi.time V.growth hν (s.rate i) (hcut i) (s.g_cont i)
    (fun t _ => s.g_pos i t) hi.exp hi.cap hk (s.mean_pos i) (s.absorbed hi).2).2.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hB)

theorem z_bound {i : ℕ} {t : ℝ} (ht : t ∈ Icc 0 (s.T i)) :
    |s.z i t| ≤ ‖V.ψ‖ * (gain V * s.G i t) := by
  have ht' : t ∈ closure (Ioo 0 (s.T i)) := by rwa [closure_Ioo (s.time i).ne]
  have hc := (isClosed_Icc.isClosed_le (s.experiment i).modeCont.abs
    (show ContinuousOn (fun t => ‖V.ψ‖ * (gain V * s.G i t)) (Icc 0 (s.T i)) from
      continuousOn_const.mul (continuousOn_const.mul (s.G_cont i))))
  refine (closure_minimal ?_ hc ht').2
  intro r hr
  refine ⟨Ioo_subset_Icc_self hr,?_⟩
  have hz : s.z i r = moment V.μ V.ψ (removeMean V.μ (s.c i r)) := by
    rw [(s.experiment i).mode r hr]
    change _ = moment V.μ V.ψ (s.c i r - _)
    rw [map_sub,map_smul,V.centered,smul_zero,sub_zero]
  rw [hz]
  exact (moment_bound V.μ _ _).trans (mul_le_mul_of_nonneg_left
    (s.deviation i r (Ioo_subset_Icc_self hr)) (norm_nonneg _))

theorem injection_bound {i : ℕ} {t : ℝ} (ht : t ∈ Icc 0 (s.T i)) :
    ‖s.injection i t‖ ≤ (6*‖V.ψ‖*gain V)*s.peakMean i * (exp (V.x*t)*s.G i t) := by
  obtain ⟨hp,hq⟩ := s.dual_unit i (sub_nonneg.mpr ht.2)
  have ha : |s.meanA i t| ≤ s.peakMean i := ((s.mild i).meanMajorizes ht).1
  have hb : |s.meanB i t| ≤ s.peakMean i := ((s.mild i).meanMajorizes ht).2
  have hm : |s.p i (s.T i-t)*(-s.meanA i t-s.meanB i t) -
      s.qrow i (s.T i-t)*(s.meanA i t-3*s.meanB i t)| ≤ 6*s.peakMean i := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    apply (add_le_add (mul_le_of_le_one_left (abs_nonneg _) hp)
      (mul_le_of_le_one_left (abs_nonneg _) hq)).trans
    apply (add_le_add (abs_sub _ _) (abs_sub _ _)).trans
    rw [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith only [ha,hb]
  unfold injection feedback
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (exp_pos _)]
  have hu := s.z_bound ht
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hu (exp_pos _).le) hm
    (abs_nonneg _) (mul_nonneg (exp_pos _).le ((abs_nonneg _).trans hu))).trans
  exact le_of_eq (by ring)

theorem signal_bound {i : ℕ} :
    |s.signal i| ≤ (6*‖V.ψ‖*gain V) * (s.peakMean i * s.F i) := by
  rw [← Real.norm_eq_abs,← mul_assoc (6*‖V.ψ‖*gain V)]
  unfold signal F returnHistory
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le (s.time i).le
  · exact Eventually.of_forall fun _ hr => s.injection_bound ⟨hr.1.le,hr.2⟩
  · exact (continuousOn_const.mul ((show ContinuousOn (fun t => exp (V.x*t))
      (Icc 0 (s.T i)) by fun_prop).mul (s.G_cont i))).intervalIntegrable_of_Icc (s.time i).le

/-- The two non-return regimes. No assumption on the rate of divergence
of the mixing clock beyond that in Series is needed. -/
theorem collapse (h : ∀ i, V.x < V.ν ∨ V.x-V.ν+V.ν/2 < s.k i) :
    Tendsto (fun i => s.U i - baseline V) atTop (𝓝 0) := by
  have hf := s.flat_feedback h
  have hz : Tendsto s.signal atTop (𝓝 0) := by
    have hu := hf.const_mul (6*‖V.ψ‖*gain V)
    rw [mul_zero] at hu
    apply squeeze_zero_norm' _ hu
    filter_upwards with i
    rw [Real.norm_eq_abs]
    exact s.signal_bound
  have he : Tendsto s.remainder atTop (𝓝 0) := by
    have hs := s.remainder_small (R := fun _ => 0) (B := 1)
      (fun _ => le_rfl) (by simpa using hf.eventually (ge_mem_nhds zero_lt_one))
    simpa using hs
  have hh := (he.add hz).add (s.direct_limit.sub_const (baseline V))
  simpa only [sub_self,add_zero,remainder,sub_add_cancel,sub_add_sub_cancel] using hh
end Run
end PlacementProofs.After
end



