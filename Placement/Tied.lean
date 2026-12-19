module
public import Placement.Family
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.Tied
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- One experiment in a vessel. Space is normalized to have mass one.
The first two fields are the deviations divided by the initial contrast.
The seed enters through its normalized heat evolution and two scalar traces. -/
structure Trial (n : ℕ) (C M ν x y T k δ a₀ : ℝ)
    (L : C(Ω,ℝ) → C(Ω,ℝ)) (P : ℝ → C(Ω,ℝ) → C(Ω,ℝ))
    (ψ χ : C(Ω,ℝ)) (a b c : ℝ → C(Ω,ℝ)) (H : ℝ → Ω → ℝ)
    (m z : ℝ → ℝ) : Prop where
  heat : HeatData μ n C ν M T k P c H
  eqn : ∀ r ∈ Ioo 0 T, Dynamics L x y k ν δ r a b c
  green : ∀ r ∈ Ioo 0 T, ∀ v ∈ ({a r,b r,c r} : Set C(Ω,ℝ)),
    moment μ 1 (L v) = 0 ∧ moment μ ψ (L v) = -moment μ ψ v
  traceA : a 0 = χ
  traceB : b 0 = 0
  meanCont : ContinuousOn m (Icc 0 T)
  modeCont : ContinuousOn z (Icc 0 T)
  mean : ∀ r ∈ Ioo 0 T, m r = moment μ 1 (c r)
  mode : ∀ r ∈ Ioo 0 T, z r = moment μ ψ (c r)
  traceMean : m 0 = exp (-ν*T)
  traceMode : z 0 = exp (-ν*T)*a₀

variable {μ} {n : ℕ} {C M ν x y T k δ a₀ : ℝ} {L : C(Ω,ℝ) → C(Ω,ℝ)}
  {P : ℝ → C(Ω,ℝ) → C(Ω,ℝ)} {ψ χ : C(Ω,ℝ)} {a b c : ℝ → C(Ω,ℝ)}
  {H : ℝ → Ω → ℝ} {m z : ℝ → ℝ}

theorem Trial.tests (h : Trial μ n C M ν x y T k δ a₀ L P ψ χ a b c H m z)
    (hn : 0 < n) (hC : 1 ≤ C) (hν : 0 < ν) (hk : 0 < k) (hM : 0 ≤ M)
    (hψ : moment μ ψ 1 = 0)
    (hξ : 1 ≤ k*T) (hrem : heatRemainder n C ν T ≤ 1) :
    CatalystTests μ n C ν (spatialCost n C ν M) ‖ψ‖ T k a₀ m z
      (fun r u => c r u - m r) ψ := by
  apply project_catalyst μ hψ le_rfl h.eqn (fun r hr => h.green r hr _ (by simp))
    h.meanCont h.modeCont h.mean h.mode h.traceMean h.traceMode
    (fun r hr => h.heat.positive r (Ioo_subset_Icc_self hr))
  · intro r hr
    rw [h.mean r hr]
    exact (spatial_bounds μ h.heat hn hC hν hk hM hξ hrem (Ioo_subset_Icc_self hr)).1
  · intro r hr
    have he := (spatial_bounds μ h.heat hn hC hν hk hM hξ hrem (Ioo_subset_Icc_self hr)).2
    rw [h.mean r hr]
    simpa only [massNorm,removeMean,LinearMap.coe_mk,AddHom.coe_mk,ContinuousMap.sub_apply,
      ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one] using he

theorem Trial.modeTest (h : Trial μ n C M ν x y T k δ a₀ L P ψ χ a b c H m z)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    TestedAt (moment μ ψ) 1 x y k ν δ (a t) (b t) (c t)
      (deriv a t) (deriv b t) (deriv c t) := by
  apply tested_equations μ (h.eqn t ht)
  all_goals rw [neg_one_mul]; exact (h.green t ht _ (by simp)).2

/-- Uniformity is expressed by quantifying over all sequences of experiments.
Finitely many times before one mixing time have no effect on the limit. -/
theorem vessel_activation {time rate contrast coeff shift : ℕ → ℝ} {s : ℝ}
    {u v w : ℕ → ℝ → C(Ω,ℝ)} {profile : ℕ → ℝ → Ω → ℝ} {mean mode : ℕ → ℝ → ℝ}
    (hn : 0 < n) (hC : 1 ≤ C) (hν : 0 < ν) (hM : 0 ≤ M)
    (hψ : moment μ ψ 1 = 0)
    (hk : ∀ i, 0 < rate i) (ht : ∀ i, 0 < time i)
    (hT : Tendsto time atTop atTop) (hξ : Tendsto (fun i => rate i * time i) atTop atTop)
    (ho : ∀ᶠ i in atTop, time i + shift i ∈ Icc 0 (time i))
    (hs : Tendsto shift atTop (𝓝 s)) (ha : ∀ i, |coeff i| ≤ ‖ψ‖)
    (h : ∀ i, Trial μ n C M ν x y (time i) (rate i) (contrast i) (coeff i)
      L P ψ χ (u i) (v i) (w i) (profile i) (mean i) (mode i)) :
    Tendsto (fun i => ∫ r in (0:ℝ)..time i + shift i, mean i r) atTop (𝓝 (exposure ν s)) ∧
    Tendsto (fun i => exp (rate i * (time i+shift i)) * mode i (time i+shift i) -
      coeff i * (gate ν s * (1-gate ν s))) atTop (𝓝 0) := by
  have he := ((heatRemainder_zero hn C hν).comp hT).eventually (ge_mem_nhds zero_lt_one)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((ho.and (hξ.eventually (eventually_ge_atTop 1))).and he)
  have hσ : Tendsto (fun i : ℕ => i + N) atTop atTop := tendsto_add_atTop_nat N
  have aux (i : ℕ) := hN (i+N) (Nat.le_add_left N i)
  have hD : 0 ≤ spatialCost n C ν M := by unfold spatialCost fluctuationCost; positivity
  have H := activation_limit hn (zero_le_one.trans hC) hν hD (norm_nonneg ψ)
    (fun i => hk (i+N)) (fun i => ht (i+N)) (hT.comp hσ) (hξ.comp hσ)
    (fun i => (aux i).1.1) (hs.comp hσ) (fun i => ha (i+N))
    (fun i => (h (i+N)).tests hn hC hν (hk _) hM hψ (aux i).1.2 (aux i).2)
  exact ⟨(tendsto_add_atTop_iff_nat N).mp H.1, (tendsto_add_atTop_iff_nat N).mp H.2⟩

theorem Trial.readoutRates (h : Trial μ n C M ν x y T k δ a₀ L P ψ χ a b c H m z)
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

theorem Trial.response_deriv
    (h : Trial μ n C M ν x y T k δ a₀ L P ψ χ a b c H m z)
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

theorem Trial.response_bound
    (h : Trial μ n C M ν x y T k δ a₀ L P ψ χ a b c H m z)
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
    |reading μ ψ x a T - p T * moment μ ψ χ -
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


theorem Trial.return_estimate
    (h : Trial μ n C M ν x y T k δ a₀ L P ψ χ a b c H m z)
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
    |reading μ ψ x a T - p T * moment μ ψ χ -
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


end PlacementProofs.Tied

namespace PlacementProofs.Series

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : System Ω}

/-- Additional test data for the same nonlinear solution. The input mode
remains V.ψ. The scalar g is the seed coefficient in the observed direction. -/
structure Direction (s : Series V) where
  test : C(Ω,ℝ)
  g : ℕ → ℝ
  z : ℕ → ℝ → ℝ
  centered : moment V.μ test 1 = 0
  bound : ∀ i, |g i| ≤ ‖test‖
  green : ∀ i, ∀ t ∈ Ioo 0 (s.T i), ∀ v ∈ ({s.a i t,s.b i t,s.c i t} : Set C(Ω,ℝ)),
    moment V.μ test (V.L v) = -moment V.μ test v
  cont : ∀ i, ContinuousOn (z i) (Icc 0 (s.T i))
  mode : ∀ i, ∀ t ∈ Ioo 0 (s.T i), z i t = moment V.μ test (s.c i t)
  trace : ∀ i, z i 0 = exp (-V.ν*s.T i)*g i

namespace Direction
variable {s : Series V} (j : Direction s)

theorem tested (i : ℕ) :
    Tied.Trial V.μ V.n V.C V.M V.ν V.x V.y (s.T i) (s.k i) (s.δ i) (j.g i)
      V.L V.P j.test V.ψ (s.a i) (s.b i) (s.c i) (s.H i) (s.m i) (j.z i) := by
  have h := s.experiment i
  exact ⟨h.heat,h.eqn,fun t ht v hv => ⟨(h.green t ht v hv).1,j.green i t ht v hv⟩,
    h.traceA,h.traceB,h.meanCont,j.cont i,h.mean,j.mode i,h.traceMean,j.trace i⟩

def pick (φ : ℕ → ℕ) (h : Tendsto φ atTop atTop) : Direction (s.pick φ h) where
  test := j.test
  g := j.g ∘ φ
  z := j.z ∘ φ
  centered := j.centered
  bound i := j.bound (φ i)
  green i := j.green (φ i)
  cont i := j.cont (φ i)
  mode i := j.mode (φ i)
  trace i := j.trace (φ i)

def U (i : ℕ) := reading V.μ j.test V.x (s.a i) (s.T i)
def direct (i : ℕ) := s.direct i * moment V.μ j.test V.ψ
def injection (i : ℕ) := feedback V.x (s.T i) (j.z i) (s.p i) (s.qrow i) (s.meanA i) (s.meanB i)
def signal (i : ℕ) := ∫ t in (0:ℝ)..s.T i, j.injection i t
def remainder (i : ℕ) := j.U i - j.direct i - j.signal i

theorem estimate {i : ℕ} (hi : s.Ready i) :
    |j.remainder i| ≤ ‖j.test‖ * (6*s.D i*(gain V*s.I i) + 4*V.δ₀ *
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
  have e := j.tested i
  have t := (s.time i).le
  have hm : ∀ t ∈ Icc 0 (s.T i), m t = s.m i t := by
    intro u h
    unfold m
    rw [s.past_eq i ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩,sub_sub_cancel]
  have ex : Tied.Trial V.μ V.n V.C V.M V.ν V.x V.y (s.T i) (s.k i) (s.δ i)
      (j.g i) V.L V.P j.test V.ψ A B (s.c i) (s.H i) m (j.z i) :=
    ⟨e.heat,e.eqn,e.green,e.traceA,e.traceB,e.meanCont.congr hm,e.modeCont,
      fun u h => (hm u (Ioo_subset_Icc_self h)).trans (e.mean u h),e.mode,
      (hm 0 (left_mem_Icc.mpr t)).trans e.traceMean,e.traceMode⟩
  have had : Adjoint (fun r => m (s.T i-r)) (s.p i) (s.qrow i) (V.y-V.x) := by
    simpa only [m,sub_sub_cancel] using s.dual i
  have hp (u : ℝ) (_ : 0 ≤ u) : 0 ≤ m (s.T i-u) := by
    simpa only [m,sub_sub_cancel] using (s.past_range i u).1
  have hz := (s.mild i).deviation e.heat V.dim V.smooth V.growth (s.rate i)
    V.gap V.slow.le V.order (s.size i) hi.mix hi.rem
    (by simpa [moment] using V.centered) (s.mean_pos i) hi.cap hi.tube
    (fun _ h => (s.mild i).meanMajorizes h)
  have hw (u : ℝ) (h : u ∈ Ioo 0 (s.T i)) :
      exp (V.x*u)*‖removeMean V.μ (A u)‖ ≤ s.D i ∧
      exp (V.x*u)*‖removeMean V.μ (B u)‖ ≤ s.D i := by
    have h' := Ioo_subset_Icc_self h
    have hm' := history_mono (s.G_cont i) (fun r _ => s.G_pos i r) V.x h'
      (right_mem_Icc.mpr t) h.2.le
    have hw' : weightedSize V.μ V.x A B u ≤ s.D i := by
      apply (hz u h').2.1.trans
      unfold D amplification
      dsimp only
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hm' (s.mean_pos i))) (amp_pos V)
    exact ⟨(mul_le_mul_of_nonneg_left (le_max_left _ _) (exp_pos _).le).trans hw',
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (exp_pos _).le).trans hw'⟩
  have hh := ex.return_estimate j.centered t had V.order hp ha hb hc (s.g_cont i) hu
    (s.size i) (fun u h => ⟨e.heat.peak V.smooth (s.rate i) (Ioo_subset_Icc_self h),
      (spatial_bounds V.μ e.heat V.dim V.smooth V.growth (s.rate i) V.gap hi.mix hi.rem
        (Ioo_subset_Icc_self h)).1⟩) hw
    (fun u h => (s.mild i).meanMajorizes (Ioo_subset_Icc_self h))
    (fun _ _ => ⟨le_max_left _ _,le_max_right _ _⟩)
  have hi' : (∫ t in (0:ℝ)..s.T i, H t) = gain V*s.I i := intervalIntegral.integral_const_mul _ _
  have hf : returnHistory V.x H (s.T i) = gain V*s.F i := by
    unfold F returnHistory H
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    ring
  rw [hi',hf] at hh
  have hu' : (∫ t in (0:ℝ)..s.T i, s.g i t*r t) ≤ s.physical i :=
    ((s.mild i).physical e.heat V.dim V.smooth V.growth (s.rate i)
      V.slow.le V.order (s.size i) t hi.cap hi.tube).2
  apply hh.trans
  have hD := mul_nonneg (amp_pos V) (add_nonneg zero_le_one (mul_nonneg (s.mean_pos i) (s.F_pos i)))
  have hδ := V.contrast
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hu' (mul_nonneg (by norm_num) hD))) (by positivity))) (norm_nonneg _)

theorem remainder_small {R : ℕ → ℝ} {B : ℝ}
    (hr : ∀ i, 0 ≤ R i)
    (hF : ∀ᶠ i in atTop, s.peakMean i * s.F i ≤ B * (1+R i)) :
    Tendsto (fun i => j.remainder i/(1+R i)) atTop (𝓝 0) := by
  have hi := s.decay.const_mul (gain V)
  rw [mul_zero] at hi
  apply readout_cost_vanish (F := fun i => gain V * s.F i) (D := s.D)
    (A := amplification V*(1+B)) (B := gain V*B)
    (norm_nonneg j.test) V.contrast.le _ _ _ _ hi s.physical_zero s.peak_zero
  · exact Eventually.of_forall fun i => ⟨hr i,s.mean_pos i,
      mul_nonneg (gain_pos V) (s.I_pos i),s.physical_pos i⟩
  · filter_upwards [hF] with i h
    unfold D
    rw [mul_assoc (amplification V)]
    exact mul_le_mul_of_nonneg_left (by linarith only [h,hr i]) (amp_pos V)
  · filter_upwards [hF] with i h
    rw [mul_left_comm,mul_assoc (gain V)]
    exact mul_le_mul_of_nonneg_left h (gain_pos V)
  · filter_upwards [s.ready] with i hi' using j.estimate hi'

theorem bounded_remainder (hν : V.ν ≤ V.x) (hcut : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2) :
    Tendsto (fun i => j.remainder i / (1+s.R i)) atTop (𝓝 0) := by
  let B := K V * (1 + capBound V / exp (-(2*(V.x-V.ν)+V.ν/2))) * capBound V
  have hc := V.smooth
  have hg := V.growth
  have hk := K_pos V
  have hB : 0 ≤ B := by unfold B capBound; positivity
  have hr (i) : 0 ≤ s.R i := (returnScale_pos (sub_nonneg.mpr hν) (s.time i) (s.rate i)).le
  apply j.remainder_small (B := B) hr
  filter_upwards [s.ready] with i hi
  exact (bounded_rate_growth hi.time V.growth hν (s.rate i) (hcut i) (s.g_cont i)
    (fun t _ => s.g_pos i t) hi.exp hi.cap hk (s.mean_pos i) (s.absorbed hi).2).2.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hB)

theorem z_bound {i : ℕ} (hi : s.Ready i) {t : ℝ} (ht : t ∈ Icc 0 (s.T i)) :
    |j.z i t| ≤ ‖j.test‖ * (gain V * s.G i t) := by
  have ht' : t ∈ closure (Ioo 0 (s.T i)) := by rwa [closure_Ioo (s.time i).ne]
  have hc := (isClosed_Icc.isClosed_le (j.tested i).modeCont.abs
    (show ContinuousOn (fun t => ‖j.test‖ * (gain V * s.G i t)) (Icc 0 (s.T i)) from
      continuousOn_const.mul (continuousOn_const.mul (s.G_cont i))))
  refine (closure_minimal ?_ hc ht').2
  intro r hr
  refine ⟨Ioo_subset_Icc_self hr,?_⟩
  have hz : j.z i r = moment V.μ j.test (removeMean V.μ (s.c i r)) := by
    rw [(j.tested i).mode r hr]
    change _ = moment V.μ j.test (s.c i r - _)
    rw [map_sub,map_smul,j.centered,smul_zero,sub_zero]
  rw [hz]
  exact (moment_bound V.μ _ _).trans (mul_le_mul_of_nonneg_left
    (spatial_bounds V.μ (j.tested i).heat V.dim V.smooth V.growth (s.rate i)
      V.gap hi.mix hi.rem (Ioo_subset_Icc_self hr)).1 (norm_nonneg _))

theorem injection_bound {i : ℕ} (hi : s.Ready i) {t : ℝ} (ht : t ∈ Icc 0 (s.T i)) :
    ‖j.injection i t‖ ≤ (6*‖j.test‖*gain V)*s.peakMean i * (exp (V.x*t)*s.G i t) := by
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
  have hu := j.z_bound hi ht
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hu (exp_pos _).le) hm
    (abs_nonneg _) (mul_nonneg (exp_pos _).le ((abs_nonneg _).trans hu))).trans
  exact le_of_eq (by ring)

theorem signal_bound {i : ℕ} (hi : s.Ready i) :
    |j.signal i| ≤ (6*‖j.test‖*gain V) * (s.peakMean i * s.F i) := by
  rw [← Real.norm_eq_abs,← mul_assoc (6*‖j.test‖*gain V)]
  unfold signal F returnHistory
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le (s.time i).le
  · exact Eventually.of_forall fun _ hr => j.injection_bound hi ⟨hr.1.le,hr.2⟩
  · exact (continuousOn_const.mul ((show ContinuousOn (fun t => exp (V.x*t))
      (Icc 0 (s.T i)) by fun_prop).mul (s.G_cont i))).intervalIntegrable_of_Icc (s.time i).le


def backZ (i : ℕ) (r : ℝ) := exp (s.k i*(s.T i-r)) * j.z i (s.T i-r)

def prediction (i : ℕ) := s.coefficient i * (j.g i * s.f i)
def transfer (i : ℕ) := finiteReturn V.x (s.k i) (s.T i) (j.backZ i) (s.p i) (s.qrow i) (s.backM i)
theorem signal_eq (hν : V.ν ≤ V.x) (i) : j.signal i = s.R i * j.transfer i :=
  feedback_to_return hν (s.rate i) (s.time i).le (s.mass_pos hν i).ne'

theorem backZ_limit {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun i => j.backZ i r - j.g i * (gate V.ν (0-r)*(1-gate V.ν (0-r))))
      atTop (𝓝 0) := by
  have ho : ∀ᶠ i in atTop, s.T i + (-r) ∈ Icc 0 (s.T i) := by
    filter_upwards [s.grows.eventually (eventually_ge_atTop r)] with i hi
    exact ⟨by linarith,by linarith⟩
  simpa only [backZ,sub_eq_add_neg,zero_add] using
    (Tied.vessel_activation V.dim V.smooth V.growth V.gap j.centered s.rate s.time s.grows s.mixing
      ho tendsto_const_nhds j.bound j.tested).2

theorem back_cont (i) : ContinuousOn (j.backZ i) (Ioc 0 (s.T i)) ∧
    ContinuousOn (s.backM i) (Ioc 0 (s.T i)) := by
  have ht : MapsTo (fun r => s.T i-r) (Ioc 0 (s.T i)) (Icc 0 (s.T i)) :=
    fun _ h => ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1.le⟩
  have hc : ContinuousOn (fun r => s.T i-r) (Ioc 0 (s.T i)) := by fun_prop
  have ha : ContinuousOn (s.meanA i) (Icc 0 (s.T i)) :=
    (testCLM V.μ 1).continuous.comp_continuousOn (s.mild i).contA
  have hb : ContinuousOn (s.meanB i) (Icc 0 (s.T i)) :=
    (testCLM V.μ 1).continuous.comp_continuousOn (s.mild i).contB
  constructor
  · exact (show ContinuousOn (fun r => exp (s.k i*(s.T i-r))) _ by fun_prop).mul
      ((j.tested i).modeCont.comp hc ht)
  · exact ((ha.comp hc ht).div_const _).prodMk ((hb.comp hc ht).div_const _)

def windowBound := max (max ‖j.test‖ ‖V.ψ‖) (max (gain V * ‖j.test‖) (2*meanConstant V))

theorem back_bound (hν : V.ν ≤ V.x) (hcut : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2) :
    ∀ᶠ i in atTop, ∀ r ∈ Ioc 0 (s.T i),
      |j.backZ i r| ≤ j.windowBound ∧ amplitude (s.backM i r) ≤ j.windowBound := by
  filter_upwards [s.ready,s.peak_bound hν hcut] with i hi hpeak
  intro r hr
  have ht : s.T i-r ∈ Icc 0 (s.T i) := ⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1.le⟩
  constructor
  · apply le_trans _ ((le_max_left _ _).trans (le_max_right _ _))
    have h0 := j.z_bound hi ht
    unfold backZ
    rw [abs_mul,abs_of_pos (exp_pos _)]
    apply (mul_le_mul_of_nonneg_left h0 (exp_pos _).le).trans
    unfold G heatDecay
    rw [exp_neg]
    have h1 := (heatCap_range V.n (zero_le_one.trans V.smooth) V.ν (s.T i)
      (s.rate i).le (s.T i-r)).2
    calc
      _ = gain V * ‖j.test‖ * heatCap V.n V.C V.ν (s.T i) (s.k i) (s.T i-r) := by
        field_simp
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (gain_pos V) (norm_nonneg _)) h1
  · apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
    have he := (s.mild i).meanMajorizes ht
    have h1 : |(s.backM i r).1| ≤ meanConstant V := by
      rw [backM,abs_div,abs_of_pos (s.mass_pos hν i)]
      exact (div_le_iff₀ (s.mass_pos hν i)).mpr (he.1.trans hpeak)
    have h2 : |(s.backM i r).2| ≤ meanConstant V := by
      rw [backM,abs_div,abs_of_pos (s.mass_pos hν i)]
      exact (div_le_iff₀ (s.mass_pos hν i)).mpr (he.2.trans hpeak)
    have h3 := (abs_nonneg _).trans h1
    rw [amplitude,Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    nlinarith [sq_le_sq.mpr (h1.trans (le_abs_self _)),sq_le_sq.mpr (h2.trans (le_abs_self _))]


theorem transfer_limit (hν : V.ν ≤ V.x) (hcut : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2)
    {η : ℝ} (hη : 0 < η) (hr : ∀ᶠ i in atTop, η ≤ s.R i) :
    Tendsto (fun i => j.transfer i - j.prediction i) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (j.back_bound hν hcut)
  let φ := fun i : ℕ => i+N
  have ht : Tendsto φ atTop atTop := tendsto_add_atTop_nat N
  have hf (i) : |s.f (φ i)| ≤ j.windowBound :=
    (s.overlap _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hg (i) : |j.g (φ i)| ≤ j.windowBound :=
    (j.bound _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hk (i) : s.k (φ i) ∈ Icc 0 (V.x-V.ν/2) :=
    ⟨(s.rate _).le, by linarith [hcut (φ i)]⟩
  have hl := return_limit (s := 0) (Z := j.backZ ∘ φ) (M := s.backM ∘ φ)
    (p := s.p ∘ φ) (q := s.qrow ∘ φ) (f := j.g ∘ φ) (g := s.f ∘ φ)
    (A := s.past ∘ φ) (b := s.k ∘ φ) (T := s.T ∘ φ)
    V.growth (sub_nonneg.mpr V.order) (half_pos V.growth) (s.grows.comp ht) hk
    (fun i => ⟨hg i,hf i⟩) (fun i => s.past_cont (φ i))
    (fun i t _ => s.past_range (φ i) t) (fun _ h => (s.past_lag h).comp ht)
    (fun i => s.dual (φ i)) (fun i => j.back_cont (φ i))
    (fun i => hN _ (Nat.le_add_left N i))
    (fun _ h => (j.backZ_limit h.le).comp ht)
    (fun _ h => (s.centered_mean hν hcut hη hr h.le).comp ht)
  apply (tendsto_add_atTop_iff_nat N).mp
  refine hl.congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply,φ,transfer,prediction,coefficient]
  ring

theorem transfer_bounded (hν : V.ν ≤ V.x) (hcut : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2) :
    ∃ B, 0 < B ∧ ∀ᶠ i in atTop, |j.transfer i-j.prediction i| ≤ B := by
  obtain ⟨m₀,M₀,h₀,h₁,hK⟩ := kernel_interval_bounds V.growth
    (sub_nonneg.mpr hν) (sub_nonneg.mpr V.order)
  let B := 6*‖j.test‖*gain V*(meanConstant V*capBound V)
  refine ⟨1+|B|+M₀*(‖j.test‖*‖V.ψ‖),by positivity,?_⟩
  filter_upwards [s.ready] with i hi
  have h := (bounded_rate_growth hi.time V.growth hν (s.rate i) (hcut i)
    (s.g_cont i) (fun t _ => s.g_pos i t) hi.exp hi.cap (K_pos V)
    (s.mean_pos i) (s.absorbed hi).2).2
  have hp : 0 < s.R i := returnScale_pos (sub_nonneg.mpr hν) (s.time i) (s.rate i)
  have hb := j.signal_bound hi
  rw [j.signal_eq hν,abs_mul,abs_of_pos hp] at hb
  have hF : |j.transfer i| ≤ B := by
    apply (mul_le_mul_iff_right₀ hp).mp
    apply hb.trans
    apply (mul_le_mul_of_nonneg_left h (mul_nonneg (by positivity) (gain_pos V))).trans
    change 6*‖j.test‖*gain V*(meanConstant V*capBound V*s.R i) ≤ s.R i*B
    exact le_of_eq (by unfold B; ring)
  have hx := hK (s.k i) ⟨(s.rate i).le,hcut i⟩
  rw [sub_add_cancel] at hx
  have hP : |j.prediction i| ≤ M₀*(‖j.test‖*‖V.ψ‖) := by
    unfold prediction coefficient
    rw [abs_mul,abs_of_pos (h₀.trans_le hx.1),abs_mul]
    exact mul_le_mul hx.2 (mul_le_mul (j.bound i) (s.overlap i) (abs_nonneg _) (norm_nonneg _)) (by positivity) h₁.le
  exact (abs_sub _ _).trans (add_le_add (hF.trans
    ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))) hP)

/-- The return branch of Theorem 2 for arbitrary moving rate, seed and
contrast sequences. There is no lower bound on the return scale. -/
theorem expansion (hν : V.ν ≤ V.x) (hcut : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2) :
    Tendsto (fun i => (j.U i - baseline V * moment V.μ j.test V.ψ - s.coefficient i * (j.g i * s.f i) * s.R i) /
      (1 + s.R i)) atTop (𝓝 0) := by
  have hp (i) : 0 ≤ s.R i := (returnScale_pos (sub_nonneg.mpr hν) (s.time i) (s.rate i)).le
  obtain ⟨B,hB,hb⟩ := j.transfer_bounded hν hcut
  apply expansion_join (F := j.transfer) (K := j.prediction) hp (s.direct_limit.mul_const (moment V.μ j.test V.ψ))
  · simpa only [remainder,direct,j.signal_eq hν] using j.bounded_remainder hν hcut
  · apply weighted_return hp hB hb
    intro φ hφ η hη hr
    exact (j.pick φ hφ.tendsto_atTop).transfer_limit hν (fun i => hcut (φ i))
      hη (Eventually.of_forall hr)


end Direction
end PlacementProofs.Series

namespace PlacementProofs.Tied

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : System Ω} {ι : Type*} [DecidableEq ι]

/-- Test an orthonormal set of directions. The only changes between the
systems for the separate input columns are the initial modes. -/
structure Modes (V : System Ω) (ι : Type*) [DecidableEq ι] where
  field : ι → C(Ω,ℝ)
  centered : ∀ i, moment V.μ (field i) 1 = 0
  ortho : ∀ i j, moment V.μ (field i) (field j) = if i = j then 1 else 0

def Modes.input (m : Modes V ι) (j : ι) : System Ω :=
  { V with ψ := m.field j, centered := m.centered j, unit := by simpa using m.ortho j j }

/-- The two overlaps are measured on the same placement. No superposition
of solutions is assumed. -/
structure Trials (m : Modes V ι) where
  column : ∀ j, Series (m.input j)
  row : ∀ _i j : ι, (column j).Direction
  test : ∀ i j, (row i j).test = m.field i
  T : ℕ → ℝ
  k : ℕ → ℝ
  v : ℕ → ι → ℝ
  clock : ∀ j, (column j).T = T
  rate : ∀ j, (column j).k = k
  in_overlap : ∀ i j, (column j).f i = v i j
  out_overlap : ∀ i j n, (row i j).g n = v n i

namespace Trials
variable {m : Modes V ι} (b : Trials m)

def R (n : ℕ) := returnScale (V.x-V.ν) (b.T n) (b.k n)
def K (n : ℕ) := forwardKernel V.ν 0 V.x (b.k n) (sub_nonneg.mpr V.order)
def readings (n : ℕ) : Matrix ι ι ℝ := Matrix.of fun i j => (b.row i j).U n
def correction (n : ℕ) : Matrix ι ι ℝ :=
  Matrix.vecMulVec (fun i => b.K n * b.R n * b.v n i) (b.v n)

theorem rank_bound [Fintype ι] (n : ℕ) : (b.correction n).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le _ _

/-- Matrix expansion, entry by entry, for the original nonlinear trials.
The remainders may be made small simultaneously for every finite set of rows
and columns. -/
theorem matrix_expansion (hν : V.ν ≤ V.x) (hcut : ∀ n, b.k n ≤ V.x-V.ν+V.ν/2)
    (i j : ι) :
    Tendsto (fun n => (b.readings n i j - Series.baseline V * (1 : Matrix ι ι ℝ) i j -
      b.correction n i j)/(1+b.R n)) atTop (𝓝 0) := by
  have hc (n) : (b.column j).k n ≤ V.x-V.ν+V.ν/2 := by rw [b.rate]; exact hcut n
  have h := (b.row i j).expansion hν hc
  refine h.congr fun n => ?_
  change ((b.row i j).U n - Series.baseline V * moment V.μ (b.row i j).test (m.field j) -
    forwardKernel V.ν 0 V.x ((b.column j).k n) (sub_nonneg.mpr V.order) *
      ((b.row i j).g n * (b.column j).f n) *
        returnScale (V.x-V.ν) ((b.column j).T n) ((b.column j).k n)) /
      (1+returnScale (V.x-V.ν) ((b.column j).T n) ((b.column j).k n)) = _
  rw [b.test,m.ortho,b.rate,b.clock,b.in_overlap,b.out_overlap, Matrix.one_apply]
  change ((b.row i j).U n - _ - b.K n * _ * b.R n)/(1+b.R n) =
    ((b.row i j).U n - _ - b.K n * b.R n * b.v n i * b.v n j)/(1+b.R n)
  ring

theorem simultaneous [Fintype ι] (hν : V.ν ≤ V.x)
    (hcut : ∀ n, b.k n ≤ V.x-V.ν+V.ν/2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i j, |(b.readings n i j - Series.baseline V * (1 : Matrix ι ι ℝ) i j -
      b.correction n i j)/(1+b.R n)| < ε := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  simpa only [Real.dist_eq,sub_zero] using Metric.tendsto_nhds.mp (b.matrix_expansion hν hcut i j) ε he


def dualBias (m : Modes V ι) (i j : ι) (a : ℝ) :=
  (1 : C(Ω,ℝ)) + a • (m.field i + m.field j)

/-- The square example only uses the two sup bounds and orthogonality.
The displayed bias range makes the seed nonnegative and at most two. -/
theorem dualBias_seed {i j : ι} (hij : i ≠ j)
    (hi : ‖m.field i‖ ≤ √2) (hj : ‖m.field j‖ ≤ √2)
    {a ε : ℝ} (ha : 0 < a) (ha' : a < 1/(2*√2)) (he : 0 < ε) (he' : ε ≤ 1/2) :
    CappedSeed V.μ ε (dualBias m i j a) ∧
    moment V.μ (m.field i) (dualBias m i j a) = a ∧
    moment V.μ (m.field j) (dualBias m i j a) = a := by
  have hmean (u : ι) : moment V.μ 1 (m.field u) = 0 := by
    simpa [moment] using m.centered u
  have hnorm : ‖a • (m.field i+m.field j)‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) ha.le).trans
    exact (mul_le_mul_of_nonneg_left
      (by linarith : ‖m.field i‖ + ‖m.field j‖ ≤ 2*√2) ha.le).trans
      ((lt_div_iff₀ (by positivity : 0 < 2*√2)).mp ha').le
  refine ⟨⟨field_integrable V.μ _, Eventually.of_forall fun x => ?_, ?_⟩,?_,?_⟩
  · have h := ((a • (m.field i+m.field j)).norm_coe_le_norm x).trans hnorm
    rw [Real.norm_eq_abs,abs_le] at h
    have hε : 2 ≤ ε⁻¹ := by rw [← one_div,le_div_iff₀ he]; linarith
    simp only [dualBias,ContinuousMap.add_apply,ContinuousMap.one_apply] at *
    constructor <;> linarith
  · have h : moment V.μ 1 (dualBias m i j a) = 1 := by
      simp [dualBias,moment_one,hmean]
    simpa [moment] using h
  · simp [dualBias,m.centered,m.ortho,hij]
  · simp [dualBias,m.centered,m.ortho,hij.symm]

/-- Cross-axis conversion has no direct term. The same bias enters once
through the input mode and once through the observed mode. -/
theorem cross_axis (hν : V.ν ≤ V.x) (hcut : ∀ n, b.k n ≤ V.x-V.ν+V.ν/2)
    {i j : ι} (hij : i ≠ j) {a : ℝ}
    (hv : ∀ᶠ n in atTop, ∀ u, b.v n u = moment V.μ (m.field u) (dualBias m i j a)) :
    Tendsto (fun n => (b.readings n i j - a^2*b.K n*b.R n)/(1+b.R n)) atTop (𝓝 0) := by
  refine (b.matrix_expansion hν hcut i j).congr' ?_
  filter_upwards [hv] with n hn
  simp [hij,correction,Matrix.vecMulVec,hn,dualBias,
    m.centered,m.ortho,hij.symm]
  ring

end Trials
end PlacementProofs.Tied
end
