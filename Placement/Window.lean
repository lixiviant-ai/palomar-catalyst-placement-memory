module
public import Placement.Collapse
public import Placement.MeanLimit

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

namespace Series
variable {V : System Ω} (s : Series V)

def pick (φ : ℕ → ℕ) (h : Tendsto φ atTop atTop) : Series V where
  T := s.T ∘ φ
  k := s.k ∘ φ
  δ := s.δ ∘ φ
  f := s.f ∘ φ
  a := s.a ∘ φ
  b := s.b ∘ φ
  c := s.c ∘ φ
  H := s.H ∘ φ
  m := s.m ∘ φ
  z := s.z ∘ φ
  time i := s.time (φ i)
  rate i := s.rate (φ i)
  size i := s.size (φ i)
  overlap i := s.overlap (φ i)
  grows := s.grows.comp h
  mixing := s.mixing.comp h
  experiment i := s.experiment (φ i)
  mild i := s.mild (φ i)
  regular i := s.regular (φ i)

def backZ (i : ℕ) (r : ℝ) := exp (s.k i*(s.T i-r)) * s.z i (s.T i-r)
def backM (i : ℕ) (r : ℝ) :=
  (s.meanA i (s.T i-r)/s.mass i, s.meanB i (s.T i-r)/s.mass i)

def coefficient (i : ℕ) := forwardKernel V.ν 0 V.x (s.k i) (sub_nonneg.mpr V.order)
def prediction (i : ℕ) := s.coefficient i * (s.f i)^2
def transfer (i : ℕ) := finiteReturn V.x (s.k i) (s.T i) (s.backZ i) (s.p i) (s.qrow i) (s.backM i)

theorem signal_eq (hν : V.ν ≤ V.x) (i) : s.signal i = s.R i * s.transfer i :=
  feedback_to_return hν (s.rate i) (s.time i).le (s.mass_pos hν i).ne'

theorem backZ_limit {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun i => s.backZ i r - s.f i * (gate V.ν (0-r)*(1-gate V.ν (0-r))))
      atTop (𝓝 0) := by
  have ho : ∀ᶠ i in atTop, s.T i + (-r) ∈ Icc 0 (s.T i) := by
    filter_upwards [s.grows.eventually (eventually_ge_atTop r)] with i hi
    exact ⟨by linarith,by linarith⟩
  simpa only [backZ,sub_eq_add_neg,zero_add] using
    (vessel_activation V.dim V.smooth V.growth V.gap V.centered s.rate s.time s.grows s.mixing
      ho tendsto_const_nhds s.overlap s.experiment).2

theorem back_cont (i) : ContinuousOn (s.backZ i) (Ioc 0 (s.T i)) ∧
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
      ((s.experiment i).modeCont.comp hc ht)
  · exact ((ha.comp hc ht).div_const _).prodMk ((hb.comp hc ht).div_const _)

def windowBound (V : System Ω) := max ‖V.ψ‖ (max (gain V * ‖V.ψ‖) (2*meanConstant V))

theorem back_bound (hν : V.ν ≤ V.x) (hcut : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2) :
    ∀ᶠ i in atTop, ∀ r ∈ Ioc 0 (s.T i),
      |s.backZ i r| ≤ windowBound V ∧ amplitude (s.backM i r) ≤ windowBound V := by
  filter_upwards [s.ready,s.peak_bound hν hcut] with i hi hpeak
  intro r hr
  have ht : s.T i-r ∈ Icc 0 (s.T i) := ⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1.le⟩
  constructor
  · apply le_trans _ ((le_max_left _ _).trans (le_max_right _ _))
    have h0 := s.z_bound hi ht
    unfold backZ
    rw [abs_mul,abs_of_pos (exp_pos _)]
    apply (mul_le_mul_of_nonneg_left h0 (exp_pos _).le).trans
    unfold G heatDecay
    rw [exp_neg]
    have h1 := (heatCap_range V.n (zero_le_one.trans V.smooth) V.ν (s.T i)
      (s.rate i).le (s.T i-r)).2
    calc
      _ = gain V * ‖V.ψ‖ * heatCap V.n V.C V.ν (s.T i) (s.k i) (s.T i-r) := by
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
    Tendsto (fun i => s.transfer i - s.prediction i) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (s.back_bound hν hcut)
  let φ := fun i : ℕ => i+N
  have ht : Tendsto φ atTop atTop := tendsto_add_atTop_nat N
  have hf (i) : |s.f (φ i)| ≤ windowBound V :=
    (s.overlap _).trans (le_max_left _ _)
  have hk (i) : s.k (φ i) ∈ Icc 0 (V.x-V.ν/2) :=
    ⟨(s.rate _).le, by linarith [hcut (φ i)]⟩
  have hl := return_limit (s := 0) (Z := s.backZ ∘ φ) (M := s.backM ∘ φ)
    (p := s.p ∘ φ) (q := s.qrow ∘ φ) (f := s.f ∘ φ) (g := s.f ∘ φ)
    (A := s.past ∘ φ) (b := s.k ∘ φ) (T := s.T ∘ φ)
    V.growth (sub_nonneg.mpr V.order) (half_pos V.growth) (s.grows.comp ht) hk
    (fun i => ⟨hf i,hf i⟩) (fun i => s.past_cont (φ i))
    (fun i t _ => s.past_range (φ i) t) (fun _ h => (s.past_lag h).comp ht)
    (fun i => s.dual (φ i)) (fun i => s.back_cont (φ i))
    (fun i => hN _ (Nat.le_add_left N i))
    (fun _ h => (s.backZ_limit h.le).comp ht)
    (fun _ h => (s.centered_mean hν hcut hη hr h.le).comp ht)
  apply (tendsto_add_atTop_iff_nat N).mp
  refine hl.congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply,φ,transfer,prediction,coefficient,pow_two]
  ring

theorem transfer_bounded (hν : V.ν ≤ V.x) (hcut : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2) :
    ∃ B, 0 < B ∧ ∀ᶠ i in atTop, |s.transfer i-s.prediction i| ≤ B := by
  obtain ⟨m₀,M₀,h₀,h₁,hK⟩ := kernel_interval_bounds V.growth
    (sub_nonneg.mpr hν) (sub_nonneg.mpr V.order)
  let B := 6*‖V.ψ‖*gain V*(meanConstant V*capBound V)
  refine ⟨1+|B|+M₀*‖V.ψ‖^2,by positivity,?_⟩
  filter_upwards [s.ready] with i hi
  have h := (bounded_rate_growth hi.time V.growth hν (s.rate i) (hcut i)
    (s.g_cont i) (fun t _ => s.g_pos i t) hi.exp hi.cap (K_pos V)
    (s.mean_pos i) (s.absorbed hi).2).2
  have hp : 0 < s.R i := returnScale_pos (sub_nonneg.mpr hν) (s.time i) (s.rate i)
  have hb := s.signal_bound hi
  rw [s.signal_eq hν,abs_mul,abs_of_pos hp] at hb
  have hF : |s.transfer i| ≤ B := by
    apply (mul_le_mul_iff_right₀ hp).mp
    apply hb.trans
    apply (mul_le_mul_of_nonneg_left h (mul_nonneg (by positivity) (gain_pos V))).trans
    change 6*‖V.ψ‖*gain V*(meanConstant V*capBound V*s.R i) ≤ s.R i*B
    exact le_of_eq (by unfold B; ring)
  have hx := hK (s.k i) ⟨(s.rate i).le,hcut i⟩
  rw [sub_add_cancel] at hx
  have hP : |s.prediction i| ≤ M₀*‖V.ψ‖^2 := by
    unfold prediction coefficient
    rw [abs_mul,abs_of_pos (h₀.trans_le hx.1),abs_pow]
    exact mul_le_mul hx.2 (pow_le_pow_left₀ (abs_nonneg _) (s.overlap i) _) (by positivity) h₁.le
  exact (abs_sub _ _).trans (add_le_add (hF.trans
    ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))) hP)

/-- The return branch of Theorem 2 for arbitrary moving rate, seed and
contrast sequences. There is no lower bound on the return scale. -/
theorem expansion (hν : V.ν ≤ V.x) (hcut : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2) :
    Tendsto (fun i => (s.U i - baseline V - s.coefficient i * s.f i ^ 2 * s.R i) /
      (1 + s.R i)) atTop (𝓝 0) := by
  have hp (i) : 0 ≤ s.R i := (returnScale_pos (sub_nonneg.mpr hν) (s.time i) (s.rate i)).le
  obtain ⟨B,hB,hb⟩ := s.transfer_bounded hν hcut
  apply expansion_join (F := s.transfer) (K := s.prediction) hp s.direct_limit
  · simpa only [remainder,s.signal_eq hν] using s.bounded_remainder hν hcut
  · apply weighted_return hp hB hb
    intro φ hφ η hη hr
    exact (s.pick φ hφ.tendsto_atTop).transfer_limit hν (fun i => hcut (φ i))
      hη (Eventually.of_forall hr)

end Series
end PlacementProofs

