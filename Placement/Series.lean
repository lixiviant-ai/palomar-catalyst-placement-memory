module
public import Placement.Absorb
public import Placement.Trace
public import Placement.Expansion

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

/-- Fixed vessel, mode, bounds, and substrate parameters. -/
structure System (Ω : Type*) [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] where
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  n : ℕ
  C : ℝ
  M : ℝ
  x : ℝ
  y : ℝ
  ν : ℝ
  δ₀ : ℝ
  ψ : C(Ω,ℝ)
  L : C(Ω,ℝ) → C(Ω,ℝ)
  P : ℝ → C(Ω,ℝ) → C(Ω,ℝ)
  S : ℝ → C(Ω,ℝ) → C(Ω,ℝ)
  dim : 0 < n
  smooth : 1 ≤ C
  gap : 0 ≤ M
  slow : 0 < x
  order : x ≤ y
  growth : 0 < ν
  contrast : 0 < δ₀
  centered : @moment Ω _ _ _ _ μ prob ψ 1 = 0
  unit : @moment Ω _ _ _ _ μ prob ψ ψ = 1

attribute [instance] System.prob

/-- A sequence of experiments with no convergence conditions on the
placements or initial contrasts. -/
structure Series (V : System Ω) where
  T : ℕ → ℝ
  k : ℕ → ℝ
  δ : ℕ → ℝ
  f : ℕ → ℝ
  a : ℕ → ℝ → C(Ω,ℝ)
  b : ℕ → ℝ → C(Ω,ℝ)
  c : ℕ → ℝ → C(Ω,ℝ)
  H : ℕ → ℝ → Ω → ℝ
  m : ℕ → ℝ → ℝ
  z : ℕ → ℝ → ℝ
  time : ∀ i, 0 < T i
  rate : ∀ i, 0 < k i
  size : ∀ i, |δ i| ≤ V.δ₀
  overlap : ∀ i, |f i| ≤ ‖V.ψ‖
  grows : Tendsto T atTop atTop
  mixing : Tendsto (fun i => k i*T i) atTop atTop
  experiment : ∀ i, Experiment V.μ V.n V.C V.M V.ν V.x V.y (T i) (k i) (δ i) (f i)
    V.L V.P V.ψ (a i) (b i) (c i) (H i) (m i) (z i)
  mild : ∀ i, SubstrateMild V.μ V.S V.M V.x V.y (δ i) (T i) V.ψ (a i) (b i) (c i)
  regular : ∀ i, ContinuousOn (c i) (Ioc 0 (T i))

namespace Series
variable {V : System Ω} (s : Series V)

def g (i : ℕ) := heatCap V.n V.C V.ν (s.T i) (s.k i)
def G (i : ℕ) := heatDecay V.n V.C V.ν (s.T i) (s.k i)
def peakMean (i : ℕ) := meanSup V.μ (s.a i) (s.b i) (s.T i)
def mass (i : ℕ) := meanMass V.ν (V.x-V.ν+s.k i) (s.T i)
def R (i : ℕ) := returnScale (V.x-V.ν) (s.T i) (s.k i)
def J (i : ℕ) := depositError (s.g i) V.ν V.x (s.T i)
def I (i : ℕ) := ∫ r in (0:ℝ)..s.T i, s.G i r
def F (i : ℕ) := returnHistory V.x (s.G i) (s.T i)
def U (i : ℕ) := reading V.μ V.ψ V.x (s.a i) (s.T i)
def e (i : ℕ) (t : ℝ) := errorA V.μ (s.δ i) (s.a i t) (s.b i t) (s.c i t) (freeField V.x V.ψ t)
def q (i : ℕ) (t : ℝ) := errorB V.μ (s.δ i) (s.a i t) (s.b i t) (s.c i t) (freeField V.x V.ψ t)
def err (i : ℕ) := ∫ t in (0:ℝ)..s.T i, residualSize V.ν (s.e i) (s.q i) t

def capBound (V : System Ω) :=
  2 + V.C * (1 + (1/2 : ℝ)^(-(V.n:ℝ)/2)) * (1/V.ν + (1/V.ν)/V.ν)
def Jcost (V : System Ω) := reinsertionCost (weightedCost V.n V.C V.ν V.M V.δ₀ ‖V.ψ‖) (capBound V)
def K (V : System Ω) := absorptionCost V.n V.C V.ν V.M V.δ₀ ‖V.ψ‖ (capBound V)
def physical (i : ℕ) := physicalBudget (s.g i) V.δ₀ ‖V.ψ‖ (capBound V) V.x (s.T i)

theorem decay : Tendsto s.I atTop (𝓝 0) :=
  heatDecay_zero V.dim (zero_le_one.trans V.smooth) V.growth s.rate s.grows s.mixing

theorem free_zero : Tendsto (fun i => freeCost (s.g i) V.x
    (freeConstant V.δ₀ ‖V.ψ‖) (capBound V) (s.T i)) atTop (𝓝 0) :=
  freeCost_zero V.dim (zero_le_one.trans V.smooth) V.growth _ _ s.rate
    (fun _ => V.slow.le) s.grows s.mixing (s.grows.const_mul_atTop V.slow)

theorem physical_zero : Tendsto s.physical atTop (𝓝 0) := by
  have hw := heatWeighted_zero V.dim (zero_le_one.trans V.smooth) V.growth s.rate
    (fun _ => V.slow.le) s.grows s.mixing (s.grows.const_mul_atTop V.slow)
  simpa only [mul_zero,add_zero] using!
    ((hw.add (s.free_zero.const_mul (capBound V))).const_mul (freeConstant V.δ₀ ‖V.ψ‖))

theorem feedback_zero : Tendsto (fun i =>
    feedbackCost V.n V.C V.ν V.M V.δ₀ ‖V.ψ‖ (capBound V) V.x (s.T i) (s.k i))
    atTop (𝓝 0) := by
  simpa only [mul_zero,add_zero] using!
    (((s.decay.const_mul (Jcost V * capBound V)).add s.physical_zero).const_mul
      (meanCost V.ν V.δ₀ ‖V.ψ‖))


theorem g_cont (i) : ContinuousOn (s.g i) (Icc 0 (s.T i)) :=
  heatCap_continuous V.dim (zero_lt_one.trans_le V.smooth) V.growth (s.rate i) (s.T i)

theorem g_pos (i t) : 0 ≤ s.g i t :=
  (heatCap_range V.n (zero_le_one.trans V.smooth) V.ν (s.T i) (s.rate i).le t).1

theorem mean_pos (i) : 0 ≤ s.peakMean i :=
  (abs_nonneg _).trans ((s.mild i).meanMajorizes (left_mem_Icc.mpr (s.time i).le)).1

theorem error_cont (i) : ContinuousOn (s.e i) (Icc 0 (s.T i)) ∧
    ContinuousOn (s.q i) (Icc 0 (s.T i)) :=
  (s.experiment i).error_continuity V.centered (s.mild i).contA (s.mild i).contB (s.regular i)

structure Ready (i : ℕ) : Prop where
  time : 1 ≤ s.T i
  mix : 1 ≤ s.k i * s.T i
  rem : heatRemainder V.n V.C V.ν (s.T i) ≤ 1
  cap : (∫ t in (0:ℝ)..s.T i, s.g i t) ≤ capBound V
  exp : (∫ t in (0:ℝ)..s.T i, ∫ r in (0:ℝ)..t, s.g i r) ≤ capBound V
  tube : freeCost (s.g i) V.x (freeConstant V.δ₀ ‖V.ψ‖) (capBound V) (s.T i) < 1
  small : feedbackCost V.n V.C V.ν V.M V.δ₀ ‖V.ψ‖ (capBound V) V.x (s.T i) (s.k i) ≤ 1/2

theorem ready : ∀ᶠ i in atTop, s.Ready i := by
  filter_upwards [s.grows.eventually (eventually_ge_atTop 1),
    s.mixing.eventually (eventually_ge_atTop 1),
    ((heatRemainder_zero V.dim V.C V.growth).comp s.grows).eventually (ge_mem_nhds zero_lt_one),
    heatCap_exposure_bounded V.dim (zero_le_one.trans V.smooth) V.growth s.rate s.grows s.mixing,
    s.free_zero.eventually (gt_mem_nhds zero_lt_one),
    s.feedback_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with i ht hx hr hh hf hs
  have hi := hh.2
  rw [intervalIntegral.integral_add (heatCap_integrable _ (zero_le_one.trans V.smooth) _ _
    (s.rate i).le _ _) (heatExposure_integrable _ (zero_le_one.trans V.smooth) _ _
    (s.rate i).le _ _)] at hi
  have h₁ : 0 ≤ ∫ t in (0:ℝ)..s.T i, s.g i t :=
    intervalIntegral.integral_nonneg (s.time i).le (fun t _ => s.g_pos i t)
  have h₂ : 0 ≤ ∫ t in (0:ℝ)..s.T i, heatExposure V.n V.C V.ν (s.T i) (s.k i) t :=
    intervalIntegral.integral_nonneg (s.time i).le (fun _ h =>
      intervalIntegral.integral_nonneg h.1 (fun t _ => s.g_pos i t))
  exact ⟨ht,hx,hr,(le_add_of_nonneg_right h₂).trans hi,(le_add_of_nonneg_left h₁).trans hi,hf,hs⟩

theorem absorbed {i : ℕ} (h : s.Ready i) :
    s.err i ≤ meanCost V.ν V.δ₀ ‖V.ψ‖ * (Jcost V * s.J i +
      s.peakMean i * (Jcost V * capBound V * s.I i + s.physical i)) ∧
    s.peakMean i ≤ K V * (s.mass i + s.J i) :=
  (s.experiment i).absorb (s.mild i) V.dim V.smooth V.growth (s.rate i) V.gap
    V.slow.le V.order (s.size i) h.mix h.rem V.centered (s.error_cont i).1 (s.error_cont i).2
    h.cap h.tube h.small

end Series
end PlacementProofs

