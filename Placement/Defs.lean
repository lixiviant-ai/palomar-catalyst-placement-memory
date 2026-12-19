module
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace CatalystPlacement

/-- We use the normalized volume of a connected compact vessel. The initial
contrast is bounded so that the initial concentration of A is nonnegative.
The first eigenvalue of the negative Laplacian is scaled to one. -/
structure Vessel (Ω : Type*) [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] where
  μ : Measure Ω
  probability : IsProbabilityMeasure μ
  support : Measure.IsOpenPosMeasure μ
  ψ : C(Ω,ℝ)
  x : ℝ
  y : ℝ
  ν : ℝ
  δ₀ : ℝ
  slow : 0 < x
  order : x ≤ y
  growth : 0 < ν
  contrast : 0 < δ₀
  initial : ∀ z, 0 ≤ 1 + δ₀ * ψ z
  centered : (∫ z, ψ z ∂μ) = 0
  unit : (∫ z, ψ z * ψ z ∂μ) = 1

attribute [instance] Vessel.probability

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] (V : Vessel Ω)

/-- Continuous fields are integrable on a probability space. We use their
canonical images in L¹ to specify agreement of the two heat operators. -/
def inL1 (v : C(Ω,ℝ)) : Ω →₁[V.μ] ℝ :=
  (show Integrable v V.μ from (integrable_const ‖v‖).mono' v.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => v.norm_coe_le_norm x)).toL1 v

/-- Analytic hypotheses on the normalized Neumann heat flow. The first
operator acts on continuous fields. The second smooths integrable data
at positive time. The smoothing bound is fixed across trials. Only constants are stationary,
and every nonconstant mode decays at rate at least one. -/
structure Heat where
  n : ℕ
  C₀ : ℝ
  dim : 0 < n
  smooth : 1 ≤ C₀
  L : C(Ω,ℝ) → C(Ω,ℝ)
  S : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)
  P : ℝ → (Ω →₁[V.μ] ℝ) →L[ℝ] C(Ω,ℝ)
  zero : ∀ v, S 0 v = v
  evolution : ∀ u ≥ 0, ∀ t ≥ 0, ∀ v, S (t+u) v = S t (S u v)
  joint : ContinuousOn (fun p : ℝ × C(Ω,ℝ) => S p.1 p.2) (Ici 0 ×ˢ univ)
  positive : ∀ t ≥ 0, ∀ v, (∀ z, 0 ≤ v z) → ∀ z, 0 ≤ S t v z
  constants : ∀ t ≥ 0, S t 1 = 1
  mass : ∀ t ≥ 0, ∀ v, (∫ z, S t v z ∂V.μ) = ∫ z, v z ∂V.μ
  symmetric : ∀ t ≥ 0, ∀ u v : C(Ω,ℝ),
    (∫ z, S t v z * u z ∂V.μ) = ∫ z, v z * S t u z ∂V.μ
  first : ∀ t ≥ 0, S t V.ψ = exp (-t) • V.ψ
  fixed : ∀ v : C(Ω,ℝ), (∫ z, v z ∂V.μ) = 0 → (∀ t ≥ 0, S t v = v) → v = 0
  normalized : ∀ v : C(Ω,ℝ), v ≠ 0 → (∫ z, v z ∂V.μ) = 0 → ∀ r > 0,
    (∀ t ≥ 0, S t v = exp (-r*t) • v) → 1 ≤ r
  agrees : ∀ t > 0, ∀ v : C(Ω,ℝ), P t (inL1 V v) = S t v
  restart : ∀ u > 0, ∀ t ≥ 0, ∀ v, P (t+u) v = S t (P u v)
  preserves : ∀ t > 0, ∀ f : Ω → ℝ, ∀ hf : Integrable f V.μ,
    (∫ z, P t (hf.toL1 f) z ∂V.μ) = ∫ z, f z ∂V.μ
  smoothing : ∀ t > 0, ∀ f : Ω → ℝ, ∀ hf : Integrable f V.μ,
    (∀ᵐ z ∂V.μ, 0 ≤ f z) → (∫ z, f z ∂V.μ) = 1 →
    ∀ z, P t (hf.toL1 f) z ≤ C₀*(1+t^(-(n:ℝ)/2))

variable {V} (H : Heat V)

/-- Generator identity on a field, tested at zero heat time. -/
def regular (v : C(Ω,ℝ)) :=
  HasDerivWithinAt (fun t => H.S t v) (H.L v) (Ici 0) 0

/-- A trial starts from a unit-mass nonnegative profile and a positive
contrast. Multiplication by exp(−νT) caps the actual seed at one. -/
def seeds (V : Vessel Ω) (T : ℝ) : Set ((Ω → ℝ) × ℝ) :=
  {w | (Integrable w.1 V.μ ∧ (∀ᵐ z ∂V.μ, 0 ≤ w.1 z ∧ w.1 z ≤ (exp (-(V.ν*T)))⁻¹) ∧
    (∫ z, w.1 z ∂V.μ) = 1) ∧ w.2 ∈ Ioc 0 V.δ₀}

/-- The fields a and b are deviations of A and B from one, divided by
contrast. The catalyst c is used at positive times only. -/
structure Fields (Ω : Type*) [TopologicalSpace Ω] where
  a : ℝ → C(Ω,ℝ)
  b : ℝ → C(Ω,ℝ)
  c : ℝ → C(Ω,ℝ)

/-- Classical solution at positive times with an L¹ catalyst trace. At
zero the stored continuous field is a dummy value. For continuous seeds
the actual positive-time solution extends continuously in the sup norm. -/
structure SolutionOn (T k : ℝ) (w : (Ω → ℝ) × ℝ) (u : Fields Ω) : Prop where
  a₀ : u.a 0 = V.ψ
  b₀ : u.b 0 = 0
  dummy : u.c 0 = 0
  trace : Tendsto (fun r => ∫ z, |u.c r z - exp (-V.ν*T)*w.1 z| ∂V.μ) (𝓝[>] 0) (𝓝 0)
  smoothTrace : ∀ f : C(Ω,ℝ), w.1 = ⇑f → ∃ v : ℝ → C(Ω,ℝ), Continuous v ∧
    v 0 = exp (-V.ν*T) • f ∧ EqOn u.c v (Ioc 0 T)
  ca : ContinuousOn u.a (Icc 0 T)
  cb : ContinuousOn u.b (Icc 0 T)
  cc : ContinuousOn u.c (Ioc 0 T)
  ra : ∀ t ∈ Ioo 0 T, regular H (u.a t)
  rb : ∀ t ∈ Ioo 0 T, regular H (u.b t)
  rc : ∀ t ∈ Ioo 0 T, regular H (u.c t)
  eqn : ∀ t ∈ Ioo 0 T,
    HasDerivAt u.a (V.x • H.L (u.a t) + u.c t * (-(u.a t + u.b t) - w.2 • (u.a t*u.b t))) t ∧
    HasDerivAt u.b (V.y • H.L (u.b t) + u.c t * (u.a t - 3*u.b t +
      w.2 • (u.a t*u.b t - 2*u.b t^2))) t ∧
    HasDerivAt u.c (k • H.L (u.c t) + V.ν • (u.c t - u.c t^2)) t
  bounded : ∃ B : ℝ, ∀ t ∈ Ioc 0 T, ‖u.c t‖ ≤ B

/-- Observation times diverge while catalyst diffusivity may vary.
Solutions are supplied for every admissible placement and contrast. -/
structure Trials where
  T : ℕ → ℝ
  k : ℕ → ℝ
  time : ∀ i, 0 < T i
  rate : ∀ i, 0 < k i
  grows : Tendsto T atTop atTop
  u : ℕ → ((Ω → ℝ) × ℝ) → Fields Ω
  solves : ∀ i w, w ∈ seeds V (T i) → SolutionOn H (T i) (k i) w (u i w)

variable {H} (p : Trials H)

/-- Contrast in the first mode divided by its freely diffusing value. -/
def output (i : ℕ) (w : (Ω → ℝ) × ℝ) :=
  exp (V.x*p.T i) * ∫ z, (p.u i w).a (p.T i) z * V.ψ z ∂V.μ

end CatalystPlacement

namespace CatalystPlacement

/-- The uniform catalyst history at a time measured from activation. -/
def logistic (ν t : ℝ) := 1 / (1 + exp (-ν*t))

/-- The reference starts at (1,0) in the remote past. Its first
coordinate at time zero is the contrast for the limiting uniform seed. -/
def Reference (ν d : ℝ) (f : ℝ → ℝ × ℝ) : Prop :=
  Tendsto f atBot (𝓝 (1,0)) ∧ ∀ t, HasDerivAt f
    (-logistic ν t*((f t).1+(f t).2), logistic ν t*((f t).1-3*(f t).2)-d*(f t).2) t

/-- The pair (p,−q) transports the measured coordinate backwards from
activation. Its argument is elapsed backward time. -/
def Backward (ν d : ℝ) (p q : ℝ → ℝ) : Prop :=
  p 0 = 1 ∧ q 0 = 0 ∧
  (∀ t ≥ 0, HasDerivAt p (-logistic ν (0-t) * (p t + q t)) t) ∧
  (∀ t ≥ 0, HasDerivAt q (logistic ν (0-t) * (p t - 3*q t) - d*q t) t)

/-- The weight for return from the spatial mean. Here x is the slower
substrate rate, k the catalyst rate and v the integrated catalyst exposure. -/
def kernel (ν x k : ℝ) (p q : ℝ → ℝ) :=
  ∫ r in Ioi (0 : ℝ), let a := logistic ν (0-r)
                      let v := log (1 + exp (ν*(0-r))) / ν
                      exp (-(x-k)*r) * a * (1-a) * (4*exp (-2*v)*(v*(p r-q r)+q r))

/-- The leading return scale used when Δ is nonnegative and k positive. -/
def scale (Δ T k : ℝ) := exp (Δ*T-k*T) * (1-exp (-((Δ+k)*T))) / (Δ+k)

/-- The boundary uses the positive inverse W of w ↦ w exp(w). Its value
at nonpositive arguments is immaterial because all times are positive. -/
def threshold (Δ : ℝ) (T k : ℕ → ℝ) (W : ℝ → ℝ) :=
  if Δ < 0 then Tendsto (fun i => k i*T i) atTop atTop else
  if Δ = 0 then Tendsto (fun i => k i*T i - W (T i)) atTop atTop else
  Tendsto (fun i => k i*T i - Δ*T i) atTop atTop

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : Vessel Ω} {H : Heat V} (b : Trials H)

/-- The largest difference from a single reference over all permitted
seeds and positive contrasts at the given observation time. -/
def error (Φ : ℝ) (i : ℕ) :=
  sSup ((fun w => |output b i w - Φ|) '' seeds V (b.T i))

/-- The two estimates hold simultaneously for all admissible inputs,
even when rates cross the cutoff repeatedly. The second error is measured
relative to one plus the return scale. -/
def Expansion (Φ : ℝ) (p q : ℝ → ℝ) : Prop :=
  let Δ := V.x - V.ν
  Tendsto (fun i => b.k i*b.T i) atTop atTop → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    ∀ w ∈ seeds V (b.T i),
      ((Δ < 0 ∨ Δ+V.ν/2 < b.k i) → |output b i w - Φ| ≤ ε) ∧
      (0 ≤ Δ → b.k i ≤ Δ+V.ν/2 →
        |output b i w - Φ - kernel V.ν V.x (b.k i) p q *
          (∫ z, w.1 z * V.ψ z ∂V.μ)^2 * scale Δ (b.T i) (b.k i)| ≤
          ε * (1 + scale Δ (b.T i) (b.k i)))

end CatalystPlacement

namespace CatalystPlacement

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : Vessel Ω} {H : Heat V}

/-- A continuation agrees with the measured trial up to activation and
obeys the same equations for every positive time, with no change of seed. -/
def Extends (b : Trials H) (w : ℕ → (Ω → ℝ) × ℝ) (u : ℕ → Fields Ω) : Prop :=
  ∀ i, (∀ t ∈ Icc 0 (b.T i), (u i).a t = (b.u i (w i)).a t ∧
    (u i).b t = (b.u i (w i)).b t ∧ (u i).c t = (b.u i (w i)).c t) ∧
  ∀ t > 0, regular H ((u i).a t) ∧ regular H ((u i).b t) ∧ regular H ((u i).c t) ∧
    HasDerivAt (u i).a (V.x • H.L ((u i).a t) + (u i).c t *
      (-((u i).a t + (u i).b t) - (w i).2 • ((u i).a t*(u i).b t))) t ∧
    HasDerivAt (u i).b (V.y • H.L ((u i).b t) + (u i).c t * ((u i).a t - 3*(u i).b t +
      (w i).2 • ((u i).a t*(u i).b t - 2*(u i).b t^2))) t ∧
    HasDerivAt (u i).c (b.k i • H.L ((u i).c t) + V.ν • ((u i).c t - (u i).c t^2)) t

end CatalystPlacement
