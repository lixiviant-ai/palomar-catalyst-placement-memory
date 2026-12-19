module
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Sharp mixing thresholds for catalyst placement memory in reaction–diffusion systems

A seed is a spatial profile of unit mass. Multiplication by exp(−νT)
sets its initial catalyst concentration. A trial measures how much
of a substrate harmonic survives at time T relative to free diffusion.

* Sections 2 and 3 specify the vessel, equations and uniform reference.
* Sections 5 and 6 identify the return term and its positive coefficient.
* Sections 7 and 8 supply the converse and the sharp threshold.

The analytic inputs appear in Heat. Trials supplies a solution family.
The converse assumes a connected vessel. Write x ≤ y for the two
positive substrate rates, ν > 0 for catalyst growth and k > 0 for
catalyst diffusion. In the return regime x ≥ ν the cutoff is x − ν/2.
The analytic existence and continuation results assume normality,
weakly regular volume, agreement of the generator with the derivative
at zero and a positive-time operator derivative bounded by K/t.
We also prove uniqueness and construct interval and rectangle models.

Higher products and the full contrast expansion
at moving observation times are in the supporting library. The Neumann heat kernel on general smooth
domains remains a classical input. Solver accuracy and the results of the
background papers are outside the comparison.
-/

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

namespace CatalystPlacement

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : Vessel Ω} {H : Heat V} (b : Trials H)

/-- **Section 3.** For ν > 0 and d ≥ 0 the uniform reference exists and is unique. The pair tends to (1,0) in the remote past and evolves with the logistic catalyst history and excess damping d. -/
theorem uniform_reference {ν d : ℝ} (hν : 0 < ν) (hd : 0 ≤ d) :
    ∃! f, Reference ν d f := by
  sorry

/-- **Section 6.** The backward observation row exists for every nonnegative damping difference. -/
theorem backward_exists (ν : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ∃ p q, Backward ν d p q := by
  sorry

/-- **Section 6.** For ν > 0, damping difference d ≥ 0, a backward row and catalyst rate k below x, the return coefficient is strictly positive and continuous in k. -/
theorem positive_return {ν d x k : ℝ} {p q : ℝ → ℝ}
    (hν : 0 < ν) (hd : 0 ≤ d) (h : Backward ν d p q) (hk : k < x) :
    0 < kernel ν x k p q ∧ ContinuousAt (fun u => kernel ν x u p q) k := by
  sorry

/-- **Section 8.** The clock correction exists. For positive observation times it solves the defining equation of the positive Lambert W function. -/
theorem clock_exists : ∃ W : ℝ → ℝ, ∀ t > 0, 0 < W t ∧ W t * exp (W t) = t := by
  sorry

/-- **Theorem 2.** If kT tends to infinity, the error tends uniformly to zero for x < ν or k > x − ν/2. In the remaining regime the leading correction is the squared seed overlap times the kernel and the return scale. The remainder divided by one plus that scale tends uniformly to zero. -/
theorem uniform_expansion {f : ℝ → ℝ × ℝ} (hf : Reference V.ν (V.y-V.x) f)
    {p q : ℝ → ℝ} (h : Backward V.ν (V.y-V.x) p q) :
    Expansion b (f 0).1 p q := by
  sorry

/-- **Theorem 1.** On a connected vessel, for the supplied heat flow and solution family, the largest error tends to zero exactly when accumulated catalyst mixing diverges after subtracting the correction. That correction is zero for x below ν, W(T) at equality and (x−ν)T above ν. -/
theorem sharp_boundary [PreconnectedSpace Ω]
    {W : ℝ → ℝ} (hW : ∀ t > 0, 0 < W t ∧ W t * exp (W t) = t)
    {f : ℝ → ℝ × ℝ} (hf : Reference V.ν (V.y-V.x) f) :
    Tendsto (error b (f 0).1) atTop (𝓝 0) ↔ threshold (V.x-V.ν) b.T b.k W := by
  sorry

/-- **Section 2.** The initial rate of change of mean A is minus the contrast times the initial catalyst mass times the signed overlap. This includes discontinuous seeds. -/
theorem initial_rate (i : ℕ) (w : (Ω → ℝ) × ℝ) (hw : w ∈ seeds V (b.T i)) :
    HasDerivWithinAt (fun t => 1 + w.2 * ∫ z, (b.u i w).a t z ∂V.μ)
      (-w.2 * exp (-V.ν*b.T i) * (∫ z, w.1 z * V.ψ z ∂V.μ)) (Ici 0) 0 := by
  sorry

/-- **Theorem 1.** On a connected vessel, forgetting uniformly over placements at even one fixed admissible positive contrast forces the same threshold. -/
theorem fixed_contrast [PreconnectedSpace Ω] {W : ℝ → ℝ}
    (hW : ∀ t > 0, 0 < W t ∧ W t * exp (W t) = t)
    {f : ℝ → ℝ × ℝ} (hf : Reference V.ν (V.y-V.x) f)
    {δ : ℝ} (hδ : δ ∈ Ioc 0 V.δ₀)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ w ∈ seeds V (b.T i), w.2 = δ →
      |output b i w - (f 0).1| < ε) :
    threshold (V.x-V.ν) b.T b.k W := by
  sorry

/-- **Theorem 2.** For x ≥ ν, k ≤ x − ν/2, diverging kT and return scale eventually bounded away from zero, the normalized mean approaches a negative multiple of the signed seed projection. The convergence holds for moving placements and contrasts. -/
theorem signed_mean (w : ℕ → (Ω → ℝ) × ℝ) (hw : ∀ i, w i ∈ seeds V (b.T i))
    (hm : Tendsto (fun i => b.k i * b.T i) atTop atTop)
    (hν : V.ν ≤ V.x) (hcut : ∀ i, b.k i ≤ V.x-V.ν+V.ν/2)
    {η : ℝ} (hη : 0 < η) (hr : ∀ᶠ i in atTop, η ≤ scale (V.x-V.ν) (b.T i) (b.k i)) :
    Tendsto (fun i =>
      (∫ z, (b.u i (w i)).a (b.T i) z ∂V.μ) /
      (exp (-(V.ν*b.T i)) * ∫ r in (0:ℝ)..b.T i, exp (-((V.x-V.ν+b.k i)*r))) +
      exp (-2*(log 2 / V.ν)) * (1+2*(log 2 / V.ν)) *
        (∫ z, (w i).1 z * V.ψ z ∂V.μ)) atTop (𝓝 0) := by
  sorry

/-- **Section 4.** At every positive time in a trial the catalyst lies between zero and one. Both substrate concentrations are nonnegative and bounded by their common initial upper estimate plus elapsed time. -/
theorem concentration_bounds (i : ℕ) (w : (Ω → ℝ) × ℝ) (hw : w ∈ seeds V (b.T i))
    (t : ℝ) (ht : t ∈ Ioc 0 (b.T i)) (z : Ω) :
    1+w.2*(b.u i w).a t z ∈ Icc 0 (1+w.2 * ‖V.ψ‖+t) ∧
    1+w.2*(b.u i w).b t z ∈ Icc 0 (1+w.2 * ‖V.ψ‖+t) ∧
    (b.u i w).c t z ∈ Icc (0:ℝ) 1 := by
  sorry

/-- **Section 9.** On a connected vessel with fixed diffusivities and a common positive clock rate, the uniform error tends to zero exactly when the first eigenvalue times the difference between the substrate and catalyst diffusivities is strictly below catalyst growth. -/
theorem fixed_diffusion [PreconnectedSpace Ω] {A C γ q μ : ℝ} (hq : 0 < q)
    (hx : V.x = μ*A/q) (hν : V.ν = γ/q) (hk : ∀ i, b.k i = μ*C/q)
    {f : ℝ → ℝ × ℝ} (hf : Reference V.ν (V.y-V.x) f) :
    Tendsto (CatalystPlacement.error b (f 0).1) atTop (𝓝 0) ↔ μ*(A-C) < γ := by
  sorry

/-- **Appendix A.** When substrate rates coincide and growth is one, the return integral at k = x − 1 has the displayed closed form. -/
theorem equal_rates {p q : ℝ → ℝ} (h : Backward 1 0 p q) (x : ℝ) :
    kernel 1 x (x-1) p q = log 2*(log 2-1/2) := by
  sorry

/-- **Section 9.** For a fixed catalyst rate below x − ν and convergent seed projection, the unscaled measured coefficient tends to zero, even if the initial contrast varies. -/
theorem absolute_decay {k l : ℝ} (hk : ∀ i, b.k i = k) (hfast : V.ν+k < V.x)
    {w : ℕ → (Ω → ℝ) × ℝ} (hw : ∀ᶠ i in atTop, w i ∈ seeds V (b.T i))
    (hf : Tendsto (fun i => ∫ z, (w i).1 z * V.ψ z ∂V.μ) atTop (𝓝 l)) :
    Tendsto (fun i => (w i).2 * ∫ z, (b.u i (w i)).a (b.T i) z * V.ψ z ∂V.μ)
      atTop (𝓝 0) := by
  sorry

/-- **Section 4.** For an analytic heat flow whose positive-time operator derivative is bounded by K divided by time, the reaction equations admit a solution through any finite activation time. The initial profile is integrable, nonnegative, of unit mass and subject to the seed cap. The generator must agree with the heat derivative on its domain. -/
theorem solution_exists [NormalSpace Ω] [V.μ.WeaklyRegular]
    (hL : ∀ v w, HasDerivWithinAt (fun r => H.S r v) w (Ici 0) 0 → H.L v = w)
    {D : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)} {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ r > 0, HasDerivAt H.S (D r) r) (hD : ∀ r > 0, ‖D r‖ ≤ K/r)
    {T k : ℝ} (hT : 0 < T) (hk : 0 < k) {w : (Ω → ℝ) × ℝ} (hw : w ∈ seeds V T) :
    ∃ u, SolutionOn H T k w u := by
  sorry

/-- **Section 4.** With fixed heat, time, rates, profile and contrast, any two solutions agree at every time in the closed observation interval. -/
theorem solution_unique {T k : ℝ} (hk : 0 < k) {w} (hw : w ∈ seeds V T)
    {u v : Fields Ω} (hu : SolutionOn H T k w u) (hv : SolutionOn H T k w v) :
    EqOn u.a v.a (Icc 0 T) ∧ EqOn u.b v.b (Icc 0 T) ∧ EqOn u.c v.c (Icc 0 T) := by
  sorry

/-- **Section 4.** For each sequence of positive observation times tending to infinity and every sequence of positive catalyst rates, the analytic heat assumptions give solutions for all admissible inputs. -/
theorem admissible_trials [NormalSpace Ω] [V.μ.WeaklyRegular]
    (hL : ∀ v w, HasDerivWithinAt (fun r => H.S r v) w (Ici 0) 0 → H.L v = w)
    {D : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)} {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ r > 0, HasDerivAt H.S (D r) r) (hD : ∀ r > 0, ‖D r‖ ≤ K/r)
    {T k : ℕ → ℝ} (ht : ∀ i, 0 < T i) (hk : ∀ i, 0 < k i) (hg : Tendsto T atTop atTop) :
    ∃ p : Trials H, p.T = T ∧ p.k = k := by
  sorry

/-- **Section 4.** On the unit interval with normalized Lebesgue measure, first cosine and contrast cap at most 1/√2, a reflecting heat flow acts on mode n with decay rate n squared. This construction supplies solutions for every permitted schedule, including the largest allowed contrast. -/
theorem interval_model {x y ν δ : ℝ} (hx : 0 < x) (hy : x ≤ y) (hν : 0 < ν)
    (hδ : 0 < δ) (hcap : δ ≤ 1/√2) :
    ∃ V : Vessel unitInterval, V.μ = volume ∧
      (∀ z, V.ψ z = √2 * cos (π*z.val)) ∧ V.x = x ∧ V.y = y ∧ V.ν = ν ∧ V.δ₀ = δ ∧
      ∃ H : Heat V, (∀ t ≥ 0, ∀ n : ℕ, ∀ v : C(unitInterval,ℝ),
        (∀ z, v z = cos ((n:ℝ)*π*z.val)) → H.S t v = exp (-((n:ℝ)^2)*t) • v) ∧
        ∀ T k : ℕ → ℝ, (∀ i, 0 < T i) → (∀ i, 0 < k i) → Tendsto T atTop atTop →
          ∃ b : Trials H, b.T = T ∧ b.k = k := by
  sorry

/-- **Section 8.1.** For an axis rate ratio r ≥ 1 and contrast cap at most 1/√2, the product cosine modes decay at rates n² + rm². The reflecting rectangle supports all admissible schedules. -/
theorem rectangle_model {x y ν δ r : ℝ} (hx : 0 < x) (hy : x ≤ y) (hν : 0 < ν)
    (hδ : 0 < δ) (hcap : δ ≤ 1/√2) (hr : 1 ≤ r) :
    ∃ V : Vessel (unitInterval × unitInterval), V.μ = volume.prod volume ∧
      (∀ z, V.ψ z = √2 * cos (π*z.1.val)) ∧ V.x = x ∧ V.y = y ∧ V.ν = ν ∧ V.δ₀ = δ ∧
      ∃ H : Heat V, (∀ t ≥ 0, ∀ n m : ℕ, ∀ v : C(unitInterval × unitInterval,ℝ),
        (∀ z, v z = cos ((n:ℝ)*π*z.1.val)*cos ((m:ℝ)*π*z.2.val)) →
        H.S t v = exp (-((n:ℝ)^2+r*(m:ℝ)^2)*t) • v) ∧
        ∀ T k : ℕ → ℝ, (∀ i, 0 < T i) → (∀ i, 0 < k i) → Tendsto T atTop atTop →
          ∃ b : Trials H, b.T = T ∧ b.k = k := by
  sorry

/-- **Section 8.** At x = ν a finite offset from W(T) gives a nonzero limiting worst error proportional to the square of the peak amplitude. -/
theorem critical_error_result {W : ℝ → ℝ} (hW : ∀ t > 0, 0 < W t ∧ W t * exp (W t) = t)
    {f : ℝ → ℝ × ℝ} (hf : Reference V.ν (V.y-V.x) f)
    {p q : ℝ → ℝ} (h : Backward V.ν (V.y-V.x) p q)
    (hΔ : V.x = V.ν) {s : ℝ}
    (hs : Tendsto (fun i => b.k i*b.T i-W (b.T i)) atTop (𝓝 s)) :
    Tendsto (CatalystPlacement.error b (f 0).1) atTop
      (𝓝 (kernel V.ν V.x 0 p q * ‖V.ψ‖ ^ 2 * exp (-s))) := by
  sorry

/-- **Section 8.** For x > ν a finite offset from the linear threshold gives a worst error proportional to the exponential of the negative offset. -/
theorem supercritical_error_result {f : ℝ → ℝ × ℝ} (hf : Reference V.ν (V.y-V.x) f)
    {p q : ℝ → ℝ} (h : Backward V.ν (V.y-V.x) p q)
    (hΔ : V.ν < V.x) {s : ℝ}
    (hs : Tendsto (fun i => b.k i*b.T i-(V.x-V.ν)*b.T i) atTop (𝓝 s)) :
    Tendsto (CatalystPlacement.error b (f 0).1) atTop
      (𝓝 (kernel V.ν V.x (V.x-V.ν) p q * ‖V.ψ‖ ^ 2 * (exp (-s)/(2*(V.x-V.ν))))) := by
  sorry

/-- **Section 8.1.** For x ≥ ν and kT tending to infinity, the return onto any first mode is given by the product of the two seed projections times the kernel and scale, up to an error small relative to one plus the scale, uniformly for k ≤ x − ν/2. -/
theorem tied_result {ζ : C(Ω,ℝ)} {p q : ℝ → ℝ} (eig : ∀ t ≥ 0, H.S t ζ = exp (-t) • ζ) {f : ℝ → ℝ × ℝ}
    (hf : Reference V.ν (V.y-V.x) f) (h : Backward V.ν (V.y-V.x) p q)
    (hν : V.ν ≤ V.x) (hm : Tendsto (fun i => b.k i * b.T i) atTop atTop)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ w ∈ seeds V (b.T i), b.k i ≤ V.x-V.ν+V.ν/2 →
      |exp (V.x*b.T i) * (∫ z, (b.u i w).a (b.T i) z * ζ z ∂V.μ) -
        (f 0).1 * (∫ z, V.ψ z * ζ z ∂V.μ) -
        kernel V.ν V.x (b.k i) p q *
          ((∫ z, w.1 z * ζ z ∂V.μ) * (∫ z, w.1 z * V.ψ z ∂V.μ)) *
          scale (V.x-V.ν) (b.T i) (b.k i)| ≤ ε * (1+scale (V.x-V.ν) (b.T i) (b.k i)) := by
  sorry

/-- **Section 8.1.** For x ≥ ν, diverging kT and k eventually at most x − ν/2, orthogonal first modes have zero direct signal. The leading response uses the seed projections onto both modes. -/
theorem tied_off_diagonal {ζ : C(Ω,ℝ)} {p q : ℝ → ℝ} (eig : ∀ t ≥ 0, H.S t ζ = exp (-t) • ζ)
    (ho : (∫ z, V.ψ z * ζ z ∂V.μ) = 0) (h : Backward V.ν (V.y-V.x) p q)
    (hν : V.ν ≤ V.x) (hm : Tendsto (fun i => b.k i * b.T i) atTop atTop)
    (w : ℕ → (Ω → ℝ) × ℝ) (hw : ∀ᶠ i in atTop, w i ∈ seeds V (b.T i))
    (hcut : ∀ᶠ i in atTop, b.k i ≤ V.x-V.ν+V.ν/2) :
    Tendsto (fun i => (exp (V.x*b.T i) * (∫ z, (b.u i (w i)).a (b.T i) z * ζ z ∂V.μ) -
        kernel V.ν V.x (b.k i) p q *
          ((∫ z, (w i).1 z * ζ z ∂V.μ) * (∫ z, (w i).1 z * V.ψ z ∂V.μ)) *
          scale (V.x-V.ν) (b.T i) (b.k i)) /
          (1+scale (V.x-V.ν) (b.T i) (b.k i))) atTop (𝓝 0) := by
  sorry

/-- **Section 9.** When A > C and γ and L are positive, the fixed-diffusion inequality on an interval holds exactly for L > π√((A − C)/γ). -/
theorem interval_threshold {A C γ L : ℝ} (hL : 0 < L) (hγ : 0 < γ) (hAC : C < A) :
    π^2/L^2*(A-C) < γ ↔ π*√((A-C)/γ) < L := by
  sorry

/-- **Section 9.** With positive growth and catalyst diffusion at least as fast as the substrate, every nonnegative eigenvalue satisfies the strict inequality. -/
theorem no_length_restriction {A C γ μ : ℝ} (hγ : 0 < γ) (hm : 0 ≤ μ)
    (hAC : A ≤ C) : μ*(A-C) < γ := by
  sorry

/-- **Section 9.** If a common interval bounds the signed margin, a negative upper endpoint ensures strict negativity throughout the parameter set. A nonnegative lower endpoint rules it out throughout. Apply this test to μ(A − C) − γ under the fixed-diffusion hypotheses. -/
theorem uncertainty_test {X : Type*} {D : Set X} {margin : X → ℝ} {l u : ℝ}
    (hb : ∀ x ∈ D, margin x ∈ Icc l u) :
    (u < 0 → ∀ x ∈ D, margin x < 0) ∧
    (0 ≤ l → ∀ x ∈ D, ¬ margin x < 0) := by
  sorry

/-- **Section 9.** Two closed intervals of equal radius are disjoint exactly when their centers differ by more than twice that radius. -/
theorem error_bars (a b σ : ℝ) :
    Disjoint (Icc (a-σ) (a+σ)) (Icc (b-σ) (b+σ)) ↔ 2*σ < |a-b| := by
  sorry

/-- **Section 8.1.** For unit-mass profiles bounded between zero and 1/ε on the unit interval, 0 < ε ≤ 1, the endpoint layers attain the positive and negative extremes of the cosine projection. Both extremes are zero at ε = 1. -/
theorem interval_layers {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    let allowed := fun f : ℝ → ℝ => IntervalIntegrable f volume 0 1 ∧
      (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x ∧ f x ≤ ε⁻¹) ∧ (∫ x in (0:ℝ)..1, f x) = 1
    let coef := fun f : ℝ → ℝ => ∫ x in (0:ℝ)..1, f x * (√2*cos (π*x))
    let layer := {x : ℝ | x ≤ ε}.indicator (fun _ => ε⁻¹)
    let bound := √2*sin (π*ε)/(π*ε)
    (∀ f, allowed f → |coef f| ≤ bound) ∧ (allowed layer ∧ coef layer = bound) ∧
      (allowed (fun x => layer (1-x)) ∧ coef (fun x => layer (1-x)) = -bound) := by
  sorry

/-- **Section 8.1.** On the unit square take 0 < δ ≤ 1/√2, x ≥ ν, kT tending to infinity, k eventually at most x − ν/2 and equal bias 0 < a < 1/(2√2) on both axes. The vertical reading from horizontal input has a cross-mode term. Its leading term is the positive kernel times the squared bias and return scale, with error small relative to one plus that scale. -/
theorem square_reading {x y ν δ a : ℝ}
    (hx : 0 < x) (hy : x ≤ y) (hν : 0 < ν) (hfast : ν ≤ x)
    (hδ : 0 < δ) (hcap : δ ≤ 1/√2)
    (ha : 0 < a) (ha' : a < 1/(2*√2))
    {T k : ℕ → ℝ} (ht : ∀ i, 0 < T i) (hk : ∀ i, 0 < k i)
    (hg : Tendsto T atTop atTop) (hm : Tendsto (fun i => k i*T i) atTop atTop)
    (hcut : ∀ᶠ i in atTop, k i ≤ x-ν+ν/2) :
    ∃ u v : C(unitInterval × unitInterval,ℝ),
      (∀ z, u z = √2*cos (π*z.1.val)) ∧ (∀ z, v z = √2*cos (π*z.2.val)) ∧
      ∃ (V : Vessel (unitInterval × unitInterval)) (H : Heat V) (b : Trials H) (p q : ℝ → ℝ),
      V.μ = volume.prod volume ∧ V.ψ = u ∧ V.x = x ∧ V.y = y ∧ V.ν = ν ∧ V.δ₀ = δ ∧
      b.T = T ∧ b.k = k ∧ Backward ν (y-x) p q ∧
      (∀ᶠ i in atTop, 0 < kernel ν x (k i) p q) ∧
      (∀ᶠ i in atTop, (⇑(1+a • (u+v)),δ) ∈ seeds V (T i)) ∧
      Tendsto (fun i => (exp (x*T i) *
        (∫ z, (b.u i (⇑(1+a • (u+v)),δ)).a (T i) z * v z ∂(volume.prod volume)) -
        a^2 * kernel ν x (k i) p q * scale (x-ν) (T i) (k i)) /
        (1+scale (x-ν) (T i) (k i))) atTop (𝓝 0) := by
  sorry

/-- **Section 9.1.** A midpoint grid with 3N+1 points integrates the product of three retained cosines and a test cosine exactly. -/
theorem midpoint_rule {N i j k l : ℕ}
    (hi : i ≤ N) (hj : j ≤ N) (hk : k ≤ N) (hl : l ≤ N) :
    let m := 3*N+1
    let u := fun (a : ℕ) (x : ℝ) => cos ((a:ℝ)*π*x)
    let g := fun x => u i x*(u j x*(u k x*u l x))
    (∑ r ∈ Finset.range m, g ((2*(r:ℝ)+1)/(2*m))) = m * ∫ x in (0:ℝ)..1, g x := by
  sorry

/-- **Appendix A.** For ν > 0, d > 0 and (1 − ρ)² = dρ, the value of the uniform reference is given by the Gauss hypergeometric function. -/
theorem unequal_reference {ν d ρ : ℝ} {f : ℝ → ℝ × ℝ}
    (hν : 0 < ν) (hd : 0 < d) (hr : (1-ρ)^2 = d*ρ) (hf : Reference ν d f) :
    (f 0).1 = (2:ℝ)^(-((1+ρ)/ν)) *
      ordinaryHypergeometric (-((1-ρ)/ν)) (-((1-ρ)/ν)) (d/ν) ((1:ℝ)/2) := by
  sorry

/-- **Appendix A.** For positive growth and equal substrate diffusion rates the uniform reference at activation has an elementary expression. -/
theorem equal_reference_value {ν : ℝ} {f : ℝ → ℝ × ℝ}
    (hν : 0 < ν) (hf : Reference ν 0 f) :
    (f 0).1 = exp (-2*(log 2/ν))*(1+log 2/ν) := by
  sorry

/-- **Appendix A.** At equal substrate rates and the linear threshold the return coefficient has a closed form for every positive growth rate. A positive catalyst rate at this threshold requires x > ν. At x = ν the formula evaluates the kernel at k = 0. -/
theorem equal_return {ν : ℝ} {p q : ℝ → ℝ}
    (hν : 0 < ν) (h : Backward ν 0 p q) (x : ℝ) :
    kernel ν x (x-ν) p q =
      4*(log 2/ν)*exp (-2*(log 2/ν))*((log 2-1/2)/ν) := by
  sorry

/-- **Section 10.** Under the analytic heat assumptions, each fixed trial extends to all positive times. For each index held fixed, all three physical concentrations converge uniformly in space to one. The time needed may depend on the seed. -/
theorem equilibrium_limit [NormalSpace Ω] [V.μ.WeaklyRegular]
    (w : ℕ → (Ω → ℝ) × ℝ)
    (hL : ∀ v w, HasDerivWithinAt (fun r => H.S r v) w (Ici 0) 0 → H.L v = w)
    {D : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)} {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ r > 0, HasDerivAt H.S (D r) r) (hD : ∀ r > 0, ‖D r‖ ≤ K/r)
    (hw : ∀ i, w i ∈ seeds V (b.T i)) :
    ∃ u, Extends b w u ∧ ∀ i,
      Tendsto (fun t => 1+(w i).2 • (u i).a t) atTop (𝓝 1) ∧
      Tendsto (fun t => 1+(w i).2 • (u i).b t) atTop (𝓝 1) ∧
      Tendsto (u i).c atTop (𝓝 1) := by
  sorry

/-- **Section 8.2.** Under the analytic heat assumptions, when kT tends to infinity the first crossing of a fixed fraction 0 < θ < 1 by either the minimum or the average eventually exists and has the stated logarithmic shift. The catalyst converges uniformly in space to that fraction at the crossing. -/
theorem first_crossings [NormalSpace Ω] [V.μ.WeaklyRegular]
    (w : ℕ → (Ω → ℝ) × ℝ)
    (hL : ∀ v w, HasDerivWithinAt (fun r => H.S r v) w (Ici 0) 0 → H.L v = w)
    {D : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)} {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ r > 0, HasDerivAt H.S (D r) r) (hD : ∀ r > 0, ‖D r‖ ≤ K/r)
    (hw : ∀ i, w i ∈ seeds V (b.T i))
    (hm : Tendsto (fun i => b.k i*b.T i) atTop atTop)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    ∃ u, Extends b w u ∧ ∀ d : ℕ → ℝ → ℝ,
      d = (fun i t => ⨅ z, (u i).c t z) ∨ d = (fun i t => ∫ z, (u i).c t z ∂V.μ) →
      ∃ τ : ℕ → ℝ, (∀ᶠ i in atTop, IsLeast {t ∈ Ici (0:ℝ) | θ ≤ d i t} (τ i) ∧
        d i (τ i) = θ) ∧ Tendsto (fun i => τ i - b.T i) atTop
        (𝓝 (V.ν⁻¹ * log (θ/(1-θ)))) ∧
      TendstoUniformly (fun i => ⇑((u i).c (τ i))) (fun _ => θ) atTop := by
  sorry

/-- **Section 9.** At fixed k below x − ν and nonzero limiting overlap, the absolute coefficient has the stated asymptotic equivalent while the normalized excess diverges. -/
theorem physical_asymptotic {k l : ℝ} (hk : ∀ i, b.k i = k) (hfast : V.ν+k < V.x)
    {w : ℕ → (Ω → ℝ) × ℝ} (hw : ∀ᶠ i in atTop, w i ∈ seeds V (b.T i))
    (hf : Tendsto (fun i => ∫ z, (w i).1 z * V.ψ z ∂V.μ) atTop (𝓝 l)) (hl : l ≠ 0)
    {p q : ℝ → ℝ} (h : Backward V.ν (V.y-V.x) p q)
    {f : ℝ → ℝ × ℝ} (href : Reference V.ν (V.y-V.x) f) :
    Tendsto (fun i => ((w i).2 * ∫ z, (b.u i (w i)).a (b.T i) z * V.ψ z ∂V.μ) /
      ((w i).2 * kernel V.ν V.x k p q * (∫ z, (w i).1 z * V.ψ z ∂V.μ)^2 /
        (V.x-V.ν+k) * (exp (-(V.ν*b.T i)) ^ (1+k/V.ν)))) atTop (𝓝 1) ∧
    Tendsto (fun i => output b i (w i) - (f 0).1) atTop atTop := by
  sorry

/-- **Section 4.** On a compact metric vessel, a spatially continuous, positive, symmetric, mass-preserving kernel with the composition law, local Gaussian estimate, volume bounds and spectral normalization gives a heat flow, a time derivative estimate and solutions for every permitted schedule. No time derivative is assumed. -/
theorem spatial_kernel {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (W : Vessel X) (G : ℝ → C(X,C(X,ℝ)))
    {U : Set X} (hu : Dense U) {n : ℕ} (hn : 0 < n)
    {A a B σ r₀ : ℝ} (hA : 0 < A) (ha : 0 < a) (hB : 0 < B) (hs : 0 < σ) (hr : 0 < r₀)
    (lo : ∀ x ∈ U, ∀ r ∈ Ioc 0 r₀, a*r^n ≤ W.μ.real (Metric.ball x r))
    (hi : ∀ x, ∀ r ∈ Ioc 0 r₀, W.μ.real (Metric.ball x r) ≤ B*r^n)
    (hg : ∀ t > 0, σ*t ≤ r₀^2 → ∀ x ∈ U, ∀ y ∈ U,
      G t x y ≤ A / √(W.μ.real (Metric.ball x (√(σ*t))) * W.μ.real (Metric.ball y (√(σ*t)))) *
        exp (-(dist x y)^2/(8*(σ*t))))
    (hp : ∀ t > 0, ∀ x y, 0 < G t x y)
    (hm : ∀ t > 0, ∀ x, (∫ y, G t x y ∂W.μ) = 1)
    (hy : ∀ t > 0, ∀ x y, G t x y = G t y x)
    (hc : ∀ s > 0, ∀ t > 0, ∀ x y,
      G (s+t) x y = ∫ z, G s x z * G t z y ∂W.μ)
    (hf : ∀ t > 0, ∀ x, (∫ y, W.ψ y * G t x y ∂W.μ) = exp (-t) * W.ψ x)
    (he : ∀ v : C(X,ℝ), v ≠ 0 → (∫ z, v z ∂W.μ) = 0 → ∀ r > 0,
      (∀ t > 0, ∀ x, (∫ y, v y * G t x y ∂W.μ) = exp (-r*t) * v x) → 1 ≤ r) :
    ∃ H : Heat W,
      (∀ t > 0, ∀ v x, H.S t v x = ∫ y, v y * G t x y ∂W.μ) ∧
      (∀ v w, HasDerivWithinAt (fun r => H.S r v) w (Ici 0) 0 → H.L v = w) ∧
      (∃ L : ℝ, 0 ≤ L ∧ ∀ t > 0, HasDerivAt H.S (deriv H.S t) t ∧ ‖deriv H.S t‖ ≤ L/t) ∧
      ∀ T k : ℕ → ℝ, (∀ i, 0 < T i) → (∀ i, 0 < k i) → Tendsto T atTop atTop →
        ∃ p : Trials H, p.T = T ∧ p.k = k := by
  sorry

/-- **Sections 9.1 and 10.** For growth one and substrate rates two and four, the return coefficient at catalyst rate one and the uniform reference have the stated decimal enclosures. Adding one eighth of the coefficient gives the limiting biased reading at zero shift for overlap one half. These bounds use the differential equations alone. -/
theorem calibration {f : ℝ → ℝ × ℝ} (hf : Reference 1 2 f)
    {p q : ℝ → ℝ} (b : Backward 1 2 p q) :
    |kernel 1 2 1 p q - 0.1168934794| < 5e-11 ∧
    |(f 0).1 - 0.471241216543| < 5e-13 ∧
    |(f 0).1 + kernel 1 2 1 p q / 8 - 0.485853| < 5e-7 ∧
    |(f 0).1 + kernel 1 2 1 p q / 8 - 0.485852901471| < 5e-13 := by
  sorry

end CatalystPlacement
