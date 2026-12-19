"""Generate the statements, proofs, metadata and comparator inputs."""
from pathlib import Path
import json, re

ROOT = Path(__file__).resolve().parents[1]
TITLE = "Sharp mixing thresholds for catalyst placement memory in reaction–diffusion systems"
NS = "CatalystPlacement"
DOC = f"""/-!
# {TITLE}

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
"""
OPEN = """@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace CatalystPlacement
"""
CLOSE = "end CatalystPlacement\n"
VARS = """variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : Vessel Ω} {H : Heat V} (b : Trials H)
"""
STATEMENTS = [
("Section 3", "For ν > 0 and d ≥ 0 the uniform reference exists and is unique. The pair tends to (1,0) in the remote past and evolves with the logistic catalyst history and excess damping d.",
"""uniform_reference {ν d : ℝ} (hν : 0 < ν) (hd : 0 ≤ d) :
    ∃! f, Reference ν d f""","exact PlacementProofs.reference_exists hν hd"),
("Section 6", "The backward observation row exists for every nonnegative damping difference.",
"""backward_exists (ν : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ∃ p q, Backward ν d p q""","exact PlacementProofs.adjoint_exists ν 0 hd"),
("Section 6", "For ν > 0, damping difference d ≥ 0, a backward row and catalyst rate k below x, the return coefficient is strictly positive and continuous in k.",
"""positive_return {ν d x k : ℝ} {p q : ℝ → ℝ}
    (hν : 0 < ν) (hd : 0 ≤ d) (h : Backward ν d p q) (hk : k < x) :
    0 < kernel ν x k p q ∧ ContinuousAt (fun u => kernel ν x u p q) k""",
"exact PlacementProofs.kernel_positive hν hd h hk"),
("Section 8", "The clock correction exists. For positive observation times it solves the defining equation of the positive Lambert W function.",
"""clock_exists : ∃ W : ℝ → ℝ, ∀ t > 0, 0 < W t ∧ W t * exp (W t) = t""",
"exact ⟨PlacementProofs.clockRoot, fun _ ht => PlacementProofs.clockRoot_spec ht⟩"),
("Theorem 2", "If kT tends to infinity, the error tends uniformly to zero for x < ν or k > x − ν/2. In the remaining regime the leading correction is the squared seed overlap times the kernel and the return scale. The remainder divided by one plus that scale tends uniformly to zero.",
"""uniform_expansion {f : ℝ → ℝ × ℝ} (hf : Reference V.ν (V.y-V.x) f)
    {p q : ℝ → ℝ} (h : Backward V.ν (V.y-V.x) p q) :
    Expansion b (f 0).1 p q""","exact PlacementProofs.expansion_result b hf h"),
("Theorem 1", "On a connected vessel, for the supplied heat flow and solution family, the largest error tends to zero exactly when accumulated catalyst mixing diverges after subtracting the correction. That correction is zero for x below ν, W(T) at equality and (x−ν)T above ν.",
"""sharp_boundary [PreconnectedSpace Ω]
    {W : ℝ → ℝ} (hW : ∀ t > 0, 0 < W t ∧ W t * exp (W t) = t)
    {f : ℝ → ℝ × ℝ} (hf : Reference V.ν (V.y-V.x) f) :
    Tendsto (error b (f 0).1) atTop (𝓝 0) ↔ threshold (V.x-V.ν) b.T b.k W""",
"exact PlacementProofs.boundary_result b hW hf"),
("Section 2", "The initial rate of change of mean A is minus the contrast times the initial catalyst mass times the signed overlap. This includes discontinuous seeds.",
"""initial_rate (i : ℕ) (w : (Ω → ℝ) × ℝ) (hw : w ∈ seeds V (b.T i)) :
    HasDerivWithinAt (fun t => 1 + w.2 * ∫ z, (b.u i w).a t z ∂V.μ)
      (-w.2 * exp (-V.ν*b.T i) * (∫ z, w.1 z * V.ψ z ∂V.μ)) (Ici 0) 0""",
"exact PlacementProofs.slope b i w hw"),
("Theorem 1", "On a connected vessel, forgetting uniformly over placements at even one fixed admissible positive contrast forces the same threshold.",
"""fixed_contrast [PreconnectedSpace Ω] {W : ℝ → ℝ}
    (hW : ∀ t > 0, 0 < W t ∧ W t * exp (W t) = t)
    {f : ℝ → ℝ × ℝ} (hf : Reference V.ν (V.y-V.x) f)
    {δ : ℝ} (hδ : δ ∈ Ioc 0 V.δ₀)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ w ∈ seeds V (b.T i), w.2 = δ →
      |output b i w - (f 0).1| < ε) :
    threshold (V.x-V.ν) b.T b.k W""",
"exact PlacementProofs.fixed_result b hW hf hδ h"),
("Theorem 2", "For x ≥ ν, k ≤ x − ν/2, diverging kT and return scale eventually bounded away from zero, the normalized mean approaches a negative multiple of the signed seed projection. The convergence holds for moving placements and contrasts.",
"""signed_mean (w : ℕ → (Ω → ℝ) × ℝ) (hw : ∀ i, w i ∈ seeds V (b.T i))
    (hm : Tendsto (fun i => b.k i * b.T i) atTop atTop)
    (hν : V.ν ≤ V.x) (hcut : ∀ i, b.k i ≤ V.x-V.ν+V.ν/2)
    {η : ℝ} (hη : 0 < η) (hr : ∀ᶠ i in atTop, η ≤ scale (V.x-V.ν) (b.T i) (b.k i)) :
    Tendsto (fun i =>
      (∫ z, (b.u i (w i)).a (b.T i) z ∂V.μ) /
      (exp (-(V.ν*b.T i)) * ∫ r in (0:ℝ)..b.T i, exp (-((V.x-V.ν+b.k i)*r))) +
      exp (-2*(log 2 / V.ν)) * (1+2*(log 2 / V.ν)) *
        (∫ z, (w i).1 z * V.ψ z ∂V.μ)) atTop (𝓝 0)""",
"exact PlacementProofs.deposit_result b w hw hm hν hcut hη hr"),
("Section 4", "At every positive time in a trial the catalyst lies between zero and one. Both substrate concentrations are nonnegative and bounded by their common initial upper estimate plus elapsed time.",
"""concentration_bounds (i : ℕ) (w : (Ω → ℝ) × ℝ) (hw : w ∈ seeds V (b.T i))
    (t : ℝ) (ht : t ∈ Ioc 0 (b.T i)) (z : Ω) :
    1+w.2*(b.u i w).a t z ∈ Icc 0 (1+w.2 * ‖V.ψ‖+t) ∧
    1+w.2*(b.u i w).b t z ∈ Icc 0 (1+w.2 * ‖V.ψ‖+t) ∧
    (b.u i w).c t z ∈ Icc (0:ℝ) 1""",
"exact PlacementProofs.field_bounds b i w hw t ht z"),
("Section 9", "On a connected vessel with fixed diffusivities and a common positive clock rate, the uniform error tends to zero exactly when the first eigenvalue times the difference between the substrate and catalyst diffusivities is strictly below catalyst growth.",
"""fixed_diffusion [PreconnectedSpace Ω] {A C γ q μ : ℝ} (hq : 0 < q)
    (hx : V.x = μ*A/q) (hν : V.ν = γ/q) (hk : ∀ i, b.k i = μ*C/q)
    {f : ℝ → ℝ × ℝ} (hf : Reference V.ν (V.y-V.x) f) :
    Tendsto (CatalystPlacement.error b (f 0).1) atTop (𝓝 0) ↔ μ*(A-C) < γ""",
"exact PlacementProofs.physical_result b hq hx hν hk hf"),
("Appendix A", "When substrate rates coincide and growth is one, the return integral at k = x − 1 has the displayed closed form.",
"""equal_rates {p q : ℝ → ℝ} (h : Backward 1 0 p q) (x : ℝ) :
    kernel 1 x (x-1) p q = log 2*(log 2-1/2)""",
"exact PlacementProofs.exact_kernel h x"),
("Section 9", "For a fixed catalyst rate below x − ν and convergent seed projection, the unscaled measured coefficient tends to zero, even if the initial contrast varies.",
"""absolute_decay {k l : ℝ} (hk : ∀ i, b.k i = k) (hfast : V.ν+k < V.x)
    {w : ℕ → (Ω → ℝ) × ℝ} (hw : ∀ᶠ i in atTop, w i ∈ seeds V (b.T i))
    (hf : Tendsto (fun i => ∫ z, (w i).1 z * V.ψ z ∂V.μ) atTop (𝓝 l)) :
    Tendsto (fun i => (w i).2 * ∫ z, (b.u i (w i)).a (b.T i) z * V.ψ z ∂V.μ)
      atTop (𝓝 0)""",
"exact PlacementProofs.absolute_limit b (w := w) hk hfast hw hf"),
("Section 4", "For an analytic heat flow whose positive-time operator derivative is bounded by K divided by time, the reaction equations admit a solution through any finite activation time. The initial profile is integrable, nonnegative, of unit mass and subject to the seed cap. The generator must agree with the heat derivative on its domain.",
"""solution_exists [NormalSpace Ω] [V.μ.WeaklyRegular]
    (hL : ∀ v w, HasDerivWithinAt (fun r => H.S r v) w (Ici 0) 0 → H.L v = w)
    {D : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)} {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ r > 0, HasDerivAt H.S (D r) r) (hD : ∀ r > 0, ‖D r‖ ≤ K/r)
    {T k : ℝ} (hT : 0 < T) (hk : 0 < k) {w : (Ω → ℝ) × ℝ} (hw : w ∈ seeds V T) :
    ∃ u, SolutionOn H T k w u""",
"exact PlacementProofs.has_solution hL hK hd hD hT hk hw"),
("Section 4", "With fixed heat, time, rates, profile and contrast, any two solutions agree at every time in the closed observation interval.",
"""solution_unique {T k : ℝ} (hk : 0 < k) {w} (hw : w ∈ seeds V T)
    {u v : Fields Ω} (hu : SolutionOn H T k w u) (hv : SolutionOn H T k w v) :
    EqOn u.a v.a (Icc 0 T) ∧ EqOn u.b v.b (Icc 0 T) ∧ EqOn u.c v.c (Icc 0 T)""",
"exact PlacementProofs.solution_unique hk hw hu hv"),
("Section 4", "For each sequence of positive observation times tending to infinity and every sequence of positive catalyst rates, the analytic heat assumptions give solutions for all admissible inputs.",
"""admissible_trials [NormalSpace Ω] [V.μ.WeaklyRegular]
    (hL : ∀ v w, HasDerivWithinAt (fun r => H.S r v) w (Ici 0) 0 → H.L v = w)
    {D : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)} {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ r > 0, HasDerivAt H.S (D r) r) (hD : ∀ r > 0, ‖D r‖ ≤ K/r)
    {T k : ℕ → ℝ} (ht : ∀ i, 0 < T i) (hk : ∀ i, 0 < k i) (hg : Tendsto T atTop atTop) :
    ∃ p : Trials H, p.T = T ∧ p.k = k""",
"exact PlacementProofs.has_trials hL hK hd hD ht hk hg"),
("Section 4", "On the unit interval with normalized Lebesgue measure, first cosine and contrast cap at most 1/√2, a reflecting heat flow acts on mode n with decay rate n squared. This construction supplies solutions for every permitted schedule, including the largest allowed contrast.",
"""interval_model {x y ν δ : ℝ} (hx : 0 < x) (hy : x ≤ y) (hν : 0 < ν)
    (hδ : 0 < δ) (hcap : δ ≤ 1/√2) :
    ∃ V : Vessel unitInterval, V.μ = volume ∧
      (∀ z, V.ψ z = √2 * cos (π*z.val)) ∧ V.x = x ∧ V.y = y ∧ V.ν = ν ∧ V.δ₀ = δ ∧
      ∃ H : Heat V, (∀ t ≥ 0, ∀ n : ℕ, ∀ v : C(unitInterval,ℝ),
        (∀ z, v z = cos ((n:ℝ)*π*z.val)) → H.S t v = exp (-((n:ℝ)^2)*t) • v) ∧
        ∀ T k : ℕ → ℝ, (∀ i, 0 < T i) → (∀ i, 0 < k i) → Tendsto T atTop atTop →
          ∃ b : Trials H, b.T = T ∧ b.k = k""",
"exact PlacementProofs.IntervalBasis.interval_trials hx hy hν hδ hcap"),
("Section 8.1", "For an axis rate ratio r ≥ 1 and contrast cap at most 1/√2, the product cosine modes decay at rates n² + rm². The reflecting rectangle supports all admissible schedules.",
"""rectangle_model {x y ν δ r : ℝ} (hx : 0 < x) (hy : x ≤ y) (hν : 0 < ν)
    (hδ : 0 < δ) (hcap : δ ≤ 1/√2) (hr : 1 ≤ r) :
    ∃ V : Vessel (unitInterval × unitInterval), V.μ = volume.prod volume ∧
      (∀ z, V.ψ z = √2 * cos (π*z.1.val)) ∧ V.x = x ∧ V.y = y ∧ V.ν = ν ∧ V.δ₀ = δ ∧
      ∃ H : Heat V, (∀ t ≥ 0, ∀ n m : ℕ, ∀ v : C(unitInterval × unitInterval,ℝ),
        (∀ z, v z = cos ((n:ℝ)*π*z.1.val)*cos ((m:ℝ)*π*z.2.val)) →
        H.S t v = exp (-((n:ℝ)^2+r*(m:ℝ)^2)*t) • v) ∧
        ∀ T k : ℕ → ℝ, (∀ i, 0 < T i) → (∀ i, 0 < k i) → Tendsto T atTop atTop →
          ∃ b : Trials H, b.T = T ∧ b.k = k""",
"exact PlacementProofs.IntervalBasis.rectangle_model hx hy hν hδ hcap hr"),
("Section 8", "At x = ν a finite offset from W(T) gives a nonzero limiting worst error proportional to the square of the peak amplitude.",
"""critical_error_result {W : ℝ → ℝ} (hW : ∀ t > 0, 0 < W t ∧ W t * exp (W t) = t)
    {f : ℝ → ℝ × ℝ} (hf : Reference V.ν (V.y-V.x) f)
    {p q : ℝ → ℝ} (h : Backward V.ν (V.y-V.x) p q)
    (hΔ : V.x = V.ν) {s : ℝ}
    (hs : Tendsto (fun i => b.k i*b.T i-W (b.T i)) atTop (𝓝 s)) :
    Tendsto (CatalystPlacement.error b (f 0).1) atTop
      (𝓝 (kernel V.ν V.x 0 p q * ‖V.ψ‖ ^ 2 * exp (-s)))""",
"exact PlacementProofs.critical_error_result b hW hf h hΔ hs"),
("Section 8", "For x > ν a finite offset from the linear threshold gives a worst error proportional to the exponential of the negative offset.",
"""supercritical_error_result {f : ℝ → ℝ × ℝ} (hf : Reference V.ν (V.y-V.x) f)
    {p q : ℝ → ℝ} (h : Backward V.ν (V.y-V.x) p q)
    (hΔ : V.ν < V.x) {s : ℝ}
    (hs : Tendsto (fun i => b.k i*b.T i-(V.x-V.ν)*b.T i) atTop (𝓝 s)) :
    Tendsto (CatalystPlacement.error b (f 0).1) atTop
      (𝓝 (kernel V.ν V.x (V.x-V.ν) p q * ‖V.ψ‖ ^ 2 * (exp (-s)/(2*(V.x-V.ν)))))""",
"exact PlacementProofs.supercritical_error_result b hf h hΔ hs"),
("Section 8.1", "For x ≥ ν and kT tending to infinity, the return onto any first mode is given by the product of the two seed projections times the kernel and scale, up to an error small relative to one plus the scale, uniformly for k ≤ x − ν/2.",
"""tied_result {ζ : C(Ω,ℝ)} {p q : ℝ → ℝ} (eig : ∀ t ≥ 0, H.S t ζ = exp (-t) • ζ) {f : ℝ → ℝ × ℝ}
    (hf : Reference V.ν (V.y-V.x) f) (h : Backward V.ν (V.y-V.x) p q)
    (hν : V.ν ≤ V.x) (hm : Tendsto (fun i => b.k i * b.T i) atTop atTop)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ w ∈ seeds V (b.T i), b.k i ≤ V.x-V.ν+V.ν/2 →
      |exp (V.x*b.T i) * (∫ z, (b.u i w).a (b.T i) z * ζ z ∂V.μ) -
        (f 0).1 * (∫ z, V.ψ z * ζ z ∂V.μ) -
        kernel V.ν V.x (b.k i) p q *
          ((∫ z, w.1 z * ζ z ∂V.μ) * (∫ z, w.1 z * V.ψ z ∂V.μ)) *
          scale (V.x-V.ν) (b.T i) (b.k i)| ≤ ε * (1+scale (V.x-V.ν) (b.T i) (b.k i))""",
"exact PlacementProofs.tied_result b eig hf h hν hm he"),
("Section 8.1", "For x ≥ ν, diverging kT and k eventually at most x − ν/2, orthogonal first modes have zero direct signal. The leading response uses the seed projections onto both modes.",
"""tied_off_diagonal {ζ : C(Ω,ℝ)} {p q : ℝ → ℝ} (eig : ∀ t ≥ 0, H.S t ζ = exp (-t) • ζ)
    (ho : (∫ z, V.ψ z * ζ z ∂V.μ) = 0) (h : Backward V.ν (V.y-V.x) p q)
    (hν : V.ν ≤ V.x) (hm : Tendsto (fun i => b.k i * b.T i) atTop atTop)
    (w : ℕ → (Ω → ℝ) × ℝ) (hw : ∀ᶠ i in atTop, w i ∈ seeds V (b.T i))
    (hcut : ∀ᶠ i in atTop, b.k i ≤ V.x-V.ν+V.ν/2) :
    Tendsto (fun i => (exp (V.x*b.T i) * (∫ z, (b.u i (w i)).a (b.T i) z * ζ z ∂V.μ) -
        kernel V.ν V.x (b.k i) p q *
          ((∫ z, (w i).1 z * ζ z ∂V.μ) * (∫ z, (w i).1 z * V.ψ z ∂V.μ)) *
          scale (V.x-V.ν) (b.T i) (b.k i)) /
          (1+scale (V.x-V.ν) (b.T i) (b.k i))) atTop (𝓝 0)""",
"exact PlacementProofs.tied_off_diagonal b eig ho h hν hm w hw hcut"),
("Section 9", "When A > C and γ and L are positive, the fixed-diffusion inequality on an interval holds exactly for L > π√((A − C)/γ).",
"""interval_threshold {A C γ L : ℝ} (hL : 0 < L) (hγ : 0 < γ) (hAC : C < A) :
    π^2/L^2*(A-C) < γ ↔ π*√((A-C)/γ) < L""",
"exact PlacementProofs.interval_threshold hL hγ hAC"),
("Section 9", "With positive growth and catalyst diffusion at least as fast as the substrate, every nonnegative eigenvalue satisfies the strict inequality.",
"""no_length_restriction {A C γ μ : ℝ} (hγ : 0 < γ) (hm : 0 ≤ μ)
    (hAC : A ≤ C) : μ*(A-C) < γ""",
"exact PlacementProofs.no_length_restriction hγ hm hAC"),
("Section 9", "If a common interval bounds the signed margin, a negative upper endpoint ensures strict negativity throughout the parameter set. A nonnegative lower endpoint rules it out throughout. Apply this test to μ(A − C) − γ under the fixed-diffusion hypotheses.",
"""uncertainty_test {X : Type*} {D : Set X} {margin : X → ℝ} {l u : ℝ}
    (hb : ∀ x ∈ D, margin x ∈ Icc l u) :
    (u < 0 → ∀ x ∈ D, margin x < 0) ∧
    (0 ≤ l → ∀ x ∈ D, ¬ margin x < 0)""",
"exact PlacementProofs.uncertainty_test hb"),
("Section 9", "Two closed intervals of equal radius are disjoint exactly when their centers differ by more than twice that radius.",
"""error_bars (a b σ : ℝ) :
    Disjoint (Icc (a-σ) (a+σ)) (Icc (b-σ) (b+σ)) ↔ 2*σ < |a-b|""",
"exact PlacementProofs.error_bars a b σ"),
("Section 8.1", "For unit-mass profiles bounded between zero and 1/ε on the unit interval, 0 < ε ≤ 1, the endpoint layers attain the positive and negative extremes of the cosine projection. Both extremes are zero at ε = 1.",
"""interval_layers {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    let allowed := fun f : ℝ → ℝ => IntervalIntegrable f volume 0 1 ∧
      (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x ∧ f x ≤ ε⁻¹) ∧ (∫ x in (0:ℝ)..1, f x) = 1
    let coef := fun f : ℝ → ℝ => ∫ x in (0:ℝ)..1, f x * (√2*cos (π*x))
    let layer := {x : ℝ | x ≤ ε}.indicator (fun _ => ε⁻¹)
    let bound := √2*sin (π*ε)/(π*ε)
    (∀ f, allowed f → |coef f| ≤ bound) ∧ (allowed layer ∧ coef layer = bound) ∧
      (allowed (fun x => layer (1-x)) ∧ coef (fun x => layer (1-x)) = -bound)""",
"exact PlacementProofs.interval_layers he he'"),
("Section 8.1", "On the unit square take 0 < δ ≤ 1/√2, x ≥ ν, kT tending to infinity, k eventually at most x − ν/2 and equal bias 0 < a < 1/(2√2) on both axes. The vertical reading from horizontal input has a cross-mode term. Its leading term is the positive kernel times the squared bias and return scale, with error small relative to one plus that scale.",
"""square_reading {x y ν δ a : ℝ}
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
        (1+scale (x-ν) (T i) (k i))) atTop (𝓝 0)""",
"exact PlacementProofs.square_reading hx hy hν hfast hδ hcap ha ha' ht hk hg hm hcut"),
("Section 9.1", "A midpoint grid with 3N+1 points integrates the product of three retained cosines and a test cosine exactly.",
"""midpoint_rule {N i j k l : ℕ}
    (hi : i ≤ N) (hj : j ≤ N) (hk : k ≤ N) (hl : l ≤ N) :
    let m := 3*N+1
    let u := fun (a : ℕ) (x : ℝ) => cos ((a:ℝ)*π*x)
    let g := fun x => u i x*(u j x*(u k x*u l x))
    (∑ r ∈ Finset.range m, g ((2*(r:ℝ)+1)/(2*m))) = m * ∫ x in (0:ℝ)..1, g x""",
"exact PlacementProofs.midpoint_rule hi hj hk hl"),
("Appendix A", "For ν > 0, d > 0 and (1 − ρ)² = dρ, the value of the uniform reference is given by the Gauss hypergeometric function.",
"""unequal_reference {ν d ρ : ℝ} {f : ℝ → ℝ × ℝ}
    (hν : 0 < ν) (hd : 0 < d) (hr : (1-ρ)^2 = d*ρ) (hf : Reference ν d f) :
    (f 0).1 = (2:ℝ)^(-((1+ρ)/ν)) *
      ordinaryHypergeometric (-((1-ρ)/ν)) (-((1-ρ)/ν)) (d/ν) ((1:ℝ)/2)""",
"exact PlacementProofs.unequal_reference hν hd hr hf"),
("Appendix A", "For positive growth and equal substrate diffusion rates the uniform reference at activation has an elementary expression.",
"""equal_reference_value {ν : ℝ} {f : ℝ → ℝ × ℝ}
    (hν : 0 < ν) (hf : Reference ν 0 f) :
    (f 0).1 = exp (-2*(log 2/ν))*(1+log 2/ν)""",
"exact PlacementProofs.equal_reference_value hν hf"),
("Appendix A", "At equal substrate rates and the linear threshold the return coefficient has a closed form for every positive growth rate. A positive catalyst rate at this threshold requires x > ν. At x = ν the formula evaluates the kernel at k = 0.",
"""equal_return {ν : ℝ} {p q : ℝ → ℝ}
    (hν : 0 < ν) (h : Backward ν 0 p q) (x : ℝ) :
    kernel ν x (x-ν) p q =
      4*(log 2/ν)*exp (-2*(log 2/ν))*((log 2-1/2)/ν)""",
"exact PlacementProofs.equal_return hν h x"),
("Section 10", "Under the analytic heat assumptions, each fixed trial extends to all positive times. For each index held fixed, all three physical concentrations converge uniformly in space to one. The time needed may depend on the seed.",
"""equilibrium_limit [NormalSpace Ω] [V.μ.WeaklyRegular]
    (w : ℕ → (Ω → ℝ) × ℝ)
    (hL : ∀ v w, HasDerivWithinAt (fun r => H.S r v) w (Ici 0) 0 → H.L v = w)
    {D : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)} {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ r > 0, HasDerivAt H.S (D r) r) (hD : ∀ r > 0, ‖D r‖ ≤ K/r)
    (hw : ∀ i, w i ∈ seeds V (b.T i)) :
    ∃ u, Extends b w u ∧ ∀ i,
      Tendsto (fun t => 1+(w i).2 • (u i).a t) atTop (𝓝 1) ∧
      Tendsto (fun t => 1+(w i).2 • (u i).b t) atTop (𝓝 1) ∧
      Tendsto (u i).c atTop (𝓝 1)""",
"exact PlacementProofs.equilibrium_limit b w hL hK hd hD hw"),
("Section 8.2", "Under the analytic heat assumptions, when kT tends to infinity the first crossing of a fixed fraction 0 < θ < 1 by either the minimum or the average eventually exists and has the stated logarithmic shift. The catalyst converges uniformly in space to that fraction at the crossing.",
"""first_crossings [NormalSpace Ω] [V.μ.WeaklyRegular]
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
      TendstoUniformly (fun i => ⇑((u i).c (τ i))) (fun _ => θ) atTop""",
"exact PlacementProofs.first_crossings b w hL hK hd hD hw hm hθ"),
("Section 9", "At fixed k below x − ν and nonzero limiting overlap, the absolute coefficient has the stated asymptotic equivalent while the normalized excess diverges.",
"""physical_asymptotic {k l : ℝ} (hk : ∀ i, b.k i = k) (hfast : V.ν+k < V.x)
    {w : ℕ → (Ω → ℝ) × ℝ} (hw : ∀ᶠ i in atTop, w i ∈ seeds V (b.T i))
    (hf : Tendsto (fun i => ∫ z, (w i).1 z * V.ψ z ∂V.μ) atTop (𝓝 l)) (hl : l ≠ 0)
    {p q : ℝ → ℝ} (h : Backward V.ν (V.y-V.x) p q)
    {f : ℝ → ℝ × ℝ} (href : Reference V.ν (V.y-V.x) f) :
    Tendsto (fun i => ((w i).2 * ∫ z, (b.u i (w i)).a (b.T i) z * V.ψ z ∂V.μ) /
      ((w i).2 * kernel V.ν V.x k p q * (∫ z, (w i).1 z * V.ψ z ∂V.μ)^2 /
        (V.x-V.ν+k) * (exp (-(V.ν*b.T i)) ^ (1+k/V.ν)))) atTop (𝓝 1) ∧
    Tendsto (fun i => output b i (w i) - (f 0).1) atTop atTop""",
"exact PlacementProofs.physical_asymptotic b hk hfast hw hf hl h href"),
("Section 4", "On a compact metric vessel, a spatially continuous, positive, symmetric, mass-preserving kernel with the composition law, local Gaussian estimate, volume bounds and spectral normalization gives a heat flow, a time derivative estimate and solutions for every permitted schedule. No time derivative is assumed.",
"""spatial_kernel {X : Type*} [MetricSpace X] [CompactSpace X]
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
        ∃ p : Trials H, p.T = T ∧ p.k = k""",
"exact PlacementProofs.spatial_kernel W G hu hn hA ha hB hs hr lo hi hg hp hm hy hc hf he"),
("Sections 9.1 and 10", "For growth one and substrate rates two and four, the return coefficient at catalyst rate one and the uniform reference have the stated decimal enclosures. Adding one eighth of the coefficient gives the limiting biased reading at zero shift for overlap one half. These bounds use the differential equations alone.",
"""calibration {f : ℝ → ℝ × ℝ} (hf : Reference 1 2 f)
    {p q : ℝ → ℝ} (b : Backward 1 2 p q) :
    |kernel 1 2 1 p q - 0.1168934794| < 5e-11 ∧
    |(f 0).1 - 0.471241216543| < 5e-13 ∧
    |(f 0).1 + kernel 1 2 1 p q / 8 - 0.485853| < 5e-7 ∧
    |(f 0).1 + kernel 1 2 1 p q / 8 - 0.485852901471| < 5e-13""",
"exact PlacementProofs.Certificate.calibration hf b"),
]

def write(name, data):
    (ROOT / name).write_text(data.rstrip()+"\n", encoding="utf-8", newline="\n")

def definitions():
    # Compile the full model in the same environment and order on both sides.
    src = (ROOT / "Placement" / "Defs.lean").read_text(encoding="utf-8")
    return src[src.index("namespace CatalystPlacement"):].rstrip()+"\n\n"

def render(solution):
    out = (ROOT / "Placement" / "Defs.lean").read_text(encoding="utf-8").split("\n\n")[0] + "\n"
    if solution:
        out += "public import Placement\n"
    out += "\n"+DOC+"\n"+OPEN.split("namespace")[0]
    if not solution:
        out += definitions()
    out += "namespace CatalystPlacement\n\n"+VARS+"\n"
    for section, account, statement, proof in STATEMENTS:
        out += f"/-- **{section}.** {account} -/\ntheorem {statement} := by\n  "
        out += (proof if solution else "sorry")+"\n\n"
    return out+CLOSE

def generate():
    write("Placement.lean", "module\n"+"".join("public import Placement."+p.stem+"\n" for p in sorted((ROOT/"Placement").glob("*.lean"))))
    write("Challenge.lean", render(False))
    write("Solution.lean", render(True))
    write("comparator.json", json.dumps(dict(challenge_module="Challenge",solution_module="Solution",
        theorem_names=[NS+"."+s.split()[0] for _,_,s,_ in STATEMENTS],
        permitted_axioms=["propext","Quot.sound","Classical.choice"]), indent=2))
    metadata()


def metadata():
    data = f"""# yaml-language-server: $schema=https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json
version: "v0.4"
project:
  name: "{TITLE}"
  description: >-
    In the two-substrate cycle studied in Mislan’s work on global attraction
    and uniform relaxation, when does the substrate contrast at activation
    forget where the catalyst started? We measure the first spatial harmonic
    relative to free diffusion. On a connected vessel with the stated Neumann
    heat properties, we characterize convergence to the uniform-seed reference
    as activation time T tends to infinity, uniformly over admissible placements
    and positive contrasts up to a fixed bound. Let x be the slower substrate
    diffusion rate, ν the catalyst growth rate and k the catalyst diffusion
    rate, which may vary with T. The necessary and sufficient condition is that
    kT tends to infinity if x < ν, kT − W(T) tends to infinity if x = ν, and
    kT − (x − ν)T tends to infinity if x > ν. Here W(T) exp(W(T)) = T.
    With diverging total mixing, the return term in the slow-mixing regime
    depends on the squared seed projection. We quantify the transition,
    cross-mode response on a square, and the difference between relative and
    absolute signals. Each fixed trial still converges to equilibrium under
    the analytic heat assumptions. We construct interval and rectangle models
    and derive solution families from spatial kernel estimates. General
    smooth domains require classical heat theory. The limiting calibration
    is proved analytically. Finite simulations supply numerical evidence.
  authors: ["Michael Mislan"]
  responsible_maintainers: ["Michael Mislan"]
  license: "Apache-2.0"
classification:
  arxiv: ["math.AP", "math.DS", "q-bio.MN"]
  msc2020: ["35K57", "35B40", "92C45"]
sources:
  - title: "{TITLE}"
    authors: ["Michael Mislan"]
    type: paper
    relationship: formalizes
    location: "December 2026 manuscript, Sections 2 through 10 and Appendix A"
  - title: "Global attraction and uniform relaxation in complex-balanced reaction–diffusion systems"
    authors: ["Michael Mislan"]
    type: paper
    relationship: background
    location: "Hexagon 2612.04137v1, PALOMAR-2026-12-19-000263 version 1"
  - title: "A boundary barrier for conservative complex-balanced reaction–diffusion systems"
    authors: ["Michael Mislan"]
    type: paper
    relationship: background
    location: "Hexagon 2612.01565v1, PALOMAR-2026-12-15-000032 version 1"
related_formalizations:
  - id: "https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000263&version=1"
    relationship: other
    note: "The uniform relaxation result gives context for long-time attraction. Its declarations are not imported."
  - id: "https://palomar-registry.org/entry?id=PALOMAR-2026-12-15-000032&version=1"
    relationship: other
    note: "The earlier boundary barrier supplies context. Its declarations are not imported."
status:
  scope: >-
    The comparison covers the reference, backward evolution, positive return,
    clock, initial slope, bounds, signed mean, expansion, sharp criterion,
    finite offsets, interval layers, tied modes, square example, physical
    conversion, absolute asymptotics, error intervals, midpoint quadrature,
    spatial kernel estimates, first crossing times, fixed-seed attraction,
    appendix formulas and rigorous decimal enclosures for the limiting
    readings. It proves existence and uniqueness under explicit
    heat hypotheses and constructs interval and rectangle instances.
  sorry_count: 0
  sorry_in_definitions: 0
  axioms: []
automation:
  methods:
    - method: agent
      models: ["Gemini Neon", "GPT Astra 6.3", "GPT-6"]
      framework: "Codex"
      tool_setup: "Gemini Neon and GPT Astra 6.3 were the main AI tools. The author directed the work. Additional assistance included GPT-6 in Codex and parallel agents."
      cost:
        wall_time: "not tracked"
        spend_usd: "subscription-based"
        hardware: "local machine"
  spend_usd: "subscription-based"
  notes: "AI assistance included proof development, manuscript editing and verification scripts."
fidelity:
  divergences: >-
    The Lean statements quantify over sequences and solutions on a compact
    probability space with the heat properties specified in Heat.
    The abstract existence result assumes a heat derivative bound and
    generator compatibility. The spatial kernel theorem derives both. The Neumann heat
    kernel on general smooth domains remains an analytic input. Finite
    products beyond rectangles and the shifts in the contrast at first passage are proved in
    the supporting library. The enclosures for the two limiting readings
    are proved from the differential equations. Checks on finite simulations
    use archived values as inputs and do not certify solver accuracy.
review:
  status: "self-assessed"
  notes: "The analytic assumptions are explicit. No independent review is claimed."
alignment:
  namespace: "{NS}"
  statements:
"""
    for section, account, statement, _ in STATEMENTS:
        data += f'    - source: "Paper, {section}"\n      lean: "{NS}.{statement.split()[0]}"\n'
        data += '      module: "Solution"\n      status: "proved"\n      note: '+json.dumps(account,ensure_ascii=False)+'\n'
    write("formalization.yaml",data)

if __name__ == "__main__":
    generate()

