# Sharp mixing thresholds for catalyst placement memory in reaction–diffusion systems

A catalyst may have almost uniform concentration by the time it activates a reaction. Can the substrate still reveal where the catalyst started? Diffusion preserves a spatial mean. The catalyst first changes that mean and later converts part of the change back into a spatial contrast.

This repository studies two substrates in a vessel with reflecting boundaries. We measure the first harmonic of substrate A at activation and divide by the amplitude it would have under free diffusion. We ask when every admissible seed gives the same limiting reading, uniformly over positive initial contrasts up to a fixed bound.

## The threshold

Write x for the slower substrate diffusion rate, ν for catalyst growth, k for the catalyst diffusion rate and T for activation time. All rates use the same clock. The catalyst rate may vary between trials. Under the analytic hypotheses below, the largest error tends to zero exactly when the expression in the second column tends to positive infinity.

| Regime | Required divergence |
| --- | --- |
| x < ν | kT |
| x = ν | kT − W(T) |
| x > ν | kT − (x − ν)T |

Here W(T) is the positive solution of w exp(w) = T. At fixed diffusivities the criterion is μ₁(D_A − D_C) < γ. Equality fails. The leading correction in the return regime involves the square of the seed projection. The mean has a signed leading term. With fixed k below x − ν, a convergent seed projection gives a vanishing absolute coefficient even when the relative effect is large.

## Scope of the Lean statements

Read [Challenge.lean](Challenge.lean) for the model and the statements, [Solution.lean](Solution.lean) for the proof references and [formalization.yaml](formalization.yaml) for the per-statement accounts. The generator copies the model from [Defs](Placement/Defs.lean) into the Challenge. Both sides compile the definitions in the same order with the same Mathlib imports. [Values](Placement/Values.lean) and [Paths](Placement/Paths.lean) preserve the original import paths.

The rates in the paper are κ_A = x, κ_B = y and κ_C = k. We require 0 < x ≤ y, ν > 0 and k > 0 in each trial. The centered unit mode ψ and its maximum permitted contrast are fixed. The profile f may change with T. It has unit mass, lies between zero and exp(νT) almost everywhere and represents the initial catalyst exp(−νT)f. The deviations stored in the fields are divided by the positive initial contrast δ. Multiplying the projection of the first deviation by exp(xT) therefore gives the relative reading. To recover the physical coefficient multiply by δ exp(−xT) and the concentration unit.

The vessel has normalized volume with full support. The converse uses connectedness. Heat preserves constants and mass and is positive and symmetric. We specify its first mode, the normalization of the other eigenvalues, a continuous semigroup and its smoothing action on integrable data. The library derives completeness and the quantitative gap estimate. The proof does not assume that the catalyst is nearly flat.

A trial solves the equations at positive times with an L¹ catalyst trace. The unused continuous catalyst field at zero is fixed to zero. On a normal space with weakly regular volume the library constructs trials when the generator agrees with the derivative at zero and the operator derivative has norm at most K/t for t > 0. Uniqueness holds on each closed observation interval.

The comparison constructs reflecting interval and rectangle models in cosine coordinates. The square example and both first-crossing times are compared. The supporting library constructs finite products and proves the contrast expansion at the moving crossing. For general smooth domains we use a continuous spatial Neumann kernel with positivity, symmetry, mass, composition, spectral normalization, local volume bounds and a Gaussian upper bound. The theorem `spatial_kernel` derives time differentiability, the derivative bound and existence of trials from those inputs. Constructing that kernel from the geometry of an arbitrary smooth domain remains outside the proof. For a single admissible seed the three concentrations tend uniformly to one. The time needed for this convergence depends on the seed. The earlier papers supply background. Floating-point solver accuracy is outside the proof. The compared declarations are exactly those listed in [comparator.json](comparator.json).

| Where to look | Mathematical content |
| --- | --- |
| [Link](Placement/Link.lean), [Protocol](Placement/Protocol.lean) | Passage from the three equations and seed traces to the observations |
| [HeatSpectrum](Placement/HeatSpectrum.lean), [Invariant](Placement/Invariant.lean), [Continuation](Placement/Continuation.lean) | Completeness of modes, catalyst range and finite-time substrate bounds |
| [Window](Placement/Window.lean), [Family](Placement/Family.lean) | Mean, readout and uniformity over changing seeds |
| [SlowFamily](Placement/SlowFamily.lean), [FastFamily](Placement/FastFamily.lean), [Sharp](Placement/Sharp.lean) | Obstructions to forgetting and the sharp criterion |
| [Wellposed](Placement/Wellposed.lean), [PublicUnique](Placement/PublicUnique.lean) | Construction and uniqueness with rough catalyst data |
| [IntervalTrial](Placement/IntervalTrial.lean), [Rectangle](Placement/Rectangle.lean), [Boxes](Placement/Boxes.lean) | Cosine heat flows and finite products |
| [Geometry](Placement/Geometry.lean), [Extrema](Placement/Extrema.lean), [PublicWindow](Placement/PublicWindow.lean) | Extremal layers and both finite-offset limits |
| [Tied](Placement/Tied.lean), [SquareTrial](Placement/SquareTrial.lean), [AfterThreshold](Placement/AfterThreshold.lean) | Cross-axis response and first crossings |
| [Detection](Placement/Detection.lean), [SeriesReference](Placement/SeriesReference.lean), [EqualRates](Placement/EqualRates.lean) | Physical units, midpoint integration and both appendix formulas |
| [SpatialKernel](Placement/SpatialKernel.lean), [KernelTrials](Placement/KernelTrials.lean) | Heat and solutions from spatial kernel estimates |
| [Saturation](Placement/Saturation.lean), [Attraction](Placement/Attraction.lean), [LongRun](Placement/LongRun.lean) | Fixed-seed attraction, first crossing times and absolute asymptotics |
| [ReportedValues](Placement/ReportedValues.lean), [Digits](Placement/Digits.lean) | Arithmetic on archived decimals and independent bounds on W(128) and the logarithmic constant |
| [Calibration](Placement/Calibration.lean), [CalibrationCheck](Placement/CalibrationCheck.lean), [CertifiedIntegral](Placement/CertifiedIntegral.lean) | Independent bounds for the return integral and limiting readings |
| [Claims](Placement/Claims.lean), [Consequences](Placement/Consequences.lean) | Proofs of the public comparison statements |

## Checking the plotted limit

For x = 2, y = 4, ν = k = 1 and seed overlap ±1/2, the limiting reading is Φ₀ + K(1)/8. The theorem `calibration` proves that this lies within 5 × 10⁻¹³ of 0.485852901471. Its only premises are the equations for the uniform reference and the backward row. Both have existence proofs.

[CalibrationData](Placement/CalibrationData.lean) supplies two lists of integer coefficients. Lean evaluates the coefficient error, including the first omitted term, by kernel reduction. A general derivative estimate for the resulting polynomials bounds the error by an integrable exponential. This checks the limit independently of the finite-time simulations.

## Reproduction

Use the pinned Lean 4.35.0 toolchain and the checked-in Lake manifest. From the package root run the following commands.

```sh
python scripts/generate_challenge.py
lake exe cache get
lake build Placement Solution
lake build Challenge
python scripts/check_palomar_surface.py
```

The statement-only Challenge intentionally uses one placeholder per comparison. The solution and library treat warnings as errors. The comparator allows only propositional extensionality, classical choice and quotient soundness. The generator writes both comparison files and the metadata. The checker compares the theorem statements, checks the copied definitions, scans the sources and audits the solution axioms.

## Background

The [boundary barrier](https://hexagonmath.org/2612.01565v1) and its [formalization](https://palomar-registry.org/entry?id=PALOMAR-2026-12-15-000032&version=1) concern conservative systems. The [uniform relaxation paper](https://hexagonmath.org/2612.04137v1) and its [formalization](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000263&version=1) give context for long-time attraction. Here the observation time moves with the initial seed mass.

## Authorship and AI use

The author directed the work. Gemini Neon and GPT Astra 6.3 were the main AI tools. AI assistance covered the mathematical development, numerical experiments, Lean proofs, manuscript and package preparation. GPT-6 in Codex and parallel agents also contributed. The formal statements have been checked locally. No independent editorial review or registry approval is claimed.

The code is released under the [Apache License 2.0](LICENSE).

