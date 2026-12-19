module
public import Placement.Residual
public import Placement.Deposit

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {C M ν x y T k δ a₀ : ℝ} {L : C(Ω,ℝ) → C(Ω,ℝ)}
  {P : ℝ → C(Ω,ℝ) → C(Ω,ℝ)} {ψ : C(Ω,ℝ)} {a b c : ℝ → C(Ω,ℝ)}
  {H : ℝ → Ω → ℝ} {m z : ℝ → ℝ}

def freeField (x : ℝ) (ψ : C(Ω,ℝ)) (t : ℝ) := exp (-(x*t)) • ψ

theorem scaled_injection (x k ν T t z : ℝ) :
    exp (-(x*t))*z =
      exp (-(ν*T)) * exp (-((x-ν+k)*t)) * (scaleMode ν T k t*z) := by
  unfold scaleMode
  rw [← mul_assoc, ← exp_add, ← mul_div_assoc, ← exp_add, ← exp_sub]
  ring_nf

theorem Experiment.meanRates (h : Experiment μ n C M ν x y T k δ a₀ L P ψ a b c H m z)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    let u := fun r => average μ (a r)
    let v := fun r => average μ (b r)
    let E := exp (-(ν*T)) * exp (-((x-ν+k)*t)) * (scaleMode ν T k t*z t)
    HasDerivAt u (-m t*(u t+v t)-E + errorA μ δ (a t) (b t) (c t) (freeField x ψ t)) t ∧
    HasDerivAt v (m t*(u t-3*v t)+E + errorB μ δ (a t) (b t) (c t) (freeField x ψ t)) t := by
  intro u v E
  have ha := test_deriv μ 1 (h.eqn t ht).first.differentiableAt.hasDerivAt
  have hb := test_deriv μ 1 (h.eqn t ht).second.differentiableAt.hasDerivAt
  obtain ⟨ea,eb⟩ := mean_equations _ (h.meanTest ht) ψ (exp (-(x*t)))
  have hi : moment μ 1 (c t*ψ) = z t := by rw [h.mode t ht]; simp [moment]
  rw [ea,hi,← h.mean t ht,scaled_injection x k ν T] at ha
  rw [eb,hi,← h.mean t ht,scaled_injection x k ν T] at hb
  exact ⟨ha,hb⟩

/-- Both coordinates of the deposited mean share the same difference
equation. The injection has opposite signs in the two coordinates. -/
theorem Experiment.forcedDeposit (h : Experiment μ n C M ν x y T k δ a₀ L P ψ a b c H m z)
    (hψ : moment μ ψ 1 = 0) (ht : 0 ≤ T)
    (ha : ContinuousOn a (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (he : ContinuousOn (fun t => errorA μ δ (a t) (b t) (c t) (freeField x ψ t)) (Icc 0 T))
    (hf : ContinuousOn (fun t => errorB μ δ (a t) (b t) (c t) (freeField x ψ t)) (Icc 0 T)) :
    let u := fun t => average μ (a t)
    let v := fun t => average μ (b t)
    let e := fun t => errorA μ δ (a t) (b t) (c t) (freeField x ψ t)
    let f := fun t => errorB μ δ (a t) (b t) (c t) (freeField x ψ t)
    let W := fun t => ∫ r in (0:ℝ)..t, m r
    let Z := fun t => scaleMode ν T k t * z t
    ForcedDeposit u (u-v) W Z e (e-f) m (-1) ν (x-ν+k) T ∧
    ForcedDeposit v (u-v) W Z f (e-f) m 1 ν (x-ν+k) T := by
  intro u v e f W Z
  have hu : ContinuousOn u (Icc 0 T) := (testCLM μ 1).continuous.comp_continuousOn ha
  have hv : ContinuousOn v (Icc 0 T) := (testCLM μ 1).continuous.comp_continuousOn hb
  have u0 : u 0 = 0 := by
    rw [show u 0 = moment μ 1 (a 0) from rfl,h.traceA]
    simpa [moment] using hψ
  have v0 : v 0 = 0 := by simp [v,average,h.traceB]
  have hw := intervalIntegral.continuousOn_primitive_interval'
    (h.meanCont.intervalIntegrable_of_Icc (μ := volume) ht) left_mem_uIcc
  rw [uIcc_of_le ht] at hw
  have hz : ContinuousOn Z (Icc 0 T) :=
    (continuous_iff_continuousAt.mpr (fun t => (scaleMode_deriv ν T k t).continuousAt)).continuousOn.mul h.modeCont
  have hd : ∀ r ∈ Ioo 0 T, HasDerivAt W (m r) r := by
    intro r hr
    have hmm := h.meanCont.mono Ioo_subset_Icc_self
    exact intervalIntegral.integral_hasDerivAt_right
      ((h.meanCont.mono (Icc_subset_Icc le_rfl hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
      (hmm.stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hmm.continuousAt (isOpen_Ioo.mem_nhds hr))
  have diff : ∀ r ∈ Ioo 0 T, HasDerivAt (u-v) (-2*m r*(u-v) r -
      2*(exp (-(ν*T))*exp (-((x-ν+k)*r))*Z r) + (e-f) r) r := by
    intro r hr
    obtain ⟨p,q⟩ := h.meanRates hr
    convert p.sub q using 1
    simp only [Pi.sub_apply,u,v,e,f,Z]
    ring
  refine ⟨⟨by simp [u0,v0],hu,hu.sub hv,hw,hz,he,he.sub hf,hd,?_,diff⟩,
    ⟨by simp [u0,v0],hv,hu.sub hv,hw,hz,hf,he.sub hf,hd,?_,diff⟩⟩
  · intro r hr
    convert (h.meanRates hr).1 using 1
    simp only [Pi.sub_apply,u,v,e,Z]
    ring
  · intro r hr
    convert (h.meanRates hr).2 using 1
    simp only [Pi.sub_apply,u,v,f,Z]
    ring

end PlacementProofs
