module
public import Placement.Spatial

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- One experiment in a vessel. Space is normalized to have mass one.
The first two fields are the deviations divided by the initial contrast.
The seed enters through its normalized heat evolution and two scalar traces. -/
structure Experiment (n : ℕ) (C M ν x y T k δ a₀ : ℝ)
    (L : C(Ω,ℝ) → C(Ω,ℝ)) (P : ℝ → C(Ω,ℝ) → C(Ω,ℝ))
    (ψ : C(Ω,ℝ)) (a b c : ℝ → C(Ω,ℝ)) (H : ℝ → Ω → ℝ)
    (m z : ℝ → ℝ) : Prop where
  heat : HeatData μ n C ν M T k P c H
  eqn : ∀ r ∈ Ioo 0 T, Dynamics L x y k ν δ r a b c
  green : ∀ r ∈ Ioo 0 T, ∀ v ∈ ({a r,b r,c r} : Set C(Ω,ℝ)),
    moment μ 1 (L v) = 0 ∧ moment μ ψ (L v) = -moment μ ψ v
  traceA : a 0 = ψ
  traceB : b 0 = 0
  meanCont : ContinuousOn m (Icc 0 T)
  modeCont : ContinuousOn z (Icc 0 T)
  mean : ∀ r ∈ Ioo 0 T, m r = moment μ 1 (c r)
  mode : ∀ r ∈ Ioo 0 T, z r = moment μ ψ (c r)
  traceMean : m 0 = exp (-ν*T)
  traceMode : z 0 = exp (-ν*T)*a₀

variable {μ} {n : ℕ} {C M ν x y T k δ a₀ : ℝ} {L : C(Ω,ℝ) → C(Ω,ℝ)}
  {P : ℝ → C(Ω,ℝ) → C(Ω,ℝ)} {ψ : C(Ω,ℝ)} {a b c : ℝ → C(Ω,ℝ)}
  {H : ℝ → Ω → ℝ} {m z : ℝ → ℝ}

theorem Experiment.tests (h : Experiment μ n C M ν x y T k δ a₀ L P ψ a b c H m z)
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

theorem Experiment.meanTest (h : Experiment μ n C M ν x y T k δ a₀ L P ψ a b c H m z)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    TestedAt (moment μ 1) 0 x y k ν δ (a t) (b t) (c t)
      (deriv a t) (deriv b t) (deriv c t) := by
  apply tested_equations μ (h.eqn t ht)
  all_goals rw [neg_zero, zero_mul]; exact (h.green t ht _ (by simp)).1

theorem Experiment.modeTest (h : Experiment μ n C M ν x y T k δ a₀ L P ψ a b c H m z)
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
    (h : ∀ i, Experiment μ n C M ν x y (time i) (rate i) (contrast i) (coeff i)
      L P ψ (u i) (v i) (w i) (profile i) (mean i) (mode i)) :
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

end PlacementProofs

