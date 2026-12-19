module
public import Placement.Family
public import Placement.FastBudgets

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.Family

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : System Ω} {ζ : C(Ω,ℝ)} {μ δ η : ℝ}

def biasSeed (ζ : C(Ω,ℝ)) (η δ : ℝ) : Initial Ω := (fun x => 1+η*ζ x,δ)

/-- Additional heat properties for smooth biased seeds. Only the generator
action on fixed positive-time catalyst states is required. -/
def BiasData (b : Family V) (ζ : C(Ω,ℝ)) (μ δ : ℝ) : Prop :=
  ∃ P : ℝ → C(Ω,ℝ) →ₗ[ℝ] C(Ω,ℝ),
    (∀ s v, V.S s v = P s v) ∧
    (∀ u ≥ 0, P u 1 = 1) ∧
    (∀ u ≥ 0, ∀ v : C(Ω,ℝ), (∀ x, 0 ≤ v x) → ∀ x, 0 ≤ P u v x) ∧
    (∀ u ≥ 0, P u ζ = exp (-μ*u) • ζ) ∧
    (∀ v, P 0 v = v) ∧
    ContinuousOn (fun z : ℝ × C(Ω,ℝ) => P z.1 z.2) (Ici 0 ×ˢ univ) ∧
    ∀ i η, biasSeed ζ η δ ∈ b.seeds i →
      let c := (b.fields i (biasSeed ζ η δ)).c
      (∃ v : ℝ → C(Ω,ℝ), Continuous v ∧
        v 0 = exp (-V.ν*b.T i) • ((1:C(Ω,ℝ)) + η • ζ) ∧ EqOn c v (Ioc 0 (b.T i))) ∧
      ∀ r ∈ Ioo 0 (b.T i), ∀ u > 0,
        HasDerivAt (fun s => P s (c r)) (P u (V.L (c r))) u

variable {b : Family V}

theorem BiasData.heat (heat : b.BiasData ζ μ δ) {i : ℕ}
    (hw : biasSeed ζ η δ ∈ b.seeds i) :
    ∃ c₁, BiasHeat heat.choose c₁ ζ V.ν (b.T i) (b.k i) μ η ∧
      (∀ t ∈ Ioc 0 (b.T i), (b.fields i (biasSeed ζ η δ)).c t = c₁ t) ∧
      ∀ t < 0, c₁ t = c₁ 0 := by
  obtain ⟨_,one,pos,eig,hid,hj,htr⟩ := heat.choose_spec
  obtain ⟨⟨v,hv,hv0,he⟩,hg⟩ := htr i η hw
  let v₁ := fun r => v (max r 0)
  have hv₁ : Continuous v₁ := hv.comp (continuous_id.max continuous_const)
  have he₁ (r : ℝ) (hr : r ∈ Ioc 0 (b.T i)) :
      (b.fields i (biasSeed ζ η δ)).c r = v₁ r := by
    unfold v₁
    rw [max_eq_left hr.1.le]
    exact he hr
  refine ⟨v₁,⟨hid,one,pos,eig,hj,by simpa [v₁] using hv0,hv₁,?_⟩,he₁,
    fun t ht => by simp [v₁,max_eq_right ht.le]⟩
  intro t ht r hr
  have hr' : r ∈ Ioo 0 (b.T i) := ⟨hr.1,hr.2.trans_le ht.2⟩
  have hd := ((b.experiment i _ hw).eqn r hr').third
  have hd' := bias_heat_path (b.rate i) hr.2 hj (hg r hr') hd
  rw [← he₁ r (Ioo_subset_Ioc_self hr')]
  apply hd'.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hr'.1 hr'.2] with s hs
  rw [he₁ s (Ioo_subset_Ioc_self hs)]

variable (b)

/-- Every sufficiently small fixed bias is admissible after a finite time. -/
theorem bias_admissible (hζ : moment V.μ 1 ζ = 0) (hδ : δ ∈ Ioc 0 V.δ₀)
    (hη : 0 < η) (hsmall : η*‖ζ‖ ≤ 1) :
    ∀ᶠ i in atTop, biasSeed ζ η δ ∈ b.fixed δ i := by
  have he := Real.tendsto_exp_atTop.comp (b.grows.const_mul_atTop V.growth)
  filter_upwards [he.eventually (eventually_ge_atTop 2)] with i hi
  refine ⟨⟨⟨field_integrable V.μ ((1:C(Ω,ℝ))+η • ζ),?_,?_⟩,hδ⟩,rfl⟩
  · apply Eventually.of_forall
    intro x
    change 0 ≤ 1+η*ζ x ∧ 1+η*ζ x ≤ (exp (-(V.ν*b.T i)))⁻¹
    rw [exp_neg,inv_inv]
    have hv : |η*ζ x| ≤ 1 := by
      rw [abs_mul,abs_of_pos hη,← Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (ζ.norm_coe_le_norm x) hη.le).trans hsmall
    change 2 ≤ exp (V.ν*b.T i) at hi
    constructor <;> linarith [(abs_le.mp hv).1,(abs_le.mp hv).2]
  · have hm : average V.μ ((1:C(Ω,ℝ))+η • ζ) = 1 := by
      simp [average,moment_one,hζ]
    rw [average_eq] at hm
    exact hm

theorem first_center (V : System Ω) : moment V.μ 1 V.ψ = 0 := by
  simpa [moment] using V.centered

theorem first_overlap (V : System Ω) (η δ : ℝ) :
    overlap V (biasSeed V.ψ η δ) = η := by
  change moment V.μ V.ψ ((1:C(Ω,ℝ)) + η • V.ψ) = η
  simp [V.centered,V.unit]

theorem fixed_witness (hδ : δ ∈ Ioc 0 V.δ₀) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in atTop, ∃ w ∈ b.fixed δ i, a ≤ overlap V w ^ 2 := by
  let ε := 1/(1+‖V.ψ‖)
  have hp : 0 < ε := by unfold ε;positivity
  have he : ε*‖V.ψ‖ ≤ 1 := by
    unfold ε
    rw [div_mul_eq_mul_div,one_mul,div_le_one (by positivity)]
    linarith
  refine ⟨ε^2,pow_pos hp 2,?_⟩
  filter_upwards [b.bias_admissible (first_center V) hδ hp he] with i hi
  exact ⟨_,hi,by rw [first_overlap]⟩

private theorem first_trial (hfast : V.ν ≤ V.x) (hδ : δ ∈ Ioc 0 V.δ₀)
    (heat : b.BiasData V.ψ 1 δ) {i : ℕ} {L : ℝ} (hL : b.k i*b.T i ≤ L)
    (hη : 0 < η) (hsmall : 4*(η*(1+‖V.ψ‖)) < 1)
    (hw : biasSeed V.ψ η δ ∈ b.seeds i) :
    ∃ w : FastTrial V.μ V.ν V.x V.y (b.T i) (b.k i) η (1+‖V.ψ‖) L V.δ₀,
      w.M = V.M ∧ ‖w.ψ‖ = ‖V.ψ‖ ∧ b.output i (biasSeed V.ψ η δ) = w.value := by
  let u := b.fields i (biasSeed V.ψ η δ)
  obtain ⟨v,hv,he,hpast⟩ := heat.heat hw
  have h := b.experiment i _ hw
  have hx : Experiment V.μ V.n V.C V.M V.ν V.x V.y (b.T i) (b.k i) δ η
      V.L V.P V.ψ u.a u.b u.c u.H (fun t => average V.μ (v t))
      (fun t => moment V.μ V.ψ (v t)) := by
    refine ⟨h.heat,h.eqn,h.green,h.traceA,h.traceB,
      ((testCLM V.μ 1).continuous.comp hv.cont).continuousOn,
      ((testCLM V.μ V.ψ).continuous.comp hv.cont).continuousOn,?_,?_,?_,?_⟩
    · intro t ht
      exact congrArg (moment V.μ 1) (he t (Ioo_subset_Ioc_self ht)).symm
    · intro t ht
      exact congrArg (moment V.μ V.ψ) (he t (Ioo_subset_Ioc_self ht)).symm
    · simp [hv.trace,average,first_center,moment_one,neg_mul]
    · simp [hv.trace,V.centered,V.unit,neg_mul]
  have hb : BiasRun V.μ heat.choose v V.ψ V.ν (b.T i) (b.k i) η (1+‖V.ψ‖) L :=
    ⟨hv,V.growth,b.time i,(b.rate i).le,hL,hη,by linarith,by linarith [norm_nonneg V.ψ],hsmall,
      first_center V,V.centered,V.unit⟩
  exact ⟨⟨V.n,V.C,V.M,δ,V.ψ,u.a,u.b,u.c,v,V.L,V.S,V.P,heat.choose,u.H,
    hb,he,hpast,hx,b.mild i _ hw,V.smooth,b.rate i,hfast,V.order,
    by rw [abs_of_pos hδ.1];exact hδ.2⟩,rfl,rfl,rfl⟩

/-- Every prescribed admissible contrast gives a bounded-mixing obstruction
when substrate diffusion matches or exceeds catalyst growth. -/
theorem fast_obstruction (hfast : V.ν ≤ V.x) (hδ : δ ∈ Ioc 0 V.δ₀)
    (heat : b.BiasData V.ψ 1 δ) :
    BoundedMixingObstruction b.T b.k (b.fixed δ) b.output (Series.baseline V) := by
  apply FastTrial.obstruction (m := V.μ) (B := 1+‖V.ψ‖) (p := ‖V.ψ‖)
    (δ₀ := V.δ₀) V.growth hfast V.order V.gap b.grows b.time b.rate
  intro L φ hφ hL
  refine ⟨fun η _ => biasSeed V.ψ η δ,?_⟩
  have he : Tendsto (fun η : ℝ => 4*(η*(1+‖V.ψ‖))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).mul_const (1+‖V.ψ‖)).const_mul 4
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one),self_mem_nhdsWithin] with η hs hp
  have hη : 0 < η := hp
  have hb := b.bias_admissible (first_center V) hδ hη (by linarith)
  filter_upwards [hφ.tendsto_atTop.eventually hb] with n hn
  exact ⟨hn,b.first_trial hfast hδ heat (hL n) hη hs hn.1⟩

end PlacementProofs.Family
end

