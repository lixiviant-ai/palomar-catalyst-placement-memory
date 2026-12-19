module
public import Placement.ClassicalPath

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]


variable {V : System Ω} {R : HeatFlow V}

structure Protocol (R : HeatFlow V) where
  T : ℕ → ℝ
  k : ℕ → ℝ
  time : ∀ i, 0 < T i
  rate : ∀ i, 0 < k i
  grows : Tendsto T atTop atTop
  u : ℕ → Initial Ω → Trajectory Ω
  solves : ∀ i w, w ∈ admissible V (T i) → ClassicalPath R (T i) (k i) w (u i w)

structure Spectrum (R : HeatFlow V) (ι : Type*) where
  basis : ι → C(Ω,ℝ)
  ev : ι → ℝ
  centered : ∀ i, moment V.μ 1 (basis i) = 0
  positive : ∀ i, 0 < ev i
  eigen : ∀ i, ∀ t ≥ 0, R.act t (basis i) = exp (-(ev i)*t) • basis i
  complete : ∀ u, moment V.μ 1 u = 0 → (∀ i, moment V.μ (basis i) u = 0) → u = 0

namespace Protocol
variable (p : Protocol R) (E : HeatExtension R)

def family : Family V where
  T := p.T
  k := p.k
  time := p.time
  rate := p.rate
  grows := p.grows
  fields := fun i w => ClassicalPath.fields E (p.T i) (p.k i) w (p.u i w)
  experiment := fun i w hw => (p.solves i w hw).experiment E (p.rate i) hw
  mild := by
    intro i w hw
    have h := p.solves i w hw
    exact R.substrates h.ca h.cb h.cc h.cap h.a₀ h.b₀ h.ra h.rb h.eqn
  regular := fun i w hw => (p.solves i w hw).cc

theorem bias {ζ : C(Ω,ℝ)} {m : ℝ} (δ : ℝ)
    (h : ∀ t ≥ 0, R.act t ζ = exp (-m*t) • ζ) : (p.family E).BiasData ζ m δ := by
  refine ⟨fun t => (R.act t).toLinearMap,R.full,R.constants,R.positive,h,R.zero,R.joint,?_⟩
  intro i η hw
  have hs := p.solves i (Family.biasSeed ζ η δ) hw
  exact ⟨hs.smoothTrace (1 + η • ζ) rfl,fun r hr _ hu => R.act_deriv (hs.rc r hr) hu⟩

variable {ι : Type*}

theorem reflecting (B : Spectrum R ι) : (p.family E).Reflecting ι := by
  refine ⟨fun _ ht => R.dual ht,?_,⟨B.basis,B.ev,B.centered,B.positive,?_,B.complete⟩,
    ?_,?_,?_,?_⟩
  · intro δ _
    exact p.bias E δ (fun t ht => by simpa using R.first t ht)
  · intro i t ht
    rw [R.full,B.eigen i t ht]
  · intro δ _ ζ m _ _ h
    exact p.bias E δ (fun t ht => by rw [← R.full,h t ht])
  · exact fun i w hw => (p.solves i w hw).positiveB
  · exact fun i w hw => R.tangent V.slow.le (p.solves i w hw).ra
  · exact fun i w hw => R.tangent (V.slow.le.trans V.order) (p.solves i w hw).rb

def output (i : ℕ) (w : Initial Ω) :=
  reading V.μ V.ψ V.x (p.u i w).a (p.T i)

include E in
theorem expansion :
    WindowExpansion V.ν (V.x-V.ν) (sub_nonneg.mpr V.order) p.T p.k
      (fun i => admissible V (p.T i)) p.output (Series.baseline V) (overlap V) :=
  (p.family E).uniform_expansion

include E in
theorem sharp [PreconnectedSpace Ω] (B : Spectrum R ι) :
    Tendsto (discrepancy (fun i => admissible V (p.T i)) p.output (Series.baseline V))
      atTop (𝓝 0) ↔ SharpCondition (V.x-V.ν) p.T p.k :=
  (p.family E).sharp (p.reflecting E B)

end Protocol
end PlacementProofs
