module
public import Placement.Defs
public import Placement.Protocol
public import Placement.HeatGap
public import Placement.Invariant
public import Placement.Quadrant

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
open CatalystPlacement
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : Vessel Ω} (H : Heat V)

def system : System Ω where
  μ := V.μ
  prob := V.probability
  n := H.n
  C := H.C₀
  M := 2*exp 2*max 1 ‖H.P 1‖
  x := V.x
  y := V.y
  ν := V.ν
  δ₀ := V.δ₀
  ψ := V.ψ
  L := H.L
  P := fun t u => H.S t (removeMean V.μ u)
  S := fun t u => H.S t u
  dim := H.dim
  smooth := H.smooth
  gap := by positivity
  slow := V.slow
  order := V.order
  growth := V.growth
  contrast := V.contrast
  centered := by simpa [moment] using V.centered
  unit := V.unit

def normalized : NormalizedHeat (system H) where
  act := H.S
  full := fun _ _ => rfl
  reduced := fun _ _ => rfl
  zero := H.zero
  evolution := H.evolution
  joint := H.joint
  positive := H.positive
  constants := H.constants
  mass := by
    intro t ht v
    change average V.μ (H.S t v) = average V.μ v
    rw [average_eq,average_eq,H.mass t ht]
  symmetric := H.symmetric
  first := H.first
  fixed := by
    intro v hv h
    change average V.μ v = 0 at hv
    rw [average_eq] at hv
    exact H.fixed v hv h
  normalized := by
    intro v hn hv
    change average V.μ v = 0 at hv
    rw [average_eq] at hv
    exact H.normalized v hn hv
  op := H.P
  agrees := H.agrees
  smoothing_evolution := H.restart
  smoothing_mass := by
    intro t ht f hf
    change average V.μ (H.P t (hf.toL1 f)) = ∫ z, f z ∂V.μ
    rw [average_eq]
    exact H.preserves t ht f hf
  smooth := H.smoothing

def flow : HeatFlow (system H) := by
  letI : Measure.IsOpenPosMeasure (system H).μ := V.support
  exact (normalized H).flow le_rfl

def extensionOp : HeatExtension (flow H) := by
  letI : Measure.IsOpenPosMeasure (system H).μ := V.support
  exact (normalized H).extension le_rfl

variable {H}

def protocol (p : Trials H) : Protocol (flow H) where
  T := p.T
  k := p.k
  time := p.time
  rate := p.rate
  grows := p.grows
  u := fun i w => ⟨(p.u i w).a,(p.u i w).b,(p.u i w).c⟩
  solves := by
    intro i w hw
    have h := p.solves i w hw
    have hd : ∀ t ∈ Ioo 0 (p.T i), Dynamics H.L V.x V.y (p.k i) V.ν w.2 t
        (p.u i w).a (p.u i w).b (p.u i w).c := by
      intro t ht
      obtain ⟨ha,hb,hc⟩ := h.eqn t ht
      exact ⟨ha,hb,hc⟩
    obtain ⟨B,hB⟩ := h.bounded
    let : Measure.IsOpenPosMeasure (system H).μ := V.support
    have hc := (flow H).invariant (p.rate i).le hw.1 h.trace h.cc hB h.rc
      (fun t ht => (hd t ht).third)
    have hb := (flow H).positiveB h.b₀ h.ca h.cb h.rb hd hc
    exact ⟨h.a₀,h.b₀,h.dummy,h.trace,h.smoothTrace,h.ca,h.cb,h.cc,h.ra,h.rb,h.rc,hd,
      fun t ht => hb t (Ioo_subset_Icc_self ht),hc⟩

end PlacementProofs
