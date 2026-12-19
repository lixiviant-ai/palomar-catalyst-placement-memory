module
public import Placement.BoxResults

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
open CatalystPlacement

/-- A normalized box records its continuous cosine basis, heat kernel
and one distinguished longest axis. -/
structure ReflectingBox where
  X : Type
  I : Type
  space : TopologicalSpace X
  compact : CompactSpace X
  hausdorff : T2Space X
  second : SecondCountableTopology X
  connected : PreconnectedSpace X
  measurable : MeasurableSpace X
  borel : BorelSpace X
  μ : Measure X
  prob : IsProbabilityMeasure μ
  support : Measure.IsOpenPosMeasure μ
  A : BoxFlow μ I
  index : I
  first : A.basis.rate index = 1

attribute [instance] ReflectingBox.space ReflectingBox.compact ReflectingBox.hausdorff
  ReflectingBox.second ReflectingBox.connected ReflectingBox.measurable
  ReflectingBox.borel ReflectingBox.prob ReflectingBox.support

namespace ReflectingBox

def segment : ReflectingBox where
  X := unitInterval
  I := ℕ
  space := inferInstance
  compact := inferInstance
  hausdorff := inferInstance
  second := inferInstance
  connected := inferInstance
  measurable := inferInstance
  borel := inferInstance
  μ := IntervalBasis.μ
  prob := inferInstance
  support := IntervalBasis.support
  A := BoxFlow.interval
  index := 1
  first := by change ((1:ℕ):ℝ)^2 = 1; norm_num

/-- Each extra axis has squared inverse length relative to the longest. -/
def extend (B : ReflectingBox) (r : Ici (1:ℝ)) : ReflectingBox where
  X := B.X × unitInterval
  I := B.I × ℕ
  space := inferInstance
  compact := inferInstance
  hausdorff := inferInstance
  second := inferInstance
  connected := inferInstance
  measurable := inferInstance
  borel := inferInstance
  μ := B.μ.prod IntervalBasis.μ
  prob := inferInstance
  support := inferInstance
  A := B.A.product BoxFlow.interval le_rfl r.2
  index := (B.index,0)
  first := by
    change 1*B.A.basis.rate B.index + r.val * ((0:ℕ):ℝ)^2 = 1
    simp [B.first]

def box : List (Ici (1:ℝ)) → ReflectingBox
  | [] => segment
  | r :: rs => (box rs).extend r

theorem dimension (rs : List (Ici (1:ℝ))) : (box rs).A.n = rs.length+1 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change (box rs).A.n + 1 = rs.length+1+1
    rw [ih]

theorem first_test (B : ReflectingBox) :
    (∫ z, B.A.basis.mode B.index z ∂B.μ) = 0 ∧
    (∫ z, B.A.basis.mode B.index z * B.A.basis.mode B.index z ∂B.μ) = 1 ∧
    ∀ t ≥ 0, B.A.S t (B.A.basis.mode B.index) = exp (-t) • B.A.basis.mode B.index := by
  refine ⟨?_,B.A.basis.unit B.index,B.A.spectral.first B.index B.first⟩
  have hne : B.index ≠ B.A.basis.base := by
    intro h
    have hz := B.first
    rw [h,B.A.basis.zero] at hz
    exact zero_ne_one hz
  have hh := B.A.basis.orthogonal _ _ hne
  rw [B.A.basis.constant] at hh
  simpa [moment] using hh

theorem realize (B : ReflectingBox) {x y ν δ : ℝ} (hx : 0 < x) (hy : x ≤ y)
    (hν : 0 < ν) (hδ : 0 < δ) (ψ : C(B.X,ℝ)) (hi : ∀ z, 0 ≤ 1+δ*ψ z)
    (hm : (∫ z, ψ z ∂B.μ) = 0) (hu : (∫ z, ψ z*ψ z ∂B.μ) = 1)
    (hp : ∀ t ≥ 0, B.A.S t ψ = exp (-t) • ψ) :
    ∃ V : Vessel B.X, V.μ = B.μ ∧ V.ψ = ψ ∧ V.x = x ∧ V.y = y ∧ V.ν = ν ∧ V.δ₀ = δ ∧
      ∃ H : Heat V, H.S = B.A.S ∧ ∀ T k : ℕ → ℝ,
        (∀ i, 0 < T i) → (∀ i, 0 < k i) → Tendsto T atTop atTop →
          ∃ b : Trials H, b.T = T ∧ b.k = k :=
  B.A.trials hx hy hν hδ ψ hi hm hu hp

end ReflectingBox
end PlacementProofs
