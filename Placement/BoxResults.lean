module
public import Placement.BoxFlow
@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
open KernelOperator ProductBasis

variable {X Y ι κ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [CompactSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open CatalystPlacement

namespace BoxFlow
variable [Measure.IsOpenPosMeasure μ] (A : BoxFlow μ ι)
variable [NormalSpace X] [μ.WeaklyRegular]

/-- The tested direction may be any normalized real first eigenfunction. -/
theorem trials {x y ν₀ δ : ℝ} (hx : 0 < x) (hy : x ≤ y) (hν : 0 < ν₀)
    (hδ : 0 < δ) (ψ : C(X,ℝ)) (hi : ∀ z, 0 ≤ 1+δ*ψ z)
    (hm : (∫ z, ψ z ∂μ) = 0) (hu : (∫ z, ψ z*ψ z ∂μ) = 1)
    (hp : ∀ t ≥ 0, A.S t ψ = exp (-t) • ψ) :
    ∃ V : Vessel X, V.μ = μ ∧ V.ψ = ψ ∧ V.x = x ∧ V.y = y ∧ V.ν = ν₀ ∧ V.δ₀ = δ ∧
      ∃ H : Heat V, H.S = A.S ∧ ∀ T k : ℕ → ℝ,
        (∀ i, 0 < T i) → (∀ i, 0 < k i) → Tendsto T atTop atTop →
          ∃ b : Trials H, b.T = T ∧ b.k = k := by
  let V : Vessel X := ⟨μ,inferInstance,inferInstance,ψ,x,y,ν₀,δ,hx,hy,hν,hδ,hi,hm,hu⟩
  let : V.μ.WeaklyRegular := inferInstanceAs (μ.WeaklyRegular)
  have h : HeatCore V A.n A.C A.S A.P := by
    refine ⟨A.dim,A.smoothing,A.spectral.zero,A.spectral.evolution,A.spectral.joint,
      operator_pos A.bounds.pos,A.spectral.constants,A.spectral.mass,A.spectral.symmetric,hp,
      A.spectral.fixed,A.spectral.normalized,?_,A.smooth⟩
    intro t ht v
    rw [S,heatOperator,ite_eq_left ht]
    rfl
  refine ⟨V,rfl,rfl,rfl,rfl,rfl,rfl,h.heat,rfl,?_⟩
  intro T k ht hk hg
  exact h.trials (D := fun t => continuousOp μ (deriv A.kernel t)) A.derivative
    (fun _ h => (A.derivative_bound h).2) (fun _ h => (A.derivative_bound h).1) ht hk hg

end BoxFlow
end PlacementProofs
