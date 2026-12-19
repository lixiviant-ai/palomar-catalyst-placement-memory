module
public import Placement.IntervalAction
public import Placement.IntervalDerivative
public import Placement.IntervalExtension
public import Placement.PublicUnique

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.IntervalBasis
open CatalystPlacement KernelOperator

theorem spectral : Spectral S := ⟨fun _ ht => modes ht,fun _ ht => contract ht⟩

theorem extendsL1 : Extension S P where
  spectral := spectral
  agrees := by
    intro t ht v
    rw [S,ite_eq_left ht]
    rfl
  representation := by
    intro t ht f hf x
    rw [P,KernelOperator.eval]
    simp only [series_apply ht]

def generator (v : C(Ω,ℝ)) := derivWithin (fun r => S r v) (Ici 0) 0
def D (t : ℝ) := continuousOp μ (∑' n, speed n t)

theorem regularity {t : ℝ} (ht : 0 < t) :
    ‖D t‖ ≤ 8/t ∧ HasDerivAt S (D t) t :=
  operator_derivative (K := series) (fun _ h => series_apply h)
    (fun _ h => by rw [S,ite_eq_left h]) spectral.constants ht (series_hasDeriv ht)

theorem interval_trials {x y ν δ : ℝ} (hx : 0 < x) (hy : x ≤ y) (hν : 0 < ν)
    (hδ : 0 < δ) (hcap : δ ≤ 1/√2) :
    ∃ V : Vessel unitInterval, V.μ = volume ∧
      (∀ z, V.ψ z = √2 * cos (π*z.val)) ∧ V.x = x ∧ V.y = y ∧ V.ν = ν ∧ V.δ₀ = δ ∧
      ∃ H : Heat V, (∀ t ≥ 0, ∀ n : ℕ, ∀ v : C(unitInterval,ℝ),
        (∀ z, v z = cos ((n:ℝ)*π*z.val)) → H.S t v = exp (-((n:ℝ)^2)*t) • v) ∧
        ∀ T k : ℕ → ℝ, (∀ i, 0 < T i) → (∀ i, 0 < k i) → Tendsto T atTop atTop →
          ∃ b : Trials H, b.T = T ∧ b.k = k := by
  let V : Vessel Ω :=
    ⟨μ,probability,support,ψ,x,y,ν,δ,hx,hy,hν,hδ,(contrast δ hδ.le).2 hcap,
      by simpa [moment] using centered, unit⟩
  let H : Heat V :=
    { n := 1
      C₀ := 2
      dim := Nat.zero_lt_one
      smooth := one_le_two
      L := generator
      S := S
      P := P
      zero := spectral.zero
      evolution := spectral.evolution
      joint := spectral.joint
      positive := fun _ ht => positive ht
      constants := spectral.constants
      mass := spectral.mass
      symmetric := spectral.symmetric
      first := spectral.first
      fixed := spectral.fixed
      normalized := spectral.normalized
      agrees := extendsL1.agrees
      restart := extendsL1.restart
      preserves := extendsL1.preserves
      smoothing := by simpa using extendsL1.smoothing }
  refine ⟨V,rfl,?_,rfl,rfl,rfl,rfl,H,?_,?_⟩
  · intro z
    change √2 * mode 1 z = _
    simp [mode_apply]
  · intro t ht n v hv
    have he : v = mode n := ContinuousMap.ext hv
    subst v
    exact modes ht n
  · intro T k ht hk hg
    let : V.μ.WeaklyRegular := regular
    exact has_trials (H := H) (D := D)
      (fun _ _ h => h.derivWithin (uniqueDiffWithinAt_Ici _)) (by norm_num : (0:ℝ) ≤ 8)
      (fun _ h => (regularity h).2) (fun _ h => (regularity h).1) ht hk hg

end PlacementProofs.IntervalBasis
