module
public import Placement.BoxAction
public import Placement.BoxTrial
public import Placement.ProductFlow
public import Placement.ProductKernel
public import Placement.BoxAxis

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

structure BoxFlow (μ : Measure X) [IsProbabilityMeasure μ] (ι : Type*) where
  n : ℕ
  C : ℝ
  D : ℝ
  basis : Basis μ ι
  kernel : ℝ → Kernel X
  dim : 0 < n
  smoothing : 1 ≤ C
  derivative : 0 ≤ D
  bounds : ProductKernel.Bounds μ n C D kernel
  action : Acts basis kernel

namespace BoxFlow

def product [BorelSpace (X × Y)] [T2Space X] [T2Space Y]
    (A : BoxFlow μ ι) (B : BoxFlow ν κ) {α β : ℝ} (ha : 1 ≤ α) (hb : 1 ≤ β) :
    BoxFlow (μ.prod ν) (ι × κ) where
  n := A.n+B.n
  C := 4*A.C*B.C
  D := A.D+B.D
  basis := A.basis.prod B.basis ha hb
  kernel := ProductKernel.tensor α β A.kernel B.kernel
  dim := Nat.add_pos_left A.dim _
  smoothing := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by norm_num) A.smoothing) B.smoothing
  derivative := add_nonneg A.derivative B.derivative
  bounds := A.bounds.tensor B.bounds ha hb
  action := A.action.product B.action ha hb (fun _ _ _ => rfl)

section Axis
open IntervalBasis

theorem axis_mass (t : ℝ) (ht : 0 < t) (x : Ω) :
    (∫ y, series t x y ∂IntervalBasis.μ) = 1 := by
  have h := congrArg (fun f : C(Ω,ℝ) => f x) (spectral.constants t ht.le)
  simpa [S,ht,KernelOperator.continuous_eval] using h

def interval : BoxFlow IntervalBasis.μ ℕ where
  n := 1
  C := 2
  D := 8
  basis := axis
  kernel := series
  dim := Nat.zero_lt_one
  smoothing := one_le_two
  derivative := by norm_num
  action := axis_action
  bounds := by
    refine ⟨?_,axis_mass,?_,fun t ht => HasDerivAt.differentiableAt (f := series) (series_hasDeriv ht),?_⟩
    · intro t ht x y
      rw [series_apply ht]
      exact CosineHeat.positive ht x y
    · intro t ht x y
      rw [series_apply ht,Nat.cast_one]
      exact CosineHeat.upper ht x y
    · intro t ht x
      have he (y : Ω) := derivative_envelope (K := series) (fun _ hs => series_apply hs)
        ht (series_hasDeriv ht) x y
      rw [HasDerivAt.deriv (f := series) (series_hasDeriv ht)]
      apply le_trans (integral_mono (field_integrable IntervalBasis.μ ((∑' n, speed n t) x)).abs
        ((field_integrable IntervalBasis.μ (series (2*t) x)).const_mul (8/t)) he)
      rw [integral_const_mul,axis_mass _ (by positivity),mul_one]

end Axis

variable (A : BoxFlow μ ι)

def S := heatOperator μ A.kernel
def P := fun t => applyK μ (A.kernel t)

theorem spectral : Spectral A.basis A.S := by
  refine ⟨?_,operator_contract A.bounds.pos A.bounds.mass⟩
  intro t ht i
  rcases ht.eq_or_lt with he|he
  · subst t
    simp [S,heatOperator]
  rw [S,heatOperator,ite_eq_left he]
  exact A.action t he i

theorem smooth (t : ℝ) (ht : 0 < t) (f : X → ℝ) (hf : Integrable f μ)
    (hp : ∀ᵐ z ∂μ, 0 ≤ f z) (hm : (∫ z, f z ∂μ) = 1) (x : X) :
    A.P t (hf.toL1 f) x ≤ A.C * (1+t^(-(A.n:ℝ)/2)) := by
  rw [P,KernelOperator.eval]
  have hi := hf.mul_bdd (field_integrable μ (A.kernel t x)).aestronglyMeasurable
    (Eventually.of_forall fun z => (A.kernel t x).norm_coe_le_norm z)
  apply le_trans (integral_mono_ae hi (hf.mul_const (A.C * (1+t^(-(A.n:ℝ)/2)))) ?_)
  · rw [integral_mul_const,hm,one_mul]
  filter_upwards [hp] with y hy
  exact mul_le_mul_of_nonneg_left (A.bounds.smooth _ ht x y) hy

theorem derivative_bound {t : ℝ} (ht : 0 < t) :
    ‖continuousOp μ (deriv A.kernel t)‖ ≤ A.D/t ∧
      HasDerivAt A.S (continuousOp μ (deriv A.kernel t)) t :=
  A.bounds.operator_derivative (fun s hs => by rw [S,heatOperator,ite_eq_left hs]) ht

end BoxFlow
end PlacementProofs
