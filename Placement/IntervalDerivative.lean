module
public import Placement.CosineSlope
public import Placement.IntervalBasis
public import Placement.KernelOperator

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.IntervalBasis
open KernelOperator

variable {K : ℝ → Kernel Ω} {S : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)}

private theorem comp_deriv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y)
    {f : ℝ → X} {d : X} {t : ℝ} (hd : HasDerivAt f d t) :
    HasDerivAt (fun s => L (f s)) (L d) t :=
  L.hasFDerivAt.comp_hasDerivAt t hd

theorem derivative_envelope (hk : ∀ t > 0, ∀ x y : Ω, K t x y = CosineHeat.kernel t x y)
    {t : ℝ} {d : Kernel Ω} (ht : 0 < t) (hd : HasDerivAt K d t) (x y : Ω) :
    |d x y| ≤ 8/t * K (2*t) x y := by
  rw [hk _ (by positivity)]
  apply CosineHeat.kernel_slope ht
  have hx := comp_deriv (ContinuousMap.evalCLM ℝ (M := C(Ω,ℝ)) x) (f := K) hd
  have hy := comp_deriv (ContinuousMap.evalCLM ℝ (M := ℝ) y) hx
  apply hy.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  exact (hk _ hs x y).symm

/-- Integrating the reflected Gaussian envelope costs no power of time,
because the heat operator at twice the time preserves constants. -/
theorem operator_derivative (hk : ∀ t > 0, ∀ x y : Ω, K t x y = CosineHeat.kernel t x y)
    (hs : ∀ t > 0, S t = continuousOp μ (K t)) (h1 : ∀ t ≥ 0, S t 1 = 1)
    {t : ℝ} {d : Kernel Ω} (ht : 0 < t) (hd : HasDerivAt K d t) :
    ‖continuousOp μ d‖ ≤ 8/t ∧ HasDerivAt S (continuousOp μ d) t := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    have h2 : 0 < 2*t := by positivity
    have hm : (∫ y, K (2*t) x y ∂μ) = 1 := by
      have he := congrArg (fun f : C(Ω,ℝ) => f x) (h1 _ h2.le)
      rw [hs _ h2] at he
      simpa only [KernelOperator.continuous_eval,ContinuousMap.one_apply,one_mul] using he
    rw [KernelOperator.continuous_eval]
    have hi := ((field_integrable μ (K (2*t) x)).const_mul (8/t)).const_mul ‖v‖
    apply (norm_integral_le_of_norm_le hi _).trans_eq
    · rw [integral_const_mul,integral_const_mul,hm,mul_one,mul_comm]
    · filter_upwards with y
      rw [norm_mul,Real.norm_eq_abs (d x y)]
      exact mul_le_mul (v.norm_coe_le_norm y) (derivative_envelope hk ht hd x y)
        (abs_nonneg _) (norm_nonneg _)
  · apply (comp_deriv (Y := C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)) (continuousOp μ) (f := K) hd).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s h
    exact hs s h

end PlacementProofs.IntervalBasis
end
