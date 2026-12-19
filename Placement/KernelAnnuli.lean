module
public import Placement.GaussianBound
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.SmoothVessel
open GaussianBound

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {B r₀ t : ℝ}

def shellCost (n : ℕ) := ∑' j : ℕ, ((j:ℝ)+1)^n * exp (-(j:ℝ))

theorem shellCost_nonneg (n : ℕ) : 0 ≤ shellCost n :=
  tsum_nonneg (fun _ => by positivity)

private theorem shell_sum (n : ℕ) : Summable (fun j : ℕ => ((j:ℝ)+1)^n * exp (-(j:ℝ))) := by
  have hs := ((summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul n zero_lt_one)).mul_right
    (exp 1)
  apply hs.congr
  intro j
  rw [mul_assoc,← exp_add,Nat.cast_succ]
  ring_nf

omit [CompactSpace Ω] [BorelSpace Ω] in
theorem volume_upper (hr : 0 < r₀)
    (hv : ∀ x : Ω, ∀ r ∈ Ioc 0 r₀, vol μ x r ≤ B*r^n)
    (x : Ω) {r : ℝ} (hp : 0 < r) :
    vol μ x r ≤ max B (r₀^n)⁻¹ * r^n := by
  rcases le_total r r₀ with h|h
  · exact (hv x r ⟨hp,h⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hl : vol μ x r ≤ 1 := by
    simp [vol]
  apply hl.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hp.le n))
  rw [one_le_inv_mul₀ (pow_pos hr _)]
  exact pow_le_pow_left₀ hr.le h _

/-- Cover the j-th shell by the ball of radius (j+1)√t. A finite sum
suffices since the space is bounded. Its majorant is independent of t. -/
theorem shells (ht : 0 < t) (hB : 0 ≤ B)
    (hv : ∀ x : Ω, ∀ r > 0, vol μ x r ≤ B*r^n) (x : Ω) :
    (∫ y, exp (-(dist x y/√t)) ∂μ) ≤ B*(√t)^n*shellCost n := by
  have hs := Real.sqrt_pos.mpr ht
  let N := ⌊Metric.diam (univ : Set Ω)/√t⌋₊+1
  let f := fun j : ℕ => (Metric.ball x (((j:ℝ)+1)*√t)).indicator (fun _ => exp (-(j:ℝ)))
  have hi (j : ℕ) : Integrable (f j) μ :=
    (integrable_const _).indicator measurableSet_ball
  have hd (y : Ω) : exp (-(dist x y/√t)) ≤ ∑ j ∈ Finset.range N, f j y := by
    let j := ⌊dist x y/√t⌋₊
    have hj : j ∈ Finset.range N := by
      rw [Finset.mem_range]
      apply Nat.lt_succ_of_le
      exact Nat.floor_mono (div_le_div_of_nonneg_right
        (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)) hs.le)
    have hm : y ∈ Metric.ball x (((j:ℝ)+1)*√t) := by
      rw [Metric.mem_ball,dist_comm]
      exact (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)
    apply le_trans _ (Finset.single_le_sum (f := fun i => f i y)
      (fun i _ => indicator_nonneg (fun _ _ => (exp_pos _).le) _) hj)
    rw [show f j y = exp (-(j:ℝ)) from indicator_of_mem hm _]
    exact exp_le_exp.mpr (neg_le_neg (Nat.floor_le (div_nonneg dist_nonneg hs.le)))
  have he : Integrable (fun y => exp (-(dist x y/√t))) μ :=
    field_integrable _ ⟨_,by fun_prop⟩
  apply (integral_mono he (integrable_finsetSum _ (fun j _ => hi j)) hd).trans
  rw [integral_finsetSum _ (fun j _ => hi j)]
  have hsum := (shell_sum n).sum_le_tsum (Finset.range N) (fun j _ => by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ B*(√t)^n))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [show (∫ y, f j y ∂μ) = vol μ x (((j:ℝ)+1)*√t) * exp (-(j:ℝ)) by
    unfold f vol
    rw [integral_indicator_const _ measurableSet_ball,smul_eq_mul]]
  apply (mul_le_mul_of_nonneg_right (hv x _ (by positivity)) (exp_pos _).le).trans_eq
  rw [mul_pow]
  ring

end PlacementProofs.SmoothVessel
end
