module
public import Placement.Signal

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

namespace Series
variable {V : System Ω} (s : Series V)

theorem K_pos (V : System Ω) : 0 ≤ K V := by
  have hc := V.contrast
  have hC := V.smooth
  have hm := V.gap
  have hx := V.growth
  unfold K absorptionCost meanCost reinsertionCost weightedCost sourceCost spatialCost
    fluctuationCost capBound
  positivity

theorem peak_zero : Tendsto s.peakMean atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds s.free_zero
    (Eventually.of_forall s.mean_pos) ?_
  filter_upwards [s.ready] with i hi
  obtain ⟨t,ht,hmax,_⟩ := (s.mild i).meanMax (s.time i).le
  have hu := ((s.mild i).physical (s.experiment i).heat V.dim V.smooth V.growth
    (s.rate i) V.slow.le V.order (s.size i) (s.time i).le hi.cap hi.tube).1 t ht
  have hz : average V.μ V.ψ = 0 := by simpa [moment,average] using V.centered
  have hA := average_bound V.μ (s.a i t - freeField V.x V.ψ t)
  have ha : average V.μ (s.a i t - freeField V.x V.ψ t) = average V.μ (s.a i t) := by
    unfold average freeField at *
    rw [map_sub,map_smul,hz,smul_zero,sub_zero]
  rw [ha] at hA
  unfold peakMean
  rw [hmax]
  exact (max_le_max hA (average_bound V.μ (s.b i t))).trans hu

theorem physical_pos (i) : 0 ≤ s.physical i := by
  have hC := V.smooth
  have hν := V.growth
  have hδ := V.contrast
  have h : 0 ≤ ∫ t in (0:ℝ)..s.T i, s.g i t * exp (-(V.x*t)) :=
    intervalIntegral.integral_nonneg (s.time i).le
      (fun t _ => mul_nonneg (s.g_pos i t) (exp_pos _).le)
  unfold physical physicalBudget freeCost freeConstant sourceCost capBound
  positivity

theorem remainder_small {R : ℕ → ℝ} {B : ℝ}
    (hr : ∀ i, 0 ≤ R i)
    (hF : ∀ᶠ i in atTop, s.peakMean i * s.F i ≤ B * (1+R i)) :
    Tendsto (fun i => s.remainder i/(1+R i)) atTop (𝓝 0) := by
  have hi := s.decay.const_mul (gain V)
  rw [mul_zero] at hi
  apply readout_cost_vanish (F := fun i => gain V * s.F i) (D := s.D)
    (A := amplification V*(1+B)) (B := gain V*B)
    (norm_nonneg V.ψ) V.contrast.le _ _ _ _ hi s.physical_zero s.peak_zero
  · exact Eventually.of_forall fun i => ⟨hr i,s.mean_pos i,
      mul_nonneg (gain_pos V) (s.I_pos i),s.physical_pos i⟩
  · filter_upwards [hF] with i h
    unfold D
    rw [mul_assoc (amplification V)]
    exact mul_le_mul_of_nonneg_left (by linarith only [h,hr i]) (amp_pos V)
  · filter_upwards [hF] with i h
    rw [mul_left_comm,mul_assoc (gain V)]
    exact mul_le_mul_of_nonneg_left h (gain_pos V)
  · filter_upwards [s.ready] with i hi' using s.estimate hi'

theorem flat_feedback (h : ∀ i, V.x < V.ν ∨ V.x-V.ν+V.ν/2 < s.k i) :
    Tendsto (fun i => s.peakMean i * s.F i) atTop (𝓝 0) := by
  have hp (i) := mul_nonneg (s.mean_pos i) (s.F_pos i)
  rcases lt_or_ge V.x V.ν with hlt|hle
  · have hu := s.decay.const_mul (K V*(1/(V.ν-V.x)+capBound V))
    rw [mul_zero] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall hp)
    filter_upwards [s.ready] with i hi
    exact (subcritical_growth (s.time i).le V.slow.le hlt (s.rate i).le (s.g_cont i)
      (fun r _ => s.g_pos i r) hi.exp (K_pos V) (s.absorbed hi).2).2
  · have hu := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (s.grows.const_mul_atTop (half_pos V.growth))).const_mul
      (K V * (1/(V.ν/2)+capBound V) * capBound V)
    rw [mul_zero] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall hp)
    filter_upwards [s.ready] with i hi
    have h' := (fast_rate_growth (s.time i).le V.growth hle ((h i).resolve_left (not_lt.mpr hle))
      (s.g_cont i) (fun r _ => s.g_pos i r) hi.exp hi.cap (K_pos V)
      (s.mean_pos i) (s.absorbed hi).2).2
    rw [show -(V.ν*s.T i)/2 = -(V.ν/2*s.T i) by ring] at h'
    exact h'

theorem bounded_remainder (hν : V.ν ≤ V.x) (hcut : ∀ i, s.k i ≤ V.x-V.ν+V.ν/2) :
    Tendsto (fun i => s.remainder i / (1+s.R i)) atTop (𝓝 0) := by
  let B := K V * (1 + capBound V / exp (-(2*(V.x-V.ν)+V.ν/2))) * capBound V
  have hc := V.smooth
  have hg := V.growth
  have hk := K_pos V
  have hB : 0 ≤ B := by unfold B capBound; positivity
  have hr (i) : 0 ≤ s.R i := (returnScale_pos (sub_nonneg.mpr hν) (s.time i) (s.rate i)).le
  apply s.remainder_small (B := B) hr
  filter_upwards [s.ready] with i hi
  exact (bounded_rate_growth hi.time V.growth hν (s.rate i) (hcut i) (s.g_cont i)
    (fun t _ => s.g_pos i t) hi.exp hi.cap hk (s.mean_pos i) (s.absorbed hi).2).2.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hB)

end Series
end PlacementProofs

