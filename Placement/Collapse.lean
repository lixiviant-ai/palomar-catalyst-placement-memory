module
public import Placement.Control

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

namespace Series
variable {V : System Ω} (s : Series V)

theorem z_bound {i : ℕ} (hi : s.Ready i) {t : ℝ} (ht : t ∈ Icc 0 (s.T i)) :
    |s.z i t| ≤ ‖V.ψ‖ * (gain V * s.G i t) := by
  have ht' : t ∈ closure (Ioo 0 (s.T i)) := by rwa [closure_Ioo (s.time i).ne]
  have hc := (isClosed_Icc.isClosed_le (s.experiment i).modeCont.abs
    (show ContinuousOn (fun t => ‖V.ψ‖ * (gain V * s.G i t)) (Icc 0 (s.T i)) from
      continuousOn_const.mul (continuousOn_const.mul (s.G_cont i))))
  refine (closure_minimal ?_ hc ht').2
  intro r hr
  refine ⟨Ioo_subset_Icc_self hr,?_⟩
  have hz : s.z i r = moment V.μ V.ψ (removeMean V.μ (s.c i r)) := by
    rw [(s.experiment i).mode r hr]
    change _ = moment V.μ V.ψ (s.c i r - _)
    rw [map_sub,map_smul,V.centered,smul_zero,sub_zero]
  rw [hz]
  exact (moment_bound V.μ _ _).trans (mul_le_mul_of_nonneg_left
    (spatial_bounds V.μ (s.experiment i).heat V.dim V.smooth V.growth (s.rate i)
      V.gap hi.mix hi.rem (Ioo_subset_Icc_self hr)).1 (norm_nonneg _))

theorem injection_bound {i : ℕ} (hi : s.Ready i) {t : ℝ} (ht : t ∈ Icc 0 (s.T i)) :
    ‖s.injection i t‖ ≤ (6*‖V.ψ‖*gain V)*s.peakMean i * (exp (V.x*t)*s.G i t) := by
  obtain ⟨hp,hq⟩ := s.dual_unit i (sub_nonneg.mpr ht.2)
  have ha : |s.meanA i t| ≤ s.peakMean i := ((s.mild i).meanMajorizes ht).1
  have hb : |s.meanB i t| ≤ s.peakMean i := ((s.mild i).meanMajorizes ht).2
  have hm : |s.p i (s.T i-t)*(-s.meanA i t-s.meanB i t) -
      s.qrow i (s.T i-t)*(s.meanA i t-3*s.meanB i t)| ≤ 6*s.peakMean i := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    apply (add_le_add (mul_le_of_le_one_left (abs_nonneg _) hp)
      (mul_le_of_le_one_left (abs_nonneg _) hq)).trans
    apply (add_le_add (abs_sub _ _) (abs_sub _ _)).trans
    rw [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith only [ha,hb]
  unfold injection feedback
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (exp_pos _)]
  have hu := s.z_bound hi ht
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hu (exp_pos _).le) hm
    (abs_nonneg _) (mul_nonneg (exp_pos _).le ((abs_nonneg _).trans hu))).trans
  exact le_of_eq (by ring)

theorem signal_bound {i : ℕ} (hi : s.Ready i) :
    |s.signal i| ≤ (6*‖V.ψ‖*gain V) * (s.peakMean i * s.F i) := by
  rw [← Real.norm_eq_abs,← mul_assoc (6*‖V.ψ‖*gain V)]
  unfold signal F returnHistory
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le (s.time i).le
  · exact Eventually.of_forall fun _ hr => s.injection_bound hi ⟨hr.1.le,hr.2⟩
  · exact (continuousOn_const.mul ((show ContinuousOn (fun t => exp (V.x*t))
      (Icc 0 (s.T i)) by fun_prop).mul (s.G_cont i))).intervalIntegrable_of_Icc (s.time i).le

/-- The two non-return regimes. No assumption on the rate of divergence
of the mixing clock beyond that in Series is needed. -/
theorem collapse (h : ∀ i, V.x < V.ν ∨ V.x-V.ν+V.ν/2 < s.k i) :
    Tendsto (fun i => s.U i - baseline V) atTop (𝓝 0) := by
  have hf := s.flat_feedback h
  have hz : Tendsto s.signal atTop (𝓝 0) := by
    have hu := hf.const_mul (6*‖V.ψ‖*gain V)
    rw [mul_zero] at hu
    apply squeeze_zero_norm' _ hu
    filter_upwards [s.ready] with i hi
    rw [Real.norm_eq_abs]
    exact s.signal_bound hi
  have he : Tendsto s.remainder atTop (𝓝 0) := by
    have hs := s.remainder_small (R := fun _ => 0) (B := 1)
      (fun _ => le_rfl) (by simpa using hf.eventually (ge_mem_nhds zero_lt_one))
    simpa using hs
  have hh := (he.add hz).add (s.direct_limit.sub_const (baseline V))
  simpa only [sub_self,add_zero,remainder,sub_add_cancel,sub_add_sub_cancel] using hh
end Series
end PlacementProofs

