module
public import Placement.Rows

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

namespace Series
variable {V : System Ω} (s : Series V)

def gain (V : System Ω) := spatialCost V.n V.C V.ν V.M

def amplification (V : System Ω) :=
  let W := weightedCost V.n V.C V.ν V.M V.δ₀ ‖V.ψ‖
  W * exp (W * capBound V)

theorem gain_pos (V : System Ω) : 0 ≤ gain V := by
  have := V.gap
  have hC := V.smooth
  unfold gain spatialCost fluctuationCost
  positivity

theorem amp_pos (V : System Ω) : 0 ≤ amplification V := by
  have := V.gap
  have hC := V.smooth
  have hd := V.contrast
  unfold amplification weightedCost spatialCost fluctuationCost sourceCost
  positivity

def D (i : ℕ) := amplification V * (1+s.peakMean i * s.F i)
def meanA (i : ℕ) (t : ℝ) := average V.μ (s.a i t)
def meanB (i : ℕ) (t : ℝ) := average V.μ (s.b i t)
def injection (i : ℕ) := feedback V.x (s.T i) (s.z i) (s.p i) (s.qrow i) (s.meanA i) (s.meanB i)
def signal (i : ℕ) := ∫ t in (0:ℝ)..s.T i, s.injection i t
def remainder (i : ℕ) := s.U i - s.direct i - s.signal i

theorem estimate {i : ℕ} (hi : s.Ready i) :
    |s.remainder i| ≤ ‖V.ψ‖ * (6*s.D i*(gain V*s.I i) + 4*V.δ₀ *
      (s.peakMean i^2*(gain V*s.F i) + 2*s.D i*s.physical i)) := by
  let A := s.a i
  let B := s.b i
  let m := fun t => s.past i (s.T i-t)
  let r := fun t => fieldSize (A t) (B t)
  let H := fun t => gain V * s.G i t
  have hc : ContinuousOn H (Icc 0 (s.T i)) := continuousOn_const.mul (s.G_cont i)
  have ha : ContinuousOn A (Icc 0 (s.T i)) := (s.mild i).contA
  have hb : ContinuousOn B (Icc 0 (s.T i)) := (s.mild i).contB
  have hu : ContinuousOn r (Icc 0 (s.T i)) := ha.norm.sup hb.norm
  have e := s.experiment i
  have t := (s.time i).le
  have hm : ∀ t ∈ Icc 0 (s.T i), m t = s.m i t := by
    intro u h
    unfold m
    rw [s.past_eq i ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩,sub_sub_cancel]
  have ex : Experiment V.μ V.n V.C V.M V.ν V.x V.y (s.T i) (s.k i) (s.δ i)
      (s.f i) V.L V.P V.ψ A B (s.c i) (s.H i) m (s.z i) :=
    ⟨e.heat,e.eqn,e.green,e.traceA,e.traceB,e.meanCont.congr hm,e.modeCont,
      fun u h => (hm u (Ioo_subset_Icc_self h)).trans (e.mean u h),e.mode,
      (hm 0 (left_mem_Icc.mpr t)).trans e.traceMean,e.traceMode⟩
  have had : Adjoint (fun r => m (s.T i-r)) (s.p i) (s.qrow i) (V.y-V.x) := by
    simpa only [m,sub_sub_cancel] using s.dual i
  have hp (u : ℝ) (_ : 0 ≤ u) : 0 ≤ m (s.T i-u) := by
    simpa only [m,sub_sub_cancel] using (s.past_range i u).1
  have hz := (s.mild i).deviation e.heat V.dim V.smooth V.growth (s.rate i)
    V.gap V.slow.le V.order (s.size i) hi.mix hi.rem
    (by simpa [moment] using V.centered) (s.mean_pos i) hi.cap hi.tube
    (fun _ h => (s.mild i).meanMajorizes h)
  have hw (u : ℝ) (h : u ∈ Ioo 0 (s.T i)) :
      exp (V.x*u)*‖removeMean V.μ (A u)‖ ≤ s.D i ∧
      exp (V.x*u)*‖removeMean V.μ (B u)‖ ≤ s.D i := by
    have h' := Ioo_subset_Icc_self h
    have hm' := history_mono (s.G_cont i) (fun r _ => s.G_pos i r) V.x h'
      (right_mem_Icc.mpr t) h.2.le
    have hw' : weightedSize V.μ V.x A B u ≤ s.D i := by
      apply (hz u h').2.1.trans
      unfold D amplification
      dsimp only
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hm' (s.mean_pos i))) (amp_pos V)
    exact ⟨(mul_le_mul_of_nonneg_left (le_max_left _ _) (exp_pos _).le).trans hw',
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (exp_pos _).le).trans hw'⟩
  have hh := ex.return_estimate V.centered t had V.order hp ha hb hc (s.g_cont i) hu
    (s.size i) (fun u h => ⟨e.heat.peak V.smooth (s.rate i) (Ioo_subset_Icc_self h),
      (spatial_bounds V.μ e.heat V.dim V.smooth V.growth (s.rate i) V.gap hi.mix hi.rem
        (Ioo_subset_Icc_self h)).1⟩) hw
    (fun u h => (s.mild i).meanMajorizes (Ioo_subset_Icc_self h))
    (fun _ _ => ⟨le_max_left _ _,le_max_right _ _⟩)
  have hi' : (∫ t in (0:ℝ)..s.T i, H t) = gain V*s.I i := intervalIntegral.integral_const_mul _ _
  have hf : returnHistory V.x H (s.T i) = gain V*s.F i := by
    unfold F returnHistory H
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    ring
  rw [V.unit,mul_one,hi',hf] at hh
  have hu' : (∫ t in (0:ℝ)..s.T i, s.g i t*r t) ≤ s.physical i :=
    ((s.mild i).physical e.heat V.dim V.smooth V.growth (s.rate i)
      V.slow.le V.order (s.size i) t hi.cap hi.tube).2
  apply hh.trans
  have hD := mul_nonneg (amp_pos V) (add_nonneg zero_le_one (mul_nonneg (s.mean_pos i) (s.F_pos i)))
  have hδ := V.contrast
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hu' (mul_nonneg (by norm_num) hD))) (by positivity))) (norm_nonneg _)

end Series
end PlacementProofs

