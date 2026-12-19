module
public import Placement.Series

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

namespace Series
variable {V : System Ω} (s : Series V)

def past (i : ℕ) (r : ℝ) := s.m i (max 0 (min (s.T i) (s.T i-r)))

theorem past_cont (i : ℕ) : Continuous (s.past i) := by
  apply (s.experiment i).meanCont.comp_continuous
    (show Continuous (fun r => max 0 (min (s.T i) (s.T i-r))) by fun_prop)
  exact fun r => ⟨le_max_left _ _,max_le (s.time i).le (min_le_left _ _)⟩

theorem past_eq (i) {r : ℝ} (hr : r ∈ Icc 0 (s.T i)) :
    s.past i r = s.m i (s.T i-r) := by
  simp only [past,min_eq_right (sub_le_self _ hr.1),
    max_eq_right (sub_nonneg.mpr hr.2)]

theorem past_range (i : ℕ) (r : ℝ) : s.past i r ∈ Icc (0:ℝ) 1 := by
  have h := (s.experiment i).mean_bounds (s.time i) (t := max 0 (min (s.T i) (s.T i-r)))
    ⟨le_max_left _ _,max_le (s.time i).le (min_le_left _ _)⟩
  exact ⟨h.1,h.2.trans (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos V.growth.le
    (sub_nonpos.mpr (max_le (s.time i).le (min_le_left _ _)))))⟩

theorem past_lag {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => s.past i r) atTop (𝓝 (gate V.ν (0-r))) := by
  refine (vessel_lag V.dim V.smooth V.growth V.gap V.centered s.rate s.time s.grows
    s.mixing s.experiment hr.le).congr' ?_
  filter_upwards [s.grows.eventually (eventually_ge_atTop r)] with i hi
  exact (s.past_eq i ⟨hr.le,hi⟩).symm

def p (i : ℕ) := (actual_adjoint_exists (sub_nonneg.mpr V.order)
  (s.past_cont i) (s.past_range i)).choose

def qrow (i : ℕ) := (actual_adjoint_exists (sub_nonneg.mpr V.order)
  (s.past_cont i) (s.past_range i)).choose_spec.choose

theorem dual (i : ℕ) : Adjoint (s.past i) (s.p i) (s.qrow i) (V.y-V.x) :=
  (actual_adjoint_exists (sub_nonneg.mpr V.order)
    (s.past_cont i) (s.past_range i)).choose_spec.choose_spec

def direct (i : ℕ) := s.p i (s.T i)

def baseline (V : System Ω) := (reference V.growth (sub_nonneg.mpr V.order) 0).1

theorem direct_limit : Tendsto s.direct atTop (𝓝 (baseline V)) := by
  apply homogeneous_limit V.growth (sub_nonneg.mpr V.order) (fun i => (s.time i).le)
    s.grows s.past_cont _ (fun _ hr => s.past_lag hr) s.dual
  intro i t ht
  rw [s.past_eq i ht]
  have hx := (s.experiment i).mean_bounds (s.time i) (t := s.T i - t)
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  rwa [show V.ν*(s.T i-t-s.T i) = -V.ν*t by ring] at hx

theorem dual_unit (i : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    |s.p i r| ≤ 1 ∧ |s.qrow i r| ≤ 1 :=
  row_unit (sub_nonneg.mpr V.order) (fun t _ => (s.past_range i t).1) (s.dual i) hr

theorem G_cont (i) : ContinuousOn (s.G i) (Icc 0 (s.T i)) :=
  (s.g_cont i).mul (show ContinuousOn (fun r => exp (-(s.k i*r))) _ by fun_prop)

theorem G_pos (i t) : 0 ≤ s.G i t := mul_nonneg (s.g_pos i t) (exp_pos _).le

theorem I_pos (i) : 0 ≤ s.I i :=
  intervalIntegral.integral_nonneg (s.time i).le (fun r _ => s.G_pos i r)

theorem F_pos (i) : 0 ≤ s.F i :=
  intervalIntegral.integral_nonneg (s.time i).le
    (fun r _ => mul_nonneg (exp_pos _).le (s.G_pos i r))

end Series
end PlacementProofs
