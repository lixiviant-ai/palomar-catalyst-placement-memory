module
public import Placement.Return

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs

/-- The unforced part has an observation time that tends to infinity.
Use the exponential bound on the reversed histories only up to that time. -/
theorem homogeneous_limit {ν d : ℝ} {T : ℕ → ℝ} {A p q : ℕ → ℝ → ℝ}
    (hν : 0 < ν) (hd : 0 ≤ d) (ht : ∀ i, 0 ≤ T i) (hT : Tendsto T atTop atTop)
    (ha : ∀ i, Continuous (A i))
    (hb : ∀ i t, t ∈ Icc 0 (T i) → A i t ∈ Icc 0 (exp (-ν*t)))
    (hl : ∀ t > 0, Tendsto (fun i => A i t) atTop (𝓝 (gate ν (0-t))))
    (h : ∀ i, Adjoint (A i) (p i) (q i) d) :
    Tendsto (fun i => p i (T i)) atTop (𝓝 (reference hν hd 0).1) := by
  obtain ⟨P,Q,H⟩ := adjoint_exists ν 0 hd
  let E := fun i t => |A i t - gate ν (0-t)|
  have hc (i) : Continuous (E i) := by
    unfold E gate
    fun_prop (disch := intros; positivity)
  let F := fun i => (Ioc 0 (T i)).indicator (E i)
  have hi : Tendsto (fun i => ∫ t in (0:ℝ)..T i, E i t) atTop (𝓝 0) := by
    have hx (i) : (∫ t in (0:ℝ)..T i, E i t) = ∫ t in Ioi (0:ℝ), F i t := by
      rw [intervalIntegral.integral_of_le (ht i)]
      unfold F
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (show Ioc 0 (T i) ⊆ Ioi 0 from fun _ ht' => ht'.1)]
    simp_rw [hx]
    conv_rhs => rw [show (0:ℝ) = ∫ _ in Ioi (0:ℝ), (0:ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun t => exp (-ν*t))
      (fun i => ((hc i).measurable.indicator measurableSet_Ioc).aestronglyMeasurable)
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hν) 0) ?_ ?_
    · intro i
      filter_upwards with t
      by_cases hs : t ∈ Ioc 0 (T i)
      · have hg : gate ν (0-t) ≤ exp (-ν*t) := by
          unfold gate
          rw [zero_sub,mul_neg,exp_neg,div_le_iff₀ (by positivity)]
          field_simp
          linarith [exp_pos (-(ν*t))]
        have hu := hb i t ⟨hs.1.le,hs.2⟩
        simp only [F,indicator_of_mem hs,E,Real.norm_eq_abs,abs_abs]
        exact abs_sub_le_iff.mpr ⟨by linarith [hu.2,(gate_bounds ν (0-t)).1],
          by linarith [hu.1]⟩
      · simpa [F,hs] using (exp_pos (-ν*t)).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
      have hlim : Tendsto (fun i => E i t) atTop (𝓝 0) := by
        simpa [E] using ((hl t ht').sub_const (gate ν (0-t))).abs
      refine hlim.congr' ?_
      filter_upwards [hT.eventually (eventually_ge_atTop t)] with i hi'
      exact (indicator_of_mem (show t ∈ Ioc 0 (T i) from ⟨ht',hi'⟩) (E i)).symm
  have hs : Tendsto (fun i => (p i (T i),q i (T i)) - (P (T i),Q (T i))) atTop (𝓝 0) := by
    have hi' := hi.const_mul 4
    rw [mul_zero] at hi'
    refine squeeze_zero_norm (fun i => ?_) hi'
    rw [← dist_eq_norm]
    apply (dist_le_amplitude _ _).trans
    have hm := history_stability (ht i) hd (fun t ht' => (hb i t ht').1)
      (fun t _ => (gate_bounds ν (0-t)).1.le) (hc i)
      (f := fun r => (p i r,q i r)) (k := fun r => (P r,Q r))
      (fun t ht' => ((h i).2.2.1 t ht'.1).prodMk ((h i).2.2.2 t ht'.1))
      (fun t ht' => (H.2.2.1 t ht'.1).prodMk (H.2.2.2 t ht'.1))
      (by norm_num) reaction_bound (by simp [amplitude,H.1,H.2.1])
    simpa [E,(h i).1,(h i).2.1,H.1,H.2.1,show amplitude 0 = 0 by simp [amplitude]] using hm
  have hP : Tendsto (fun i => P (T i)) atTop (𝓝 (reference hν hd 0).1) := by
    have hn : Tendsto (fun i => 0 - T i) atTop atBot := by
      simpa only [Function.comp_def,zero_sub] using tendsto_neg_atTop_atBot.comp hT
    refine ((continuous_fst.tendsto _).comp ((trajectory_limit hν hd 0).comp hn)).congr' (Eventually.of_forall fun i => ?_)
    simpa [trajectory, Function.comp_def] using
      adjoint_pairing (ht i) H (propagate_solves ν (0-T i) hd (1,0))
  simpa [Function.comp_def] using ((continuous_fst.tendsto _).comp hs).add hP
end PlacementProofs


