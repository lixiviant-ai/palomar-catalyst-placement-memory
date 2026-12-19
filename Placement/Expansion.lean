module
public import Placement.Estimate
public import Placement.Boundary
public import Placement.History

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs

/-- A bounded discrepancy multiplied by R/(1+R) need only converge to
zero on sequences where R has a positive lower bound. -/
theorem weighted_return {R u : ℕ → ℝ} {C : ℝ}
    (hr : ∀ i, 0 ≤ R i) (hc : 0 < C)
    (hb : ∀ᶠ i in atTop, |u i| ≤ C)
    (hs : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ η, 0 < η → (∀ i, η ≤ R (φ i)) →
      Tendsto (fun i => u (φ i)) atTop (𝓝 0)) :
    Tendsto (fun i => R i*u i/(1+R i)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  by_contra h
  have hf : ∃ᶠ i in atTop, ε ≤ |R i*u i/(1+R i)| := by
    simpa only [Real.dist_eq,sub_zero,not_lt] using not_eventually.mp h
  obtain ⟨φ,hφ,hbad⟩ := extraction_forall_of_frequently
    (P := fun _ i => ε ≤ |R i*u i/(1+R i)| ∧ |u i| ≤ C)
    (fun _ => hf.and_eventually hb)
  have hrc (i) : ε ≤ R (φ i)*|u (φ i)|/(1+R (φ i)) := by
    have h₁ := (hbad i).1
    rwa [abs_div,abs_mul,abs_of_nonneg (hr _),
      abs_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (hr _))] at h₁
  have hm (i) : ε ≤ R (φ i)*|u (φ i)| := (hrc i).trans
    (div_le_self (mul_nonneg (hr _) (abs_nonneg _)) (le_add_of_nonneg_right (hr _)))
  have hl (i) : ε/C ≤ R (φ i) := (div_le_iff₀ hc).mpr
    ((hm i).trans (mul_le_mul_of_nonneg_left (hbad i).2 (hr _)))
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp (hs φ hφ _ (div_pos he hc) hl) ε he).exists
  rw [Real.dist_eq,sub_zero] at hj
  have htop := (le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (hr _))).mp (hrc j)
  linarith only [htop,he,mul_le_mul_of_nonneg_left hj.le (hr (φ j))]

theorem expansion_join {R U p F K : ℕ → ℝ} {Φ : ℝ}
    (hr : ∀ i, 0 ≤ R i) (hp : Tendsto p atTop (𝓝 Φ))
    (he : Tendsto (fun i => (U i-p i-R i*F i)/(1+R i)) atTop (𝓝 0))
    (hf : Tendsto (fun i => R i*(F i-K i)/(1+R i)) atTop (𝓝 0)) :
    Tendsto (fun i => (U i-Φ-K i*R i)/(1+R i)) atTop (𝓝 0) := by
  have hz : Tendsto (fun i => (p i-Φ)/(1+R i)) atTop (𝓝 0) := by
    have hh := (hp.sub_const Φ).abs
    rw [sub_self,abs_zero] at hh
    apply squeeze_zero_norm _ hh
    intro i
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (hr _))]
    exact div_le_self (abs_nonneg _) (le_add_of_nonneg_right (hr _))
  have h := (he.add hz).add hf
  rw [zero_add,zero_add] at h
  exact h.congr' (Eventually.of_forall fun i => by simp only [← add_div]; ring)

end PlacementProofs
