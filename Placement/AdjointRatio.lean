module
public import Placement.Kernel

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace PlacementProofs

/-- Section 6. The cone makes division legitimate even at equal rates.
The ratio satisfies the scalar Riccati equation and recovers the whole row. -/
theorem adjoint_ratio {a p q : ℝ → ℝ} {d T : ℝ}
    (hd : 0 ≤ d) (ha : ∀ t ≥ 0, 0 < a t ∧ a t ≤ 1)
    (hc : Continuous a) (h : Adjoint a p q d) (hT : 0 ≤ T) :
    q 0 / p 0 = 0 ∧ q T / p T ∈ Ico (0 : ℝ) 1 ∧
    HasDerivAt (fun t => q t / p t) (a T * (1 - q T / p T)^2 - d * (q T / p T)) T ∧
    p T = exp (-(∫ t in (0 : ℝ)..T, a t * (1 + q t / p t))) := by
  have pos (t : ℝ) (ht : 0 ≤ t) : 0 < p t := by
    obtain ⟨h₁, h₂, _⟩ := adjoint_cone hd ha h ht
    exact lt_of_le_of_lt h₁ h₂
  obtain ⟨h₁, h₂, _⟩ := adjoint_cone hd ha h hT
  obtain ⟨p0, q0, hp, hq⟩ := h
  have hn := (pos T hT).ne'
  refine ⟨by simp [q0], ⟨div_nonneg h₁ (pos T hT).le, (div_lt_one (pos T hT)).mpr h₂⟩, ?_, ?_⟩
  · convert (hq T hT).div (hp T hT) hn using 1
    field_simp
    ring
  · let f (t : ℝ) := a t * (1 + q t / p t)
    have cf : ContinuousOn f (Icc 0 T) := by
      intro t ht
      exact ((hc.continuousAt).mul (continuousAt_const.add
        ((hq t ht.1).continuousAt.div (hp t ht.1).continuousAt
          (pos t ht.1).ne'))).continuousWithinAt
    have df (t : ℝ) (ht : t ∈ Icc 0 T) :
        HasDerivAt (fun x => -log (p x)) (f t) t := by
      have ht' := (pos t ht.1).ne'
      convert ((hp t ht.1).log ht').neg using 1
      unfold f
      field_simp
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => df t (by rwa [uIcc_of_le hT] at ht))
      (cf.intervalIntegrable_of_Icc hT)
    change p T = exp (-(∫ t in (0 : ℝ)..T, f t))
    rw [eq, p0, log_one, neg_zero, sub_zero, neg_neg, exp_log (pos T hT)]

end PlacementProofs
