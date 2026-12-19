module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace PlacementProofs
open Set Real

/-- Comparison for a damped scalar equation, including nonsmooth initial data.
A is an antiderivative of the damping rate on the open interval. -/
theorem damped_lower {T : ℝ} (hT : 0 ≤ T) {u A a b : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 T)) (hA : ContinuousOn A (Icc 0 T))
    (h0 : 0 ≤ u 0) (ha : ∀ t ∈ Ioo 0 T, HasDerivAt A (a t) t)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt u (b t) t)
    (hs : ∀ t ∈ Ioo 0 T, 0 ≤ b t + a t * u t) : 0 ≤ u T := by
  have hmono : MonotoneOn (fun t => exp (A t) * u t) (Icc 0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t =>
        exp (A t) * (b t + a t * u t)) (convex_Icc _ _) ((Real.continuous_exp.comp_continuousOn hA).mul hu)
    · rw [interior_Icc]
      intro t ht
      have h := ((ha t ht).exp.mul (hd t ht))
      rw [show exp (A t) * (b t + a t * u t) =
        exp (A t) * a t * u t + exp (A t) * b t by ring]
      exact h.hasDerivWithinAt
    · rw [interior_Icc]
      exact fun t ht => mul_nonneg (exp_pos _).le (hs t ht)
  have h := hmono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  exact nonneg_of_mul_nonneg_right ((mul_nonneg (exp_pos (A 0)).le h0).trans h) (exp_pos _)

/-- The forcing budget B bounds the error without any exponential loss. -/
theorem damped_error {T : ℝ} (hT : 0 ≤ T) {u A a b B g : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 T)) (hA : ContinuousOn A (Icc 0 T))
    (hB : ContinuousOn B (Icc 0 T)) (h0 : u 0 = 0) (hz : B 0 = 0)
    (ha : ∀ t ∈ Ioo 0 T, HasDerivAt A (a t) t)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt u (b t) t)
    (hg : ∀ t ∈ Ioo 0 T, HasDerivAt B (g t) t)
    (hpos : ∀ t ∈ Ioo 0 T, 0 ≤ a t * B t)
    (hs : ∀ t ∈ Ioo 0 T, |b t + a t * u t| ≤ g t) : |u T| ≤ B T := by
  have plus : 0 ≤ B T + u T := by
    apply damped_lower (u := fun t => B t + u t) (b := fun t => g t + b t)
      hT (hB.add hu) hA (by simp [hz,h0]) ha (fun t ht => (hg t ht).add (hd t ht))
    intro t ht
    linarith only [(abs_le.mp (hs t ht)).1, hpos t ht]
  have minus : 0 ≤ B T - u T := by
    apply damped_lower (u := fun t => B t - u t) (b := fun t => g t - b t)
      hT (hB.sub hu) hA (by simp [hz,h0]) ha (fun t ht => (hg t ht).sub (hd t ht))
    intro t ht
    linarith only [(abs_le.mp (hs t ht)).2, hpos t ht]
  exact abs_le.mpr ⟨by linarith, sub_nonneg.mp minus⟩


/-- A nonnegative variance pushes the mean below the spatially uniform
logistic trajectory. H is the reciprocal of the unsaturated growth curve.
B is any nonnegative primitive of an upper bound on ν H V. -/
theorem mean_loss {T ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν)
    {c f H V A B g : ℝ → ℝ}
    (cc : ContinuousOn c (Icc 0 T)) (cf : ContinuousOn f (Icc 0 T))
    (cH : ContinuousOn H (Icc 0 T)) (cA : ContinuousOn A (Icc 0 T))
    (cB : ContinuousOn B (Icc 0 T)) (h0 : f 0 = c 0) (hz : B 0 = 0)
    (hc : ∀ t ∈ Ioo 0 T, HasDerivAt c (ν*(c t*(1-c t)-V t)) t)
    (hf : ∀ t ∈ Ioo 0 T, HasDerivAt f (ν*f t*(1-f t)) t)
    (hH : ∀ t ∈ Ioo 0 T, HasDerivAt H (-ν*H t) t)
    (ha : ∀ t ∈ Ioo 0 T, HasDerivAt A (ν*(f t+c t)) t)
    (hg : ∀ t ∈ Ioo 0 T, HasDerivAt B (g t) t)
    (hp : ∀ t ∈ Ioo 0 T, 0 ≤ f t + c t ∧ 0 ≤ B t)
    (hv : ∀ t ∈ Ioo 0 T, 0 ≤ ν * H t * V t ∧ ν * H t * V t ≤ g t) :
    0 ≤ H T * (f T - c T) ∧ H T * (f T - c T) ≤ B T := by
  let u := fun t => H t * (f t - c t)
  let b := fun t => -ν*H t*(f t-c t) + H t*(ν*f t*(1-f t)-ν*(c t*(1-c t)-V t))
  have hd : ∀ t ∈ Ioo 0 T, HasDerivAt u (b t) t :=
    fun t ht => (hH t ht).mul ((hf t ht).sub (hc t ht))
  have key : ∀ t, b t + ν*(f t+c t) * u t = ν*H t*V t := by
    intro t
    dsimp [u,b]
    ring
  have hu : ContinuousOn u (Icc 0 T) := cH.mul (cf.sub cc)
  have hs : u 0 = 0 := by simp [u,h0]
  refine ⟨damped_lower hT hu cA hs.ge ha hd (fun t ht => ?_), ?_⟩
  · rw [key]
    exact (hv t ht).1
  · apply le_trans (le_abs_self (u T))
    refine damped_error hT hu cA cB hs hz ha hd hg (fun t ht => ?_) (fun t ht => ?_)
    · exact mul_nonneg (mul_nonneg hν (hp t ht).1) (hp t ht).2
    · rw [key, abs_of_nonneg (hv t ht).1]
      exact (hv t ht).2

/-- The normalized first harmonic uses H(t)=exp((k-ν)t)/ε.
This estimate retains its own diffusive scale even if k is large. -/
theorem mode_loss {T ν k f₁ : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν)
    {c z H V A B g : ℝ → ℝ}
    (cz : ContinuousOn z (Icc 0 T))
    (cH : ContinuousOn H (Icc 0 T)) (cA : ContinuousOn A (Icc 0 T))
    (cB : ContinuousOn B (Icc 0 T)) (h0 : H 0 * z 0 = f₁)
    (hz : B 0 = 0) (ha0 : A 0 = 0)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt z ((ν-k-2*ν*c t)*z t-ν*V t) t)
    (hH : ∀ t ∈ Ioo 0 T, HasDerivAt H ((k-ν)*H t) t)
    (ha : ∀ t ∈ Ioo 0 T, HasDerivAt A (2*ν*c t) t)
    (hg : ∀ t ∈ Ioo 0 T, HasDerivAt B (g t) t)
    (hp : ∀ t ∈ Ioo 0 T, 0 ≤ c t ∧ 0 ≤ B t)
    (hv : ∀ t ∈ Ioo 0 T, |ν * H t * V t| ≤ g t) :
    |H T * z T - f₁ * exp (-A T)| ≤ B T := by
  let u := fun t => H t * z t - f₁ * exp (-A t)
  let b := fun t => (k-ν)*H t*z t + H t*((ν-k-2*ν*c t)*z t-ν*V t) -
    f₁*(exp (-A t)*(-(2*ν*c t)))
  have hu : ContinuousOn u (Icc 0 T) :=
    (cH.mul cz).sub (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn cA.neg))
  have hs : u 0 = 0 := by simp [u,h0,ha0]
  have hb : ∀ t ∈ Ioo 0 T, HasDerivAt u (b t) t := by
    intro t ht
    exact ((hH t ht).mul (hd t ht)).sub ((ha t ht).neg.exp.const_mul f₁)
  refine damped_error hT hu cA cB hs hz ha hb hg (fun t ht => ?_) (fun t ht => ?_)
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hν) (hp t ht).1) (hp t ht).2
  · rw [show b t + 2*ν*c t*u t = -(ν*H t*V t) by dsimp [b,u]; ring, abs_neg]
    exact hv t ht

end PlacementProofs


