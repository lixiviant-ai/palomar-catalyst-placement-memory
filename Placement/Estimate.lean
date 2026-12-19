module
public import Placement.Readout

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {C M ν x y T k δ a₀ : ℝ} {L : C(Ω,ℝ) → C(Ω,ℝ)}
  {P : ℝ → C(Ω,ℝ) → C(Ω,ℝ)} {ψ : C(Ω,ℝ)} {a b c : ℝ → C(Ω,ℝ)}
  {H : ℝ → Ω → ℝ} {m z : ℝ → ℝ}

theorem readoutCost_bound {a b c : C(Ω,ℝ)} {m u v D δ₀ t : ℝ} {G g U : ℝ → ℝ}
    (hψ : moment μ ψ 1 = 0)
    (hg : ‖c‖ ≤ g t) (hG : ‖c - m • (1:C(Ω,ℝ))‖ ≤ G t)
    (ha : exp (x*t)*‖a - u • (1:C(Ω,ℝ))‖ ≤ D)
    (hb : exp (x*t)*‖b - v • (1:C(Ω,ℝ))‖ ≤ D)
    (hu : |u| ≤ M) (hv : |v| ≤ M)
    (hu' : |u| ≤ U t) (hv' : |v| ≤ U t) (hb' : ‖b‖ ≤ U t) (hd : |δ| ≤ δ₀) :
    exp (x*t) * (|moment μ ψ (restA m u v δ a b c)| +
      |moment μ ψ (restB m u v δ a b c)|) ≤ readoutCost x D M ‖ψ‖ δ₀ G g U t := by
  have he := exp_pos (x*t)
  have hs := readout_residual (δ := δ) hψ hg hG
    ((le_div_iff₀' he).mpr ha) ((le_div_iff₀' he).mpr hb) hu hv hu' hv' hb'
  apply (mul_le_mul_of_nonneg_left hs he.le).trans
  have h1 := (norm_nonneg _).trans hg
  have h2 := (norm_nonneg _).trans hG
  have h3 := (abs_nonneg _).trans hu'
  have h4 := (mul_nonneg he.le (norm_nonneg _)).trans ha
  unfold readoutCost
  calc
    _ = ‖ψ‖ * (6 * D * G t + 4 * |δ| * (M^2 * (exp (x*t)*G t) + 2*D * (g t*U t))) := by
      field_simp

    _ ≤ _ := by gcongr

/-- Finite-time inequality behind (13), with constants independent of
the contrast and of the seed. M₀ and D bound the two substrate means and
the two exponentially rescaled fluctuations, respectively. -/
theorem Experiment.return_estimate
    (h : Experiment μ n C M ν x y T k δ a₀ L P ψ a b c H m z)
    (hψ : moment μ ψ 1 = 0) (ht : 0 ≤ T) {p q G g U : ℝ → ℝ} {D M₀ δ₀ : ℝ}
    (had : Adjoint (fun r => m (T-r)) p q (y-x))
    (hxy : x ≤ y) (hm : ∀ r ≥ 0, 0 ≤ m (T-r))
    (ha : ContinuousOn a (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hG : ContinuousOn G (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hu : ContinuousOn U (Icc 0 T)) (hd : |δ| ≤ δ₀)
    (hs : ∀ t ∈ Ioo 0 T, ‖c t‖ ≤ g t ∧ ‖removeMean μ (c t)‖ ≤ G t)
    (hZ : ∀ t ∈ Ioo 0 T, exp (x*t)*‖removeMean μ (a t)‖ ≤ D ∧
      exp (x*t)*‖removeMean μ (b t)‖ ≤ D)
    (hM : ∀ t ∈ Ioo 0 T, |average μ (a t)| ≤ M₀ ∧ |average μ (b t)| ≤ M₀)
    (hU : ∀ t ∈ Ioo 0 T, ‖a t‖ ≤ U t ∧ ‖b t‖ ≤ U t) :
    |reading μ ψ x a T - p T * moment μ ψ ψ -
      ∫ t in (0:ℝ)..T, feedback x T z p q (fun r => average μ (a r))
        (fun r => average μ (b r)) t| ≤
      ‖ψ‖ * (6*D*(∫ r in (0:ℝ)..T, G r) + 4*δ₀ *
        (M₀^2 * returnHistory x G T + 2*D*(∫ r in (0:ℝ)..T, g r*U r))) := by
  rw [← readoutCost_integral ht hG hg hu]
  apply h.response_bound hψ ht had hxy hm ha hb
  · unfold readoutCost
    fun_prop
  intro t ht'
  rw [h.mean t ht']
  exact readoutCost_bound hψ (hs t ht').1 (hs t ht').2
    (hZ t ht').1 (hZ t ht').2 (hM t ht').1 (hM t ht').2
    ((average_bound μ _).trans (hU t ht').1) ((average_bound μ _).trans (hU t ht').2)
    (hU t ht').2 hd

/-- The residual stays negligible even if the mean feedback diverges.
The bounds on D and M F are relative to 1 + R, with no lower bound on R. -/
theorem readout_cost_vanish {R D M F I J err : ℕ → ℝ} {K δ₀ A B : ℝ}
    (hk : 0 ≤ K) (hd : 0 ≤ δ₀)
    (hp : ∀ᶠ i in atTop, 0 ≤ R i ∧ 0 ≤ M i ∧ 0 ≤ I i ∧ 0 ≤ J i)
    (hD : ∀ᶠ i in atTop, D i ≤ A * (1+R i))
    (hF : ∀ᶠ i in atTop, M i * F i ≤ B * (1+R i))
    (he : ∀ᶠ i in atTop, |err i| ≤ K * (6*D i*I i +
      4*δ₀*(M i^2*F i + 2*D i*J i)))
    (hi : Tendsto I atTop (𝓝 0)) (hj : Tendsto J atTop (𝓝 0))
    (hm : Tendsto M atTop (𝓝 0)) :
    Tendsto (fun i => err i/(1+R i)) atTop (𝓝 0) := by
  have hb := ((hi.const_mul (6*A)).add
    (((hm.mul_const B).add (hj.const_mul (2*A))).const_mul (4*δ₀))).const_mul K
  simp only [mul_zero, zero_mul, add_zero] at hb
  apply squeeze_zero_norm' _ hb
  filter_upwards [hp,hD,hF,he] with i h h1 h2 h3
  obtain ⟨hr,hM,hI,hJ⟩ := h
  have hr' : 0 < 1+R i := by positivity
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hr',div_le_iff₀ hr']
  refine h3.trans ?_
  change _ ≤ K * (6*A*I i + 4*δ₀*(M i*B + 2*A*J i)) * (1+R i)
  rw [mul_assoc K,add_mul,mul_assoc (4*δ₀),add_mul (M i*B)]
  apply mul_le_mul_of_nonneg_left _ hk
  apply add_le_add
  · linarith only [mul_le_mul_of_nonneg_right h1 hI]
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add
    · linarith only [mul_le_mul_of_nonneg_left h2 hM]
    · linarith only [mul_le_mul_of_nonneg_right h1 hJ]

end PlacementProofs


