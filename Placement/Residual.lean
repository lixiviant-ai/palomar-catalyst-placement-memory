module
public import Placement.Vessel

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ψ a b c : C(Ω, ℝ)} {u v m δ U Z M g G : ℝ}

/-- Subtract the constant product before estimating. This avoids a factor
of exp(xT) multiplying an undamped spatial mean. -/
theorem product_moment (hψ : moment μ ψ 1 = 0)
    (hg : ‖c‖ ≤ g) (hG : ‖c - m • (1:C(Ω,ℝ))‖ ≤ G)
    (ha : ‖a - u • (1:C(Ω,ℝ))‖ ≤ Z) (hb : ‖b - v • (1:C(Ω,ℝ))‖ ≤ Z)
    (hu : |u| ≤ M) (hv : |v| ≤ M) (hu' : |u| ≤ U) (hb' : ‖b‖ ≤ U) :
    |moment μ ψ (c * (a*b))| ≤ ‖ψ‖ * (G*M^2 + 2*g*U*Z) := by
  let χ := c - m • (1:C(Ω,ℝ))
  let A := a - u • (1:C(Ω,ℝ))
  let B := b - v • (1:C(Ω,ℝ))
  have he : c*(a*b) = (m*u*v) • (1:C(Ω,ℝ)) +
      ((u*v) • χ + c*(A*b + u • B)) := by
    simp only [χ,A,B,Algebra.smul_def,map_mul]
    ring
  rw [he,map_add,map_smul,hψ,smul_zero,zero_add]
  apply (moment_bound μ ψ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_smul,Real.norm_eq_abs,abs_mul,pow_two,mul_comm G]
    exact mul_le_mul (mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu))
      hG (norm_nonneg _) (mul_self_nonneg _)
  · refine (norm_mul_le _ _).trans ?_
    have h1 : ‖A*b‖ ≤ Z*U := (norm_mul_le _ _).trans
      (mul_le_mul ha hb' (norm_nonneg _) ((norm_nonneg _).trans ha))
    have h2 : ‖u • B‖ ≤ U*Z := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hu' hb (norm_nonneg _) ((abs_nonneg _).trans hu')
    rw [show 2*g*U*Z = g*(Z*U+U*Z) by ring]
    exact mul_le_mul hg ((norm_add_le _ _).trans (add_le_add h1 h2))
      (norm_nonneg _) ((norm_nonneg _).trans hg)

/-- A common envelope for the two nonlinear residuals in (13). U controls
the absolute size, M the spatial means, and Z the fluctuations. -/
theorem readout_residual (hψ : moment μ ψ 1 = 0)
    (hg : ‖c‖ ≤ g) (hG : ‖c - m • (1:C(Ω,ℝ))‖ ≤ G)
    (ha : ‖a - u • (1:C(Ω,ℝ))‖ ≤ Z) (hb : ‖b - v • (1:C(Ω,ℝ))‖ ≤ Z)
    (hu : |u| ≤ M) (hv : |v| ≤ M) (hu' : |u| ≤ U) (hv' : |v| ≤ U) (hb' : ‖b‖ ≤ U) :
    |moment μ ψ (restA m u v δ a b c)| + |moment μ ψ (restB m u v δ a b c)| ≤
      ‖ψ‖ * (6*G*Z + 4*|δ| *(G*M^2 + 2*g*U*Z)) := by
  let χ := c - m • (1:C(Ω,ℝ))
  let A := a - u • (1:C(Ω,ℝ))
  let B := b - v • (1:C(Ω,ℝ))
  have hL (w : C(Ω,ℝ)) (hw : ‖w‖ ≤ Z) : |moment μ ψ (χ*w)| ≤ ‖ψ‖*(G*Z) :=
    (moment_bound μ ψ _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul hG hw (norm_nonneg _) ((norm_nonneg _).trans hG))) (norm_nonneg _))
  have hA := hL A ha
  have hB := hL B hb
  have h1 := product_moment hψ hg hG ha hb hu hv hu' hb'
  have h2 := product_moment hψ hg hG hb hb hv hv hv' hb'
  have ea : restA m u v δ a b c = -(χ*A) - χ*B - δ • (c*(a*b)) := by
    change χ*(-A-B) - _ = _
    ring
  have eb : restB m u v δ a b c = χ*A - (3:ℝ) • (χ*B) +
      δ • (c*(a*b) - (2:ℝ) • (c*(b*b))) := by
    simp only [χ,A,B,restB,Algebra.smul_def,map_ofNat]
    ring
  rw [ea,eb]
  simp only [map_sub,map_add,map_neg,map_smul,smul_eq_mul]
  refine (add_le_add (abs_sub _ _) (abs_add_le _ _)).trans ?_
  rw [abs_mul δ,abs_mul δ]
  have h3 := abs_sub (-moment μ ψ (χ*A)) (moment μ ψ (χ*B))
  have h4 := abs_sub (moment μ ψ (χ*A)) (3*moment μ ψ (χ*B))
  have h5 := abs_sub (moment μ ψ (c*(a*b))) (2*moment μ ψ (c*(b*b)))
  rw [abs_neg] at h3
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)] at h4
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h5
  linarith only [hA,hB,h3,h4,mul_le_mul_of_nonneg_left h5 (abs_nonneg δ),
    mul_le_mul_of_nonneg_left h1 (abs_nonneg δ),mul_le_mul_of_nonneg_left h2 (abs_nonneg δ)]

theorem average_product {E : ℝ} (hc : ∀ x, 0 ≤ c x) (he : average μ c ≤ E)
    (a : C(Ω,ℝ)) : |average μ (c*a)| ≤ E * ‖a‖ := by
  rw [average_eq,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hi := integral_mono (field_integrable μ (c*a)).norm
    ((field_integrable μ c).mul_const ‖a‖) (fun x => by
      rw [ContinuousMap.mul_apply,norm_mul,Real.norm_eq_abs (c x), abs_of_nonneg (hc x)]
      exact mul_le_mul_of_nonneg_left (a.norm_coe_le_norm x) (hc x))
  rw [integral_mul_const,← average_eq] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

def errorA (μ : Measure Ω) [IsProbabilityMeasure μ] (δ : ℝ)
    (a b c free : C(Ω,ℝ)) : ℝ :=
  average μ (c * (-((removeMean μ a - free) + removeMean μ b) - δ • (a*b)))

def errorB (μ : Measure Ω) [IsProbabilityMeasure μ] (δ : ℝ)
    (a b c free : C(Ω,ℝ)) : ℝ :=
  average μ (c * ((removeMean μ a - free) - 3*removeMean μ b + δ • (a*b-2*b^2)))

/-- Every quadratic term contains b. Its mean is at most M and its
fluctuation is bounded by the error from free diffusion. -/
theorem mean_residual {E R L δ₀ ν : ℝ} {free : C(Ω,ℝ)}
    (hc : ∀ x, 0 ≤ c x) (he : average μ c ≤ E)
    (ha : ‖removeMean μ a - free‖ ≤ R) (hb : ‖removeMean μ b‖ ≤ R)
    (hm : |average μ b| ≤ M) (hua : ‖a‖ ≤ U) (hub : ‖b‖ ≤ U)
    (hl : U ≤ L) (hd : |δ| ≤ δ₀) (hν : 0 < ν) :
    let e := errorA μ δ a b c free
    let f := errorB μ δ a b c free
    |e| + |f| + (1/ν) * |e-f| ≤
      ((1+1/ν)*(6+4*δ₀*(L+1))) * (E*(R+M*U)) := by
  intro e f
  have hE : 0 ≤ E := by
    rw [average_eq] at he
    exact (integral_nonneg hc).trans he
  have hR := (norm_nonneg _).trans hb
  have hM := (abs_nonneg _).trans hm
  have hU := (norm_nonneg _).trans hub
  have hL := hU.trans hl
  have hδ := (abs_nonneg _).trans hd
  have hbr : ‖b‖ ≤ R+M := by
    have ht := norm_add_le (removeMean μ b) (average μ b • (1:C(Ω,ℝ)))
    rw [show removeMean μ b + average μ b • (1:C(Ω,ℝ)) = b from sub_add_cancel _ _,
      norm_smul,Real.norm_eq_abs] at ht
    exact ht.trans (add_le_add hb ((mul_le_of_le_one_right (abs_nonneg _)
      unit_norm_bound).trans hm))
  have hprod (w : C(Ω,ℝ)) (hw : ‖w‖ ≤ U) :
      ‖w*b‖ ≤ L*R + M*U := by
    apply (norm_mul_le _ _).trans
    apply (mul_le_mul hw hbr (norm_nonneg _) hU).trans
    rw [mul_add, mul_comm U M]
    exact add_le_add (mul_le_mul_of_nonneg_right hl hR) le_rfl
  have he' : |e| ≤ E * (2*R + δ₀*(L*R+M*U)) := by
    apply (average_product hc he _).trans
    apply mul_le_mul_of_nonneg_left _ hE
    apply (norm_sub_le _ _).trans
    rw [norm_neg,norm_smul,Real.norm_eq_abs,two_mul]
    exact add_le_add ((norm_add_le _ _).trans (add_le_add ha hb))
      (mul_le_mul hd (hprod a hua) (norm_nonneg _) hδ)
  have hf' : |f| ≤ E * (4*R + δ₀*(3*(L*R+M*U))) := by
    apply (average_product hc he _).trans
    apply mul_le_mul_of_nonneg_left _ hE
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    apply add_le_add
    · apply (norm_sub_le _ _).trans
      rw [show (3:C(Ω,ℝ))*removeMean μ b = removeMean μ b + removeMean μ b +
          removeMean μ b by ring]
      have h3 := norm_add_le (removeMean μ b + removeMean μ b) (removeMean μ b)
      linarith only [ha,hb,h3,norm_add_le (removeMean μ b) (removeMean μ b)]
    · apply mul_le_mul hd _ (norm_nonneg _) hδ
      apply (norm_sub_le _ _).trans
      rw [pow_two,two_mul]
      linarith only [hprod a hua, hprod b hub, norm_add_le (b*b) (b*b)]
  have hboth : |e| + |f| ≤ (6+4*δ₀*(L+1)) * (E*(R+M*U)) := by
    linarith only [he',hf',show 0 ≤ E*M*U by positivity,
      show 0 ≤ E*δ₀*R by positivity,show 0 ≤ E*δ₀*L*M*U by positivity]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_sub e f)
    (show 0 ≤ 1/ν by positivity))).trans
  rw [← one_add_mul, mul_assoc (1+1/ν)]
  exact mul_le_mul_of_nonneg_left hboth (by positivity)

end PlacementProofs


