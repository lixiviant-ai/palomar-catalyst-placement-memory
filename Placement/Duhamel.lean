module
public import Placement.Mean

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
variable {δ δ₀ U V : ℝ}

/-- Lipschitz constant for both polynomial sources on the ball of radius U. -/
def sourceCost (δ₀ U : ℝ) := 4 + 6*δ₀*U

theorem source_difference {a b u v : C(Ω,ℝ)}
    (ha : ‖a‖ ≤ U) (hb : ‖b‖ ≤ U) (_hu : ‖u‖ ≤ U) (hv : ‖v‖ ≤ U)
    (hd : |δ| ≤ δ₀) (hx : ‖a-u‖ ≤ V) (hy : ‖b-v‖ ≤ V) :
    ‖sourceA δ a b - sourceA δ u v‖ ≤ sourceCost δ₀ U * V ∧
    ‖sourceB δ a b - sourceB δ u v‖ ≤ sourceCost δ₀ U * V := by
  have hm := (norm_nonneg _).trans ha
  have hw := (norm_nonneg _).trans hx
  have hp := (abs_nonneg _).trans hd
  have hprod (r s p q : C(Ω,ℝ)) (hr : ‖r‖ ≤ U) (hq : ‖q‖ ≤ U)
      (h₁ : ‖r-p‖ ≤ V) (h₂ : ‖s-q‖ ≤ V) : ‖r*s-p*q‖ ≤ 2*U*V := by
    rw [show r*s-p*q = r*(s-q)+(r-p)*q by ring]
    apply (norm_add_le _ _).trans
    exact (add_le_add ((norm_mul_le _ _).trans (mul_le_mul hr h₂ (norm_nonneg _) hm))
      ((norm_mul_le _ _).trans (mul_le_mul h₁ hq (norm_nonneg _) hw))).trans_eq (by ring)
  have h₁ := hprod a b u v ha hv hx hy
  have h₂ := hprod b b v v hb hv hy hy
  unfold sourceCost
  constructor
  · rw [show sourceA δ a b-sourceA δ u v = -((a-u)+(b-v))-δ • (a*b-u*v) by
      simp only [sourceA,smul_sub]; abel]
    apply (norm_sub_le _ _).trans
    rw [norm_neg,norm_smul,Real.norm_eq_abs]
    linarith only [hx,hy,norm_add_le (a-u) (b-v), mul_le_mul hd h₁ (norm_nonneg _) hp,
      show 0 ≤ δ₀*U*V by positivity, hw]
  · rw [show sourceB δ a b-sourceB δ u v = (a-u)-3*(b-v)+δ • ((a*b-u*v)-2*(b*b-v*v)) by
      simp only [sourceB,pow_two,smul_sub,mul_sub]; abel]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs]
    have hq : ‖a*b-u*v-2*(b*b-v*v)‖ ≤ 6*U*V := by
      apply (norm_sub_le _ _).trans
      rw [two_mul]
      linarith only [h₁,h₂,norm_add_le (b*b-v*v) (b*b-v*v)]
    apply (add_le_add (norm_sub_le _ _) (mul_le_mul hd hq (norm_nonneg _) hp)).trans
    rw [show (3:C(Ω,ℝ))*(b-v) = (b-v)+(b-v)+(b-v) by ring]
    linarith only [hx,hy,norm_add_le (b-v) (b-v), norm_add_le ((b-v)+(b-v)) (b-v)]

theorem source_size {a b : C(Ω,ℝ)} (ha : ‖a‖ ≤ U) (hb : ‖b‖ ≤ U)
    (hd : |δ| ≤ δ₀) (hx : ‖a‖ ≤ V) (hy : ‖b‖ ≤ V) :
    ‖sourceA δ a b‖ ≤ sourceCost δ₀ U * V ∧ ‖sourceB δ a b‖ ≤ sourceCost δ₀ U * V := by
  have h0 : ‖(0:C(Ω,ℝ))‖ ≤ U := norm_zero.le.trans ((norm_nonneg _).trans ha)
  simpa [sourceA,sourceB] using source_difference ha hb h0 h0 hd
    (by simpa using hx : ‖a-0‖ ≤ V) (by simpa using hy : ‖b-0‖ ≤ V)

variable [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {C M ν x y T k a₀ t : ℝ} {L : C(Ω,ℝ) → C(Ω,ℝ)}
  {P S : ℝ → C(Ω,ℝ) → C(Ω,ℝ)} {ψ : C(Ω,ℝ)} {a b c : ℝ → C(Ω,ℝ)}
  {H : ℝ → Ω → ℝ} {m z : ℝ → ℝ}

def fluctuating (μ : Measure Ω) [IsProbabilityMeasure μ] : C(Ω,ℝ) →L[ℝ] C(Ω,ℝ) :=
  (removeMean μ).mkContinuous 2 (removeMean_bound μ)

def fieldSize (a b : C(Ω,ℝ)) := max ‖a‖ ‖b‖

def physicalError (x : ℝ) (ψ : C(Ω,ℝ)) (a b : ℝ → C(Ω,ℝ)) (r : ℝ) :=
  fieldSize (a r - freeField x ψ r) (b r)

def weightedSize (μ : Measure Ω) [IsProbabilityMeasure μ] (x : ℝ)
    (a b : ℝ → C(Ω,ℝ)) (r : ℝ) :=
  exp (x*r) * fieldSize (removeMean μ (a r)) (removeMean μ (b r))

def weightedError (μ : Measure Ω) [IsProbabilityMeasure μ] (x : ℝ)
    (ψ : C(Ω,ℝ)) (a b : ℝ → C(Ω,ℝ)) (r : ℝ) :=
  exp (x*r) * fieldSize (removeMean μ (a r) - freeField x ψ r) (removeMean μ (b r))

/-- Full substrate heat propagator with the contraction and projected spectral
gap estimates. Its two Duhamel identities contain the actual nonlinear sources. -/
structure SubstrateMild (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : ℝ → C(Ω,ℝ) → C(Ω,ℝ)) (M x y δ T : ℝ) (ψ : C(Ω,ℝ))
    (a b c : ℝ → C(Ω,ℝ)) : Prop where
  contraction : ∀ s, 0 ≤ s → ∀ v, ‖S s v‖ ≤ ‖v‖
  gap : ∀ s, 0 ≤ s → ∀ v, ‖removeMean μ (S s v)‖ ≤ M * exp (-s) * ‖removeMean μ v‖
  contA : ContinuousOn a (Icc 0 T)
  contB : ContinuousOn b (Icc 0 T)
  intA : ∀ t ∈ Icc 0 T, IntervalIntegrable
    (fun r => S (x*(t-r)) (c r * sourceA δ (a r) (b r))) volume 0 t
  intB : ∀ t ∈ Icc 0 T, IntervalIntegrable
    (fun r => S (y*(t-r)) (c r * sourceB δ (a r) (b r))) volume 0 t
  first : ∀ t ∈ Icc 0 T, a t - freeField x ψ t =
    ∫ r in (0:ℝ)..t, S (x*(t-r)) (c r * sourceA δ (a r) (b r))
  second : ∀ t ∈ Icc 0 T, b t =
    ∫ r in (0:ℝ)..t, S (y*(t-r)) (c r * sourceB δ (a r) (b r))

theorem HeatData.peak (h : HeatData μ n C ν M T k P c H) (hC : 1 ≤ C) (hk : 0 < k)
    (ht : t ∈ Icc 0 T) : ‖c t‖ ≤ heatCap n C ν T k t := by
  rcases ht.1.eq_or_lt with he|he
  · rw [← he,h.start, norm_zero]
    exact (heatCap_range n (zero_le_one.trans hC) ν T hk.le 0).1
  have ht' : t ∈ Ioc 0 T := ⟨he,ht.2⟩
  obtain ⟨g,hg,heq⟩ := h.sink t ht'
  obtain ⟨hi,hm,hp⟩ := h.heat t ht'
  exact peak_le_heatCap he (h.cap t ht)
    (mild_comparison μ (exp_pos _) _ (h.positive t ht) hg hi hm heq (by positivity) hp).1 le_rfl


def freeConstant (δ₀ p : ℝ) := sourceCost δ₀ (1+p) * (1+p)

omit [MeasurableSpace Ω] [BorelSpace Ω] in
theorem field_size_free (x : ℝ) (ψ : C(Ω,ℝ)) (a b : ℝ → C(Ω,ℝ)) (r : ℝ) :
    fieldSize (a r) (b r) ≤ physicalError x ψ a b r + exp (-(x*r))*‖ψ‖ := by
  have ha := norm_add_le (a r-freeField x ψ r) (freeField x ψ r)
  rw [sub_add_cancel, freeField, norm_smul,Real.norm_of_nonneg (exp_pos _).le] at ha
  exact max_le (ha.trans (add_le_add (le_max_left _ _) le_rfl))
    (le_add_of_le_of_nonneg (le_max_right _ _) (by positivity))

theorem SubstrateMild.physical_of_peak (h : SubstrateMild μ S M x y δ T ψ a b c)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) (hc : ∀ r ∈ Icc 0 T, ‖c r‖ ≤ g r)
    (hx : 0 ≤ x) (hy : x ≤ y) (hd : |δ| ≤ δ₀)
    (hT : 0 ≤ T) {B : ℝ}
    (hB : (∫ r in (0:ℝ)..T, g r) ≤ B)
    (hs : freeCost g x (freeConstant δ₀ ‖ψ‖) B T < 1) :
    let K := freeConstant δ₀ ‖ψ‖
    (∀ t ∈ Icc 0 T, physicalError x ψ a b t ≤ freeCost g x K B T) ∧
    (∫ r in (0:ℝ)..T, g r * fieldSize (a r) (b r)) ≤
      K * ((∫ r in (0:ℝ)..T, g r * exp (-(x*r))) + B * freeCost g x K B T) := by
  intro K
  let D := physicalError x ψ a b
  have hδ := (abs_nonneg _).trans hd
  have hD : ContinuousOn D (Icc 0 T) := by
    have ha := h.contA
    have hb := h.contB
    unfold D physicalError fieldSize freeField
    fun_prop
  have h0 : D 0 = 0 := by
    have ha := h.first 0 (left_mem_Icc.mpr hT)
    have hb := h.second 0 (left_mem_Icc.mpr hT)
    unfold D physicalError fieldSize
    rw [ha,hb]
    simp
  have hp (r : ℝ) (hr : r ∈ Icc 0 T) := (norm_nonneg _).trans (hc r hr)
  have hu (r : ℝ) : fieldSize (a r) (b r) ≤ (1+‖ψ‖) * (exp (-(x*r)) + D r) := by
    have hz : 0 ≤ D r := (norm_nonneg _).trans (le_max_right _ _)
    apply (field_size_free x ψ a b r).trans
    change D r + _ ≤ _
    nlinarith [mul_nonneg (norm_nonneg ψ) hz,exp_pos (-(x*r))]
  have hK : 1+‖ψ‖ ≤ K := by
    apply le_mul_of_one_le_left (by positivity)
    unfold sourceCost
    linarith [show 0 ≤ 6*δ₀*(1+‖ψ‖) by positivity]
  have hK0 : 0 ≤ K := (by positivity : 0 ≤ 1+‖ψ‖).trans hK
  refine free_comparison hT hD h0 hg hp hK0 hB hs ?_
    (h.contA.norm.sup h.contB.norm)
    (fun r _ => (hu r).trans (mul_le_mul_of_nonneg_right hK (add_nonneg (exp_pos _).le
      ((norm_nonneg _).trans (le_max_right _ _)))))
  intro t ht htube
  let W := fun r => K * (g r * (exp (-(x*r))+D r))
  have hw : IntervalIntegrable W volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht.1 ((show ContinuousOn W (Icc 0 T) by
      unfold W; fun_prop).mono (Icc_subset_Icc le_rfl ht.2))
  have hsrc (r : ℝ) (hr : r ∈ Ioc 0 t) :
      ‖c r*sourceA δ (a r) (b r)‖ ≤ W r ∧ ‖c r*sourceB δ (a r) (b r)‖ ≤ W r := by
    have hv : fieldSize (a r) (b r) ≤ 1+‖ψ‖ := by
      exact (field_size_free x ψ a b r).trans (add_le_add (htube r ⟨hr.1.le,hr.2⟩)
        (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg hx hr.1.le)))))
    have h₁ := source_size ((le_max_left _ _).trans hv) ((le_max_right _ _).trans hv) hd
      ((le_max_left _ _).trans (hu r)) ((le_max_right _ _).trans (hu r))
    have aux (v : C(Ω,ℝ)) (hv' : ‖v‖ ≤ sourceCost δ₀ (1+‖ψ‖) *
        ((1+‖ψ‖)*(exp (-(x*r))+D r))) : ‖c r*v‖ ≤ W r :=
      (norm_mul_le _ _).trans ((mul_le_mul (hc r ⟨hr.1.le,hr.2.trans ht.2⟩)
        hv' (norm_nonneg _) (hp r ⟨hr.1.le,hr.2.trans ht.2⟩)).trans_eq (by unfold W K freeConstant; ring))
    exact ⟨aux _ h₁.1,aux _ h₁.2⟩
  change max ‖a t-freeField x ψ t‖ ‖b t‖ ≤ _
  rw [h.first t ht,h.second t ht, ← intervalIntegral.integral_const_mul]
  exact max_le (intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall
    fun r hr => (h.contraction _ (mul_nonneg hx (sub_nonneg.mpr hr.2)) _).trans (hsrc r hr).1) hw)
    (intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall
    fun r hr => (h.contraction _ (mul_nonneg (hx.trans hy) (sub_nonneg.mpr hr.2)) _).trans
      (hsrc r hr).2) hw)


theorem SubstrateMild.physical (h : SubstrateMild μ S M x y δ T ψ a b c)
    (hc : HeatData μ n C ν M T k P c H) (hn : 0 < n) (hC : 1 ≤ C)
    (hν : 0 < ν) (hk : 0 < k) (hx : 0 ≤ x) (hy : x ≤ y) (hd : |δ| ≤ δ₀)
    (hT : 0 ≤ T) {B : ℝ}
    (hB : (∫ r in (0:ℝ)..T, heatCap n C ν T k r) ≤ B)
    (hs : freeCost (heatCap n C ν T k) x (freeConstant δ₀ ‖ψ‖) B T < 1) :
    let K := freeConstant δ₀ ‖ψ‖
    let g := heatCap n C ν T k
    (∀ t ∈ Icc 0 T, physicalError x ψ a b t ≤ freeCost g x K B T) ∧
    (∫ r in (0:ℝ)..T, g r * fieldSize (a r) (b r)) ≤
      K * ((∫ r in (0:ℝ)..T, g r * exp (-(x*r))) + B * freeCost g x K B T) := by
  exact h.physical_of_peak (heatCap_continuous hn (zero_lt_one.trans_le hC) hν hk T)
    (fun r hr => hc.peak hC hk hr) hx hy hd hT hB hs

private theorem projected_size {a b c : C(Ω,ℝ)} {A D R g : ℝ}
    (hδ : |δ| ≤ δ₀) (ha : ‖a‖ ≤ U) (hb : ‖b‖ ≤ U)
    (hua : |average μ a| ≤ A) (hub : |average μ b| ≤ A)
    (hz : ‖removeMean μ a‖ ≤ V) (hw : ‖removeMean μ b‖ ≤ V)
    (hc : ‖c‖ ≤ g) (hd : ‖removeMean μ c‖ ≤ D * R) :
    let B := 2 * g * (sourceCost δ₀ U * V) + sourceCost δ₀ U * A * (D*R)
    ‖removeMean μ (c*sourceA δ a b)‖ ≤ B ∧ ‖removeMean μ (c*sourceB δ a b)‖ ≤ B := by
  intro B
  let u := average μ a • (1:C(Ω,ℝ))
  let v := average μ b • (1:C(Ω,ℝ))
  have hu : ‖u‖ ≤ |average μ a| := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) unit_norm_bound
  have hv : ‖v‖ ≤ |average μ b| := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) unit_norm_bound
  have hu' := hu.trans ((average_bound μ a).trans ha)
  have hv' := hv.trans ((average_bound μ b).trans hb)
  have h₁ := source_difference ha hb hu' hv' hδ hz hw
  have h₂ := source_size hu' hv' hδ (hu.trans hua) (hv.trans hub)
  have h₃ (r : C(Ω,ℝ)) (s : ℝ) (hr : ‖r-s • (1:C(Ω,ℝ))‖ ≤ sourceCost δ₀ U * V)
      (hs : ‖s • (1:C(Ω,ℝ))‖ ≤ sourceCost δ₀ U * A) :
      ‖removeMean μ (c*r)‖ ≤ B := by
    have hs' := (average_bound μ _).trans hs
    simp only [average,map_smul,moment_one,smul_eq_mul,mul_one] at hs'
    rw [show c*r = c*(r-s • (1:C(Ω,ℝ))) + s • c by
      rw [mul_sub,mul_smul_comm,mul_one,sub_add_cancel],map_add,map_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    apply add_le_add _ (mul_le_mul hs' hd (norm_nonneg _) ((abs_nonneg _).trans hs'))
    apply (removeMean_bound μ _).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul hc hr (norm_nonneg _) ((norm_nonneg _).trans hc))) (by norm_num)
  have e₁ : sourceA δ u v = sourceA δ (average μ a) (average μ b) • (1:C(Ω,ℝ)) := by
    ext
    simp [sourceA,u,v,mul_comm]
  have e₂ : sourceB δ u v = sourceB δ (average μ a) (average μ b) • (1:C(Ω,ℝ)) := by
    unfold sourceB
    rw [show (3:C(Ω,ℝ)) = 1+1+1 by ring, show (2:C(Ω,ℝ)) = 1+1 by ring]
    ext
    simp only [u,v,ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.mul_apply,
      ContinuousMap.smul_apply,ContinuousMap.one_apply,ContinuousMap.pow_apply,smul_eq_mul]
    ring
  rw [e₁,e₂] at h₁ h₂
  exact ⟨h₃ _ _ h₁.1 h₂.1,h₃ _ _ h₁.2 h₂.2⟩

/-- Substrate propagator after projecting out the average. The free
component does not occur in the integrand. -/
private theorem projected_duhamel {t j : ℝ} {f : ℝ → C(Ω,ℝ)} {D : ℝ → ℝ}
    (hgap : ∀ s, 0 ≤ s → ∀ v, ‖removeMean μ (S s v)‖ ≤ M * exp (-s) * ‖removeMean μ v‖)
    (hM : 0 ≤ M) (hx : 0 ≤ x) (hj : x ≤ j) (ht : 0 ≤ t)
    (hfi : IntervalIntegrable (fun r => S (j*(t-r)) (f r)) volume 0 t)
    (hi : IntervalIntegrable D volume 0 t)
    (hd : ∀ r ∈ Icc 0 t, M * (exp (x*r)*‖removeMean μ (f r)‖) ≤ D r) :
    exp (x*t) * ‖removeMean μ (∫ r in (0:ℝ)..t, S (j*(t-r)) (f r))‖ ≤
      ∫ r in (0:ℝ)..t, D r := by
  change exp (x*t) * ‖fluctuating μ _‖ ≤ _
  rw [← (fluctuating μ).intervalIntegral_comp_comm hfi]
  apply (mul_le_mul_iff_right₀ (exp_pos (-(x*t)))).mp
  rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le ht _ (hi.const_mul _)
  filter_upwards with r hr
  have hp := sub_nonneg.mpr hr.2
  apply (hgap _ (mul_nonneg (hx.trans hj) hp) _).trans
  calc
    _ ≤ M * exp (-(x*(t-r))) * ‖removeMean μ (f r)‖ := by
      gcongr
    _ = exp (-(x*t)) * (M * (exp (x*r)*‖removeMean μ (f r)‖)) := by
      rw [show -(x*(t-r)) = -(x*t)+x*r by ring,exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hd r ⟨hr.1.le,hr.2⟩) (exp_pos _).le


/-- Fixed bound independent of time, diffusion rate, and the initial placement. -/
def weightedCost (n : ℕ) (C ν M δ₀ p : ℝ) :=
  p + M * (2+spatialCost n C ν M) * sourceCost δ₀ (1+p)

theorem SubstrateMild.weighted_of_peak (h : SubstrateMild μ S M x y δ T ψ a b c)
    {g G : ℝ → ℝ} {J : ℝ} (hg : ContinuousOn g (Icc 0 T)) (hc : ∀ r ∈ Icc 0 T, ‖c r‖ ≤ g r)
    (hG : ContinuousOn G (Icc 0 T)) (hG0 : ∀ r ∈ Icc 0 T, 0 ≤ G r) (hJ : 0 ≤ J)
    (hχ : ∀ r ∈ Icc 0 T, ‖removeMean μ (c r)‖ ≤ J * G r) (hM : 0 ≤ M)
    (hx : 0 ≤ x) (hy : x ≤ y) (hd : |δ| ≤ δ₀)
    (hψ : moment μ 1 ψ = 0)
    {A B : ℝ} (hA : 0 ≤ A) (hB : (∫ r in (0:ℝ)..T, g r) ≤ B)
    (hm : ∀ r ∈ Icc 0 T, |average μ (a r)| ≤ A ∧ |average μ (b r)| ≤ A)
    (hu : ∀ r ∈ Icc 0 T, fieldSize (a r) (b r) ≤ 1+‖ψ‖) (ht : t ∈ Icc 0 T) :
    let K := ‖ψ‖ + M * (2+J) * sourceCost δ₀ (1+‖ψ‖)
    let F := returnHistory x G t
    weightedSize μ x a b t ≤ K * (1 + A*F) * exp (K*B) ∧
    weightedError μ x ψ a b t ≤ K * (A*F) +
      K * ((∫ r in (0:ℝ)..t, g r) + B*(A*F)) * K * exp (K*B) := by
  intro K F
  let D := weightedSize μ x a b
  let R := weightedError μ x ψ a b
  let L := sourceCost δ₀ (1+‖ψ‖)
  have hp (r : ℝ) (hr : r ∈ Icc 0 T) := (norm_nonneg _).trans (hc r hr)
  have hδ := (abs_nonneg _).trans hd
  have hL : 0 ≤ L := by unfold L sourceCost; positivity
  have hK1 : ‖ψ‖ ≤ K := le_add_of_nonneg_right (by change 0 ≤ M * (2+J) * L; positivity)
  have hK := (norm_nonneg ψ).trans hK1
  have hD : ContinuousOn D (Icc 0 T) := by
    have ha := (fluctuating μ).continuous.comp_continuousOn h.contA
    have hb := (fluctuating μ).continuous.comp_continuousOn h.contB
    exact (by fun_prop : ContinuousOn (fun r => exp (x*r)) (Icc 0 T)).mul (ha.norm.sup hb.norm)
  have hr (s : ℝ) (hs : s ∈ Icc 0 T) : R s ≤ K * (A * returnHistory x G s) +
      ∫ r in (0:ℝ)..s, K * g r * D r := by
    let W := fun r => K*A*(exp (x*r)*G r) + K*g r*D r
    have hi := Icc_subset_Icc (le_refl (0:ℝ)) hs.2
    have hw : IntervalIntegrable W volume 0 s :=
      ContinuousOn.intervalIntegrable_of_Icc hs.1 ((show ContinuousOn W (Icc 0 T)
        by unfold W; fun_prop).mono hi)
    have hq (r : ℝ) (hr' : r ∈ Icc 0 s) :
        M * (exp (x*r)*‖removeMean μ (c r*sourceA δ (a r) (b r))‖) ≤ W r ∧
        M * (exp (x*r)*‖removeMean μ (c r*sourceB δ (a r) (b r))‖) ≤ W r := by
      have hrT := hi hr'
      let V := fieldSize (removeMean μ (a r)) (removeMean μ (b r))
      have hv : 0 ≤ V := (norm_nonneg _).trans (le_max_left _ _)
      have hd' := projected_size hd ((le_max_left _ _).trans (hu r hrT))
        ((le_max_right _ _).trans (hu r hrT)) (hm r hrT).1 (hm r hrT).2
        (show ‖removeMean μ (a r)‖ ≤ V from le_max_left _ _) (le_max_right _ _)
        (hc r hrT) (hχ r hrT)
      have haux : M * (exp (x*r)*(2*g r*(L*V) + L*A*(J*G r))) ≤ W r := by
        have hk' : M * (2+J)*L ≤ K := le_add_of_nonneg_left (norm_nonneg _)
        have hx₁ : M*J*L ≤ K := le_trans (by gcongr; linarith) hk'
        have hx₂ : M*2*L ≤ K := le_trans (by gcongr; linarith) hk'
        change _ ≤ K*A*(exp (x*r)*G r) + K*g r*(exp (x*r)*V)
        calc
          _ = M*J*L*A*(exp (x*r)*G r) + M*2*L*g r*(exp (x*r)*V) := by ring
          _ ≤ _ := by have := hp r hrT; have := hG0 r hrT; gcongr
      exact ⟨(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd'.1
        (exp_pos _).le) hM).trans haux,(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        hd'.2 (exp_pos _).le) hM).trans haux⟩
    have hfree : removeMean μ (freeField x ψ s) = freeField x ψ s := by
      simp [removeMean,freeField,hψ]
    have hA' := projected_duhamel (f := fun r => c r * sourceA δ (a r) (b r))
      h.gap hM hx le_rfl hs.1 (h.intA s hs) hw (fun r hr' => (hq r hr').1)
    have hB' := projected_duhamel (f := fun r => c r * sourceB δ (a r) (b r))
      h.gap hM hx hy hs.1 (h.intB s hs) hw (fun r hr' => (hq r hr').2)
    rw [← h.first s hs,map_sub,hfree] at hA'
    rw [← h.second s hs] at hB'
    unfold R weightedError fieldSize
    rw [mul_max_of_nonneg _ _ (exp_pos _).le]
    apply (max_le hA' hB').trans_eq
    unfold W
    rw [intervalIntegral.integral_add
      ((show ContinuousOn (fun r => K*A*(exp (x*r)*G r)) (Icc 0 T) by fun_prop).mono hi
        |>.intervalIntegrable_of_Icc hs.1)
      ((show ContinuousOn (fun r => K*g r*D r) (Icc 0 T) by fun_prop).mono hi
        |>.intervalIntegrable_of_Icc hs.1),
      intervalIntegral.integral_const_mul, mul_assoc K A]
    rfl
  refine weighted_reinsertion (a := x) (D := D) (R := R) hD hg
    hp hG hG0 hK hA hB ?_ hr ht
  intro s hs
  have hu' : D s ≤ ‖ψ‖ + R s := by
    have haux : ‖removeMean μ (a s)‖ ≤ ‖freeField x ψ s‖ +
        ‖removeMean μ (a s) - freeField x ψ s‖ := by
      simpa using norm_add_le (freeField x ψ s) (removeMean μ (a s) - freeField x ψ s)
    have hu'' : fieldSize (removeMean μ (a s)) (removeMean μ (b s)) ≤
        ‖freeField x ψ s‖ + fieldSize (removeMean μ (a s) - freeField x ψ s) (removeMean μ (b s)) :=
      max_le (haux.trans (add_le_add le_rfl (le_max_left _ _)))
        (le_add_of_nonneg_of_le (norm_nonneg _) (le_max_right _ _))
    apply (mul_le_mul_of_nonneg_left hu'' (exp_pos (x*s)).le).trans_eq
    rw [mul_add,freeField,norm_smul,Real.norm_of_nonneg (exp_pos _).le,
      ← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
    rfl
  exact hu'.trans ((add_le_add hK1 (hr s hs)).trans_eq (by ring))


theorem SubstrateMild.weighted (h : SubstrateMild μ S M x y δ T ψ a b c)
    (hc : HeatData μ n C ν M T k P c H)
    (hn : 0 < n) (hC : 1 ≤ C) (hν : 0 < ν) (hk : 0 < k) (hM : 0 ≤ M)
    (hx : 0 ≤ x) (hy : x ≤ y) (hd : |δ| ≤ δ₀)
    (hξ : 1 ≤ k*T) (hrem : heatRemainder n C ν T ≤ 1)
    (hψ : moment μ 1 ψ = 0)
    {A B : ℝ} (hA : 0 ≤ A) (hB : (∫ r in (0:ℝ)..T, heatCap n C ν T k r) ≤ B)
    (hm : ∀ r ∈ Icc 0 T, |average μ (a r)| ≤ A ∧ |average μ (b r)| ≤ A)
    (hu : ∀ r ∈ Icc 0 T, fieldSize (a r) (b r) ≤ 1+‖ψ‖) (ht : t ∈ Icc 0 T) :
    let K := weightedCost n C ν M δ₀ ‖ψ‖
    let F := returnHistory x (heatDecay n C ν T k) t
    weightedSize μ x a b t ≤ K * (1 + A*F) * exp (K*B) ∧
    weightedError μ x ψ a b t ≤ K * (A*F) +
      K * (heatExposure n C ν T k t + B*(A*F)) * K * exp (K*B) := by
  have hg := heatCap_continuous hn (zero_lt_one.trans_le hC) hν hk T
  have hG : ContinuousOn (heatDecay n C ν T k) (Icc 0 T) := hg.mul (by fun_prop)
  exact h.weighted_of_peak hg (fun r hr => hc.peak hC hk hr) hG
    (fun r _ => mul_nonneg (heatCap_range n (zero_le_one.trans hC) ν T hk.le r).1 (exp_pos _).le)
    (by unfold spatialCost fluctuationCost; positivity : 0 ≤ spatialCost n C ν M)
    (fun r hr => (spatial_bounds μ hc hn hC hν hk hM hξ hrem hr).1)
    hM hx hy hd hψ hA hB hm hu ht

def reinsertionCost (K B : ℝ) := K + (1+B)*K*K*exp (K*B)

theorem SubstrateMild.deviation (h : SubstrateMild μ S M x y δ T ψ a b c)
    (hc : HeatData μ n C ν M T k P c H)
    (hn : 0 < n) (hC : 1 ≤ C) (hν : 0 < ν) (hk : 0 < k) (hM : 0 ≤ M)
    (hx : 0 ≤ x) (hy : x ≤ y) (hd : |δ| ≤ δ₀)
    (hξ : 1 ≤ k*T) (hrem : heatRemainder n C ν T ≤ 1)
    (hψ : moment μ 1 ψ = 0)
    {A B : ℝ} (hA : 0 ≤ A) (hB : (∫ r in (0:ℝ)..T, heatCap n C ν T k r) ≤ B)
    (hs : freeCost (heatCap n C ν T k) x (freeConstant δ₀ ‖ψ‖) B T < 1)
    (hm : ∀ r ∈ Icc 0 T, |average μ (a r)| ≤ A ∧ |average μ (b r)| ≤ A) :
    let K := weightedCost n C ν M δ₀ ‖ψ‖
    let F := returnHistory x (heatDecay n C ν T k)
    ∀ t ∈ Icc 0 T, fieldSize (a t) (b t) ≤ 1+‖ψ‖ ∧
      weightedSize μ x a b t ≤ K * (1 + A*F t) * exp (K*B) ∧
      weightedError μ x ψ a b t ≤ reinsertionCost K B * (heatExposure n C ν T k t + A*F t) := by
  intro K F t ht
  have hT := ht.1.trans ht.2
  have hf := h.physical hc hn hC hν hk hx hy hd hT hB hs
  have hu (r : ℝ) (hr : r ∈ Icc 0 T) : fieldSize (a r) (b r) ≤ 1+‖ψ‖ :=
    (field_size_free x ψ a b r).trans (add_le_add ((hf.1 r hr).trans hs.le)
      (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hx hr.1)))))
  have hδ := (abs_nonneg _).trans hd
  have hK : 0 ≤ K := by unfold K weightedCost spatialCost fluctuationCost sourceCost; positivity
  have hg (r : ℝ) := (heatCap_range n (zero_le_one.trans hC) ν T hk.le r).1
  have hB0 := (intervalIntegral.integral_nonneg hT (fun r _ => hg r)).trans hB
  have hu0 : 0 ≤ heatExposure n C ν T k t := intervalIntegral.integral_nonneg ht.1 (fun r _ => hg r)
  have hv0 : 0 ≤ F t := intervalIntegral.integral_nonneg ht.1
    (fun r _ => mul_nonneg (exp_pos _).le (mul_nonneg (hg r) (exp_pos _).le))
  have he := h.weighted hc hn hC hν hk hM hx hy hd hξ hrem hψ hA hB hm hu ht
  refine ⟨hu t ht,he.1,he.2.trans ?_⟩
  change K * (A*F t) + K * (heatExposure n C ν T k t+B*(A*F t)) * K * exp (K*B) ≤ _
  unfold reinsertionCost
  linarith only [show 0 ≤ K*heatExposure n C ν T k t by positivity,
    show 0 ≤ B*K*K*exp (K*B)*heatExposure n C ν T k t by positivity,
    show 0 ≤ K*K*exp (K*B)*A*F t by positivity]

end PlacementProofs
end


