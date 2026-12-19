module
public import Placement.After

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.After

/- The parameter T here is the observation horizon. The catalyst center
is T-s with s≤S. Use Λ=exp(ν*S), so that E≤Λ exp(ν*(r-T)). We leave
the initial catalyst traces out of this interface because they are not
normalized by the observation horizon. -/

variable {T t ν d W σ : ℝ}

theorem row_bound {Λ : ℝ} (hΛ : 0 < Λ) {X D U Z e q c : ℝ → ℝ}
    (h : ForcedDeposit X D U Z e q c σ ν d T)
    (hν : 0 < ν) (hs : |σ| ≤ 1) (hW : 0 ≤ W)
    (hu : ∀ r ∈ Ioo 0 t, 0 ≤ U t-U r ∧ U t-U r ≤ 1/(ν/Λ))
    (hz : ∀ r ∈ Ioo 0 T, |Z r| ≤ W) (ht : t ∈ Icc 0 T) :
    |X t| ≤ ((1+2*(1/(ν/Λ)))*W)*meanMass ν d T + depositResidual (1/(ν/Λ)) T e q := by
  let Y := fun r => depositFactor σ (U t-U r)*(exp (-(ν*T))*exp (-(d*r))*Z r) +
      exp (-2*(U t-U r))*(e r+(U t-U r)*q r)
  let R := fun r => |e r|+(1/(ν/Λ))*|q r|
  let A := ((1+2*(1/(ν/Λ)))*W)*exp (-(ν*T))
  let G := fun r => A*exp (-(d*r)) + R r
  have he := h.contE
  have hq := h.contQ
  have hU := h.contU
  have hZ := h.contZ
  have hX := h.contX
  have hD := h.contD
  have hY : ContinuousOn Y (Icc 0 T) := by unfold Y depositFactor; fun_prop
  have hR : ContinuousOn R (Icc 0 T) := by unfold R; fun_prop
  have hG : ContinuousOn G (Icc 0 T) := by unfold G; fun_prop
  have hi := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  have hy : (∫ r in (0:ℝ)..t, Y r) = X t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((show ContinuousOn (depositRow U X D t) (Icc 0 T) by unfold depositRow; fun_prop).mono hi)
      (fun r hr => depositRow_deriv (h.exposure r ⟨hr.1,hr.2.trans_le ht.2⟩)
        (h.coordinate r ⟨hr.1,hr.2.trans_le ht.2⟩) (h.difference r ⟨hr.1,hr.2.trans_le ht.2⟩) t)
      ((hY.mono hi).intervalIntegrable_of_Icc ht.1)]
    simp [depositRow,h.zero.1,h.zero.2]
  have ha : 0 ≤ A := by unfold A; positivity
  have hT := ht.1.trans ht.2
  rw [← hy,← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
  have hj : (∫ r in (0:ℝ)..t, ‖Y r‖) ≤ ∫ r in (0:ℝ)..t, G r := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo ht.1
      ((hY.norm.mono hi).intervalIntegrable_of_Icc ht.1)
      ((hG.mono hi).intervalIntegrable_of_Icc ht.1) ?_
    intro r hr
    obtain ⟨hv,hb⟩ := hu r hr
    unfold Y G R
    rw [Real.norm_eq_abs]
    apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_mul,abs_mul,abs_of_pos (mul_pos (exp_pos _) (exp_pos _))]
      exact (mul_le_mul (depositFactor_bound hs hv hb)
        (mul_le_mul_of_nonneg_left (hz r ⟨hr.1,hr.2.trans_le ht.2⟩) (by positivity))
        (by positivity) (by positivity)).trans_eq (by unfold A; ring)
    · rw [abs_mul,abs_of_pos (exp_pos _)]
      apply (mul_le_of_le_one_left (abs_nonneg _)
        (exp_le_one_iff.mpr (by linarith : -2*(U t-U r) ≤ 0))).trans
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg hv]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  apply hj.trans
  apply (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall fun r => by unfold G R; positivity)
    (hG.intervalIntegrable_of_Icc hT)).trans_eq
  unfold G
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (hR.intervalIntegrable_of_Icc hT),intervalIntegral.integral_const_mul]
  unfold A meanMass depositLength depositResidual R
  ring

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

structure Observation (ν x y T k δ Λ : ℝ)
    (L : C(Ω,ℝ) → C(Ω,ℝ))
    (ψ : C(Ω,ℝ)) (a b c : ℝ → C(Ω,ℝ))
    (m z : ℝ → ℝ) : Prop where
  cap : ∀ r ∈ Icc 0 T, ‖c r‖ ≤ 1
  positive : ∀ r ∈ Icc 0 T, ∀ w, 0 ≤ c r w
  comparison : ∀ r ∈ Icc 0 T, average μ (c r) ≤ Λ * exp (ν*(r-T))
  eqn : ∀ r ∈ Ioo 0 T, Dynamics L x y k ν δ r a b c
  green : ∀ r ∈ Ioo 0 T, ∀ v ∈ ({a r,b r,c r} : Set C(Ω,ℝ)),
    moment μ 1 (L v) = 0 ∧ moment μ ψ (L v) = -moment μ ψ v
  traceA : a 0 = ψ
  traceB : b 0 = 0
  meanCont : ContinuousOn m (Icc 0 T)
  modeCont : ContinuousOn z (Icc 0 T)
  mean : ∀ r ∈ Ioo 0 T, m r = moment μ 1 (c r)
  mode : ∀ r ∈ Ioo 0 T, z r = moment μ ψ (c r)


variable {μ} {M x y k δ δ₀ Λ : ℝ} {L : C(Ω,ℝ) → C(Ω,ℝ)}
  {S : ℝ → C(Ω,ℝ) → C(Ω,ℝ)} {ψ : C(Ω,ℝ)} {a b c : ℝ → C(Ω,ℝ)}
  {m z : ℝ → ℝ}

theorem Observation.meanTest (h : Observation μ ν x y T k δ Λ L ψ a b c m z)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    TestedAt (moment μ 1) 0 x y k ν δ (a t) (b t) (c t)
      (deriv a t) (deriv b t) (deriv c t) := by
  apply tested_equations μ (h.eqn t ht)
  all_goals rw [neg_zero, zero_mul]; exact (h.green t ht _ (by simp)).1

theorem Observation.modeTest (h : Observation μ ν x y T k δ Λ L ψ a b c m z)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    TestedAt (moment μ ψ) 1 x y k ν δ (a t) (b t) (c t)
      (deriv a t) (deriv b t) (deriv c t) := by
  apply tested_equations μ (h.eqn t ht)
  all_goals rw [neg_one_mul]; exact (h.green t ht _ (by simp)).2

theorem Observation.meanRates (h : Observation μ ν x y T k δ Λ L ψ a b c m z)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    let u := fun r => average μ (a r)
    let v := fun r => average μ (b r)
    let E := exp (-(ν*T)) * exp (-((x-ν+k)*t)) * (scaleMode ν T k t*z t)
    HasDerivAt u (-m t*(u t+v t)-E + errorA μ δ (a t) (b t) (c t) (freeField x ψ t)) t ∧
    HasDerivAt v (m t*(u t-3*v t)+E + errorB μ δ (a t) (b t) (c t) (freeField x ψ t)) t := by
  intro u v E
  have ha := test_deriv μ 1 (h.eqn t ht).first.differentiableAt.hasDerivAt
  have hb := test_deriv μ 1 (h.eqn t ht).second.differentiableAt.hasDerivAt
  obtain ⟨ea,eb⟩ := mean_equations _ (h.meanTest ht) ψ (exp (-(x*t)))
  have hi : moment μ 1 (c t*ψ) = z t := by rw [h.mode t ht]; simp [moment]
  rw [ea,hi,← h.mean t ht,scaled_injection x k ν T] at ha
  rw [eb,hi,← h.mean t ht,scaled_injection x k ν T] at hb
  exact ⟨ha,hb⟩

/-- Both coordinates of the deposited mean share the same difference
equation. The injection has opposite signs in the two coordinates. -/
theorem Observation.forcedDeposit (h : Observation μ ν x y T k δ Λ L ψ a b c m z)
    (hψ : moment μ ψ 1 = 0) (ht : 0 ≤ T)
    (ha : ContinuousOn a (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (he : ContinuousOn (fun t => errorA μ δ (a t) (b t) (c t) (freeField x ψ t)) (Icc 0 T))
    (hf : ContinuousOn (fun t => errorB μ δ (a t) (b t) (c t) (freeField x ψ t)) (Icc 0 T)) :
    let u := fun t => average μ (a t)
    let v := fun t => average μ (b t)
    let e := fun t => errorA μ δ (a t) (b t) (c t) (freeField x ψ t)
    let f := fun t => errorB μ δ (a t) (b t) (c t) (freeField x ψ t)
    let W := fun t => ∫ r in (0:ℝ)..t, m r
    let Z := fun t => scaleMode ν T k t * z t
    ForcedDeposit u (u-v) W Z e (e-f) m (-1) ν (x-ν+k) T ∧
    ForcedDeposit v (u-v) W Z f (e-f) m 1 ν (x-ν+k) T := by
  intro u v e f W Z
  have hu : ContinuousOn u (Icc 0 T) := (testCLM μ 1).continuous.comp_continuousOn ha
  have hv : ContinuousOn v (Icc 0 T) := (testCLM μ 1).continuous.comp_continuousOn hb
  have u0 : u 0 = 0 := by
    rw [show u 0 = moment μ 1 (a 0) from rfl,h.traceA]
    simpa [moment] using hψ
  have v0 : v 0 = 0 := by simp [v,average,h.traceB]
  have hw := intervalIntegral.continuousOn_primitive_interval'
    (h.meanCont.intervalIntegrable_of_Icc (μ := volume) ht) left_mem_uIcc
  rw [uIcc_of_le ht] at hw
  have hz : ContinuousOn Z (Icc 0 T) :=
    (continuous_iff_continuousAt.mpr (fun t => (scaleMode_deriv ν T k t).continuousAt)).continuousOn.mul h.modeCont
  have hd : ∀ r ∈ Ioo 0 T, HasDerivAt W (m r) r := by
    intro r hr
    have hmm := h.meanCont.mono Ioo_subset_Icc_self
    exact intervalIntegral.integral_hasDerivAt_right
      ((h.meanCont.mono (Icc_subset_Icc le_rfl hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
      (hmm.stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hmm.continuousAt (isOpen_Ioo.mem_nhds hr))
  have diff : ∀ r ∈ Ioo 0 T, HasDerivAt (u-v) (-2*m r*(u-v) r -
      2*(exp (-(ν*T))*exp (-((x-ν+k)*r))*Z r) + (e-f) r) r := by
    intro r hr
    obtain ⟨p,q⟩ := h.meanRates hr
    convert p.sub q using 1
    simp only [Pi.sub_apply,u,v,e,f,Z]
    ring
  refine ⟨⟨by simp [u0,v0],hu,hu.sub hv,hw,hz,he,he.sub hf,hd,?_,diff⟩,
    ⟨by simp [u0,v0],hv,hu.sub hv,hw,hz,hf,he.sub hf,hd,?_,diff⟩⟩
  · intro r hr
    convert (h.meanRates hr).1 using 1
    simp only [Pi.sub_apply,u,v,e,Z]
    ring
  · intro r hr
    convert (h.meanRates hr).2 using 1
    simp only [Pi.sub_apply,u,v,f,Z]
    ring

theorem Observation.error_continuity
    (h : Observation μ ν x y T k δ Λ L ψ a b c m z)
    (hψ : moment μ ψ 1 = 0)
    (ha : ContinuousOn a (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hc : ContinuousOn c (Ioc 0 T)) :
    ContinuousOn (fun t => errorA μ δ (a t) (b t) (c t) (freeField x ψ t)) (Icc 0 T) ∧
    ContinuousOn (fun t => errorB μ δ (a t) (b t) (c t) (freeField x ψ t)) (Icc 0 T) := by
  have hq := ((removeMean μ).mkContinuous 2 (removeMean_bound μ)).continuous
  have hu : ContinuousOn (fun t => removeMean μ (a t)) (Icc 0 T) := hq.comp_continuousOn ha
  have hv : ContinuousOn (fun t => removeMean μ (b t)) (Icc 0 T) := hq.comp_continuousOn hb
  have hw : ContinuousOn (freeField x ψ) (Icc 0 T) := by unfold freeField; fun_prop
  have hp : removeMean μ ψ = ψ := by
    have he : moment μ 1 ψ = 0 := by simpa [moment] using hψ
    change ψ - moment μ 1 ψ • (1:C(Ω,ℝ)) = ψ
    rw [he,zero_smul,sub_zero]
  have hav : Continuous (average μ) := (testCLM μ 1).continuous
  constructor
  · unfold errorA
    apply hav.comp_continuousOn
    apply product_trace _ _ hc h.cap
    · fun_prop
    · simp [h.traceA,h.traceB,hp,freeField]
  · unfold errorB
    apply hav.comp_continuousOn
    apply product_trace _ _ hc h.cap
    · fun_prop
    · simp [h.traceA,h.traceB,hp,freeField]
theorem Observation.segment (h : Observation μ ν x y T k δ Λ L ψ a b c m z)
    (hΛ : 0 < Λ) (hν : 0 < ν) (ht : t ∈ Icc 0 T)
    {r : ℝ} (hr : r ∈ Icc 0 t) :
    let W := fun s => ∫ w in (0:ℝ)..s, m w
    0 ≤ W t - W r ∧ W t - W r ≤ 1/(ν/Λ) := by
  intro W
  have hi := Icc_subset_Icc hr.1 ht.2
  have he : W t - W r = ∫ s in r..t, m s := by
    unfold W
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((h.meanCont.mono (Icc_subset_Icc le_rfl (hr.2.trans ht.2))).intervalIntegrable_of_Icc hr.1)
      ((h.meanCont.mono hi).intervalIntegrable_of_Icc hr.2),add_sub_cancel_left]
  rw [he]
  have hx (s : ℝ) (hs : s ∈ Ioo r t) : 0 ≤ m s ∧ m s ≤ Λ*exp (ν*(s-T)) := by
    rw [h.mean s ⟨hr.1.trans_lt hs.1,hs.2.trans_le ht.2⟩]
    have he := hi (Ioo_subset_Icc_self hs)
    refine ⟨?_,h.comparison s he⟩
    rw [← show average μ (c s) = moment μ 1 (c s) from rfl,average_eq]
    exact integral_nonneg (h.positive s he)
  have hm := (h.meanCont.mono hi).intervalIntegrable_of_Icc (μ := volume) hr.2
  constructor
  · simpa using intervalIntegral.integral_mono_on_of_le_Ioo hr.2
      (intervalIntegrable_const (c := (0:ℝ))) hm (fun s hs => (hx s hs).1)
  · apply (intervalIntegral.integral_mono_on_of_le_Ioo hr.2 hm
      (Continuous.intervalIntegrable (u := fun s => Λ*exp (ν*(s-T))) (by fun_prop) _ _)
      (fun s hs => (hx s hs).2)).trans
    have hf (s : ℝ) : HasDerivAt (fun y => exp (ν*(y-T))/ν) (exp (ν*(s-T))) s := by
      convert ((((hasDerivAt_id' s).sub_const T).const_mul ν).exp.div_const ν) using 1
      field_simp
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hf s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have h1 := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hν.le
      (sub_nonpos.mpr ht.2))
    apply (mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans
      (div_le_div_of_nonneg_right h1 hν.le)) hΛ.le).trans_eq
    field_simp


theorem Observation.meanControl_of_mode (h : Observation μ ν x y T k δ Λ L ψ a b c m z)
    (hs : SubstrateMild μ S M x y δ T ψ a b c)
    (hΛ : 0 < Λ) (ht' : 0 < T) (hν : 0 < ν) (hW : 0 ≤ W)
    (hz : ∀ r ∈ Ioo 0 T, |scaleMode ν T k r*z r| ≤ W)
    (hψ : moment μ ψ 1 = 0)
    (he : ContinuousOn (fun t => errorA μ δ (a t) (b t) (c t) (freeField x ψ t)) (Icc 0 T))
    (hf : ContinuousOn (fun t => errorB μ δ (a t) (b t) (c t) (freeField x ψ t)) (Icc 0 T)) :
    let e := fun t => errorA μ δ (a t) (b t) (c t) (freeField x ψ t)
    let f := fun t => errorB μ δ (a t) (b t) (c t) (freeField x ψ t)
    meanSup μ a b T ≤ (1+2*(1/(ν/Λ)))*W*meanMass ν (x-ν+k) T +
      ∫ r in (0:ℝ)..T, residualSize (ν/Λ) e f r := by
  intro e f
  have ht := ht'.le
  obtain ⟨r,hr,hmax,_⟩ := hs.meanMax ht
  obtain ⟨h₁,h₂⟩ := h.forcedDeposit hψ ht hs.contA hs.contB he hf
  have hu (s : ℝ) (hs' : s ∈ Ioo 0 r) := h.segment hΛ hν hr (Ioo_subset_Icc_self hs')
  have he' : ContinuousOn e (Icc 0 T) := he
  have hf' : ContinuousOn f (Icc 0 T) := hf
  have hR : ContinuousOn (residualSize (ν/Λ) e f) (Icc 0 T) := by unfold residualSize; fun_prop
  rw [hmax]
  apply max_le
  · apply (row_bound hΛ h₁ hν (by norm_num) hW
      hu hz hr).trans
    apply add_le_add le_rfl
    unfold depositResidual
    refine intervalIntegral.integral_mono_on ht
      (ContinuousOn.intervalIntegrable_of_Icc ht (by fun_prop))
      (hR.intervalIntegrable_of_Icc ht) ?_
    exact fun _ _ => add_le_add (le_add_of_nonneg_right (abs_nonneg _)) le_rfl
  · apply (row_bound hΛ h₂ hν (by norm_num) hW
      hu hz hr).trans
    apply add_le_add le_rfl
    unfold depositResidual
    refine intervalIntegral.integral_mono_on ht
      (ContinuousOn.intervalIntegrable_of_Icc ht (by fun_prop))
      (hR.intervalIntegrable_of_Icc ht) ?_
    exact fun _ _ => add_le_add (le_add_of_nonneg_left (abs_nonneg _)) le_rfl


theorem Observation.absorb_of_peak (h : Observation μ ν x y T k δ Λ L ψ a b c m z)
    (hs : SubstrateMild μ S M x y δ T ψ a b c)
    (hΛ : 0 < Λ) (hν : 0 < ν) (hM : 0 ≤ M)
    (hx : 0 ≤ x) (hy : x ≤ y) (hd : |δ| ≤ δ₀)
    (ht' : 0 < T) (hW : 0 ≤ W) (hz : ∀ r ∈ Ioo 0 T, |scaleMode ν T k r*z r| ≤ W)
    {g G : ℝ → ℝ} {J : ℝ} (hg : ContinuousOn g (Icc 0 T)) (hc : ∀ r ∈ Icc 0 T, ‖c r‖ ≤ g r)
    (hE : ∀ r ∈ Icc 0 T, exp (ν*(r-T)) ≤ g r)
    (hG : ContinuousOn G (Icc 0 T)) (hG' : ∀ r ∈ Icc 0 T, 0 ≤ G r) (hJ : 0 ≤ J)
    (hχ : ∀ r ∈ Icc 0 T, ‖removeMean μ (c r)‖ ≤ J * G r)
    (hψ : moment μ ψ 1 = 0)
    (he : ContinuousOn (fun t => errorA μ δ (a t) (b t) (c t) (freeField x ψ t)) (Icc 0 T))
    (hf : ContinuousOn (fun t => errorB μ δ (a t) (b t) (c t) (freeField x ψ t)) (Icc 0 T))
    {B : ℝ} (hB : (∫ r in (0:ℝ)..T, g r) ≤ B)
    (htube : freeCost g x (freeConstant δ₀ ‖ψ‖) B T < 1)
    (hsmall : (meanCost (ν/Λ) δ₀ ‖ψ‖ * Λ) * (reinsertionCost (‖ψ‖ + M * (2+J) * sourceCost δ₀ (1+‖ψ‖)) B * B *
      (∫ r in (0:ℝ)..T, G r) + physicalBudget g δ₀ ‖ψ‖ B x T) ≤ 1/2) :
    let e := fun t => errorA μ δ (a t) (b t) (c t) (freeField x ψ t)
    let f := fun t => errorB μ δ (a t) (b t) (c t) (freeField x ψ t)
    let K := (meanCost (ν/Λ) δ₀ ‖ψ‖ * Λ)
    let D := reinsertionCost (‖ψ‖ + M * (2+J) * sourceCost δ₀ (1+‖ψ‖)) B
    (∫ r in (0:ℝ)..T, residualSize (ν/Λ) e f r) ≤ K * (D * depositError g ν x T +
      meanSup μ a b T * (D*B*(∫ r in (0:ℝ)..T, G r) +
        physicalBudget g δ₀ ‖ψ‖ B x T)) ∧
    meanSup μ a b T ≤ 2 * ((1+2*(1/(ν/Λ)))*W*meanMass ν (x-ν+k) T + K*D*depositError g ν x T) := by
  intro e f K D
  let A := meanSup μ a b T
  let U := fun r => fieldSize (a r) (b r)
  let R := weightedError μ x ψ a b
  have hT := ht'.le
  have hA : 0 ≤ A := (abs_nonneg _).trans (hs.meanMajorizes (left_mem_Icc.mpr hT)).1
  have hδ := (abs_nonneg _).trans hd
  have hp (r : ℝ) (hr : r ∈ Icc 0 T) := (norm_nonneg _).trans (hc r hr)
  have hB0 := (intervalIntegral.integral_nonneg hT hp).trans hB
  have hK : 0 ≤ K := by unfold K meanCost; positivity
  have hD : 0 ≤ D := by
    unfold D reinsertionCost sourceCost
    positivity
  have hU : ContinuousOn U (Icc 0 T) := hs.contA.norm.sup hs.contB.norm
  have hU' (r : ℝ) : 0 ≤ U r := (norm_nonneg _).trans (le_max_left _ _)
  have hphys := hs.physical_of_peak hg hc hx hy hd hT hB htube
  have hu (r : ℝ) (hr : r ∈ Icc 0 T) : U r ≤ 1+‖ψ‖ :=
    (field_size_free x ψ a b r).trans (add_le_add ((hphys.1 r hr).trans htube.le)
      (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hx hr.1)))))
  have hdev (r : ℝ) (hr : r ∈ Icc 0 T) :
      R r ≤ D * ((∫ s in (0:ℝ)..r, g s) + A*returnHistory x G r) := by
    have hh := hs.weighted_of_peak hg hc hG hG' hJ hχ hM hx hy hd
      (by simpa [moment] using hψ) hA hB (fun _ hi => hs.meanMajorizes hi) hu hr
    let Q := ‖ψ‖ + M * (2+J) * sourceCost δ₀ (1+‖ψ‖)
    let I := ∫ s in (0:ℝ)..r, g s
    let F := returnHistory x G r
    have hQ : 0 ≤ Q := by unfold Q sourceCost; positivity
    have hI : 0 ≤ I := intervalIntegral.integral_nonneg hr.1 (fun s hi => hp s ⟨hi.1,hi.2.trans hr.2⟩)
    have hF : 0 ≤ F := intervalIntegral.integral_nonneg hr.1
      (fun s hi => mul_nonneg (exp_pos _).le (hG' s ⟨hi.1,hi.2.trans hr.2⟩))
    apply hh.2.trans
    change Q*(A*F)+Q*(I+B*(A*F))*Q*exp (Q*B) ≤ (Q+(1+B)*Q*Q*exp (Q*B))*(I+A*F)
    linarith only [show 0 ≤ Q*I by positivity, show 0 ≤ B*Q*Q*exp (Q*B)*I by positivity,
      show 0 ≤ Q*Q*exp (Q*B)*A*F by positivity]
  have herr : ContinuousOn (residualSize (ν/Λ) e f) (Icc 0 T) :=
    (he.abs.add hf.abs).add (continuousOn_const.mul (he.sub hf).abs)
  have hpt (r : ℝ) (hr : r ∈ Icc 0 T) :
      residualSize (ν/Λ) e f r ≤ K * (exp (ν*(r-T)) * (exp (-(x*r)) * R r + A*U r)) := by
    have hr' : exp (-(x*r))*R r =
        fieldSize (removeMean μ (a r)-freeField x ψ r) (removeMean μ (b r)) := by
      unfold R weightedError
      rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]
    rw [hr']
    have h' := mean_residual (h.positive r hr) (h.comparison r hr)
      (free := freeField x ψ r) (le_max_left _ _ : ‖removeMean μ (a r)-freeField x ψ r‖ ≤
        fieldSize (removeMean μ (a r)-freeField x ψ r) (removeMean μ (b r)))
      (le_max_right _ _) (hs.meanMajorizes hr).2
      (le_max_left _ _ : ‖a r‖ ≤ U r) (le_max_right _ _) (hu r hr) hd (div_pos hν hΛ)
    exact h'.trans_eq (by unfold K meanCost A U fieldSize; ring)
  have hi := mean_error_integral (R := R) hT hK hD hA hx hg
    hE hB hG
    hG' hU (fun r _ => hU' r) hdev
    (herr.intervalIntegrable_of_Icc hT) hpt
  have hbound := hi.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hphys.2) hA)) hK)
  refine ⟨hbound,?_⟩
  have hc := h.meanControl_of_mode hs hΛ ht' hν hW hz hψ he hf
  exact mean_absorption hA hc hbound hsmall

variable {B f P η : ℝ} {X D U Z e q j : ℝ → ℝ}

theorem window_deposit (hΛ : 0 < Λ) (hT : 0 < T) (hd : 0 ≤ d) (hν : 0 < ν)
    (hs : |σ| ≤ 1) (hf : |f| ≤ P)
    (h : ForcedDeposit X D U Z e q j σ ν d T)
    (hu : ∀ r ∈ Icc 0 T, 0 ≤ U r ∧ U r ≤ U T ∧ U r ≤ Λ * exp (ν*(r-T))/ν)
    (hB : U T ≤ B)
    (hz : ∀ r ∈ Icc 0 T, |Z r - f * exp (-(2*ν*U r))| ≤ η) :
    |X T / meanMass ν d T - depositFactor σ (U T)*f| ≤
      (1+2*B)*η + (depositSlope B ν P * Λ) * (2/ν/T) + depositResidual B T e q / meanMass ν d T := by
  let R := fun r => |e r| + B*|q r|
  let Y := fun r => depositFactor σ (U T-U r)*(exp (-(ν*T))*exp (-(d*r))*Z r) +
      exp (-2*(U T-U r))*(e r+(U T-U r)*q r)
  let W := fun r => exp (-(d*r))
  let E := fun r => exp (ν*(r-T))
  let H := depositSlope B ν P * Λ
  let A := (1+2*B)*η
  let L := depositFactor σ (U T)*f
  let ε := exp (-(ν*T))
  have hW : Continuous W := by unfold W; fun_prop
  have hE : Continuous E := by unfold E; fun_prop
  have he := h.contE
  have hq := h.contQ
  have hU := h.contU
  have hZ := h.contZ
  have hY : ContinuousOn Y (Icc 0 T) := by unfold Y depositFactor; fun_prop
  have hR : ContinuousOn R (Icc 0 T) := by unfold R; fun_prop
  have hε : 0 < ε := exp_pos _
  have hb := (hu T (right_mem_Icc.mpr hT.le)).1.trans hB
  have hp := (abs_nonneg _).trans hf
  have hH : 0 ≤ H := by unfold H depositSlope; positivity
  have hm : 0 < meanMass ν d T := mul_pos hε (deposit_positive hd hT)
  have hy : X T - meanMass ν d T * L = ∫ r in (0:ℝ)..T, Y r - (ε*L)*W r := by
    rw [intervalIntegral.integral_sub (hY.intervalIntegrable_of_Icc hT.le)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      deposit_identity hT.le h]
    change _ - (ε * depositLength d T) * L = _ - (ε*L) * depositLength d T
    rw [mul_right_comm ε]
  have hi : |X T - meanMass ν d T * L| ≤
      ∫ r in (0:ℝ)..T, (ε*A*W r + ε*H*(W r*E r)) + R r := by
    rw [hy, ← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hT.le
    · filter_upwards with r hr
      have hx : r ∈ Icc 0 T := ⟨hr.1.le,hr.2⟩
      obtain ⟨hr0,hr1,hr2⟩ := hu r hx
      have hv := sub_nonneg.mpr hr1
      have hv' : U T-U r ≤ U T := sub_le_self _ hr0
      have hmode := injection_error (z := Z r) (η := η) (u := U T) (v := U T-U r) (w := Λ*E r)
        hν hs hf hv hv' hB (by rw [sub_sub_cancel]; exact hr2)
        (by rw [sub_sub_cancel]; exact hz r hx)
      rw [Real.norm_eq_abs]
      change |Y r - (ε*L)*W r| ≤ _
      rw [show Y r - (ε*L)*W r =
        ε * W r * (depositFactor σ (U T-U r)*Z r-L) +
          exp (-2*(U T-U r))*(e r + (U T-U r)*q r) by unfold Y ε W; ring]
      apply (abs_add_le _ _).trans
      apply add_le_add
      · rw [abs_mul, abs_of_nonneg (mul_nonneg hε.le (exp_pos _).le)]
        exact (mul_le_mul_of_nonneg_left hmode (mul_nonneg hε.le (exp_pos _).le)).trans_eq
          (by unfold W A H; ring)
      · rw [abs_mul, abs_of_pos (exp_pos _)]
        apply (mul_le_of_le_one_left (abs_nonneg _)
          (exp_le_one_iff.mpr (by linarith : -2*(U T-U r) ≤ 0))).trans
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_of_nonneg hv]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hv'.trans hB) (abs_nonneg _))
    · exact ContinuousOn.intervalIntegrable_of_Icc hT.le (by fun_prop)
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (hR.intervalIntegrable_of_Icc hT.le),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
  change |X T / meanMass ν d T - L| ≤ A + H*(2/ν/T) + _
  rw [div_sub' hm.ne', abs_div, abs_of_pos hm, div_le_iff₀ hm]
  apply hi.trans
  rw [add_mul, div_mul_cancel₀ _ hm.ne']
  apply add_le_add _ le_rfl
  apply (add_le_add (le_refl (ε*A*∫ r in (0:ℝ)..T, W r))
    (mul_le_mul_of_nonneg_left (early_injection hd hT hν) (mul_nonneg hε.le hH))).trans_eq
  change ε*A*depositLength d T + ε*H*(2/ν/T*depositLength d T) =
    (A + H*(2/ν/T))*(ε*depositLength d T)
  ring




theorem shifted_length_limit {time shift rate : ℕ → ℝ} {s : ℝ}
    (hT : Tendsto time atTop atTop) (hs : Tendsto shift atTop (𝓝 s))
    (hd : ∀ i, 0 ≤ rate i) :
    Tendsto (fun i => depositLength (rate i) (time i+shift i) /
      depositLength (rate i) (time i)) atTop (𝓝 1) := by
  have hh := hT.atTop_add hs
  have hδ := (hs.abs.div_atTop hT).add (hs.abs.div_atTop hh)
  rw [zero_add] at hδ
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hδ
  filter_upwards [hT.eventually (eventually_gt_atTop 0),hh.eventually (eventually_gt_atTop 0)]
    with i ht hu
  change 0 < time i + shift i at hu
  rw [Real.norm_eq_abs]
  by_cases h : 0 ≤ shift i
  · apply le_add_of_le_of_nonneg _ (div_nonneg (abs_nonneg _) hu.le)
    rw [div_sub_one (deposit_positive (hd i) ht).ne',abs_of_nonneg (added_injection (hd i) ht h).1,
      abs_of_nonneg h]
    exact (added_injection (hd i) ht h).2
  · apply le_add_of_nonneg_of_le (div_nonneg (abs_nonneg _) ht.le)
    have h' := omitted_length (hd i) hu (add_le_of_nonpos_right (le_of_not_ge h))
    rw [abs_of_nonpos (le_of_not_ge h)]
    simpa only [sub_add_cancel_left] using h'

/-- Component of the mean evaluated at a moving horizon. The mode Z is
normalized at the original center, while the forced equation is expressed
in observation-time units. This accounts for both exponential factors. -/
theorem window_mean_limit {time shift rate coeff err : ℕ → ℝ} {s : ℝ}
    {Y diff acc mode rem remD cat : ℕ → ℝ → ℝ}
    (hν : 0 < ν) (hT : Tendsto time atTop atTop)
    (hs : Tendsto shift atTop (𝓝 s)) (hd : ∀ i, 0 ≤ rate i)
    (hf : ∀ i, |coeff i| ≤ P) (hσ : |σ| ≤ 1)
    (hΛ : 0 < Λ) (hA : ∀ i, exp (ν*shift i) ≤ Λ)
    (h : ∀ i, ForcedDeposit (Y i) (diff i) (acc i) (fun r => exp (ν*shift i)*mode i r)
      (rem i) (remD i) (cat i) σ ν (rate i) (time i+shift i))
    (hu : ∀ i r, r ∈ Icc 0 (time i+shift i) → 0 ≤ acc i r ∧
      acc i r ≤ acc i (time i+shift i) ∧ acc i r ≤ exp (ν*(r-time i))/ν)
    (hz : ∀ i r, r ∈ Icc 0 (time i+shift i) →
      |mode i r - coeff i * exp (-(2*ν*acc i r))| ≤ err i)
    (hacc : Tendsto (fun i => acc i (time i+shift i)) atTop (𝓝 (exposure ν s)))
    (herr : Tendsto err atTop (𝓝 0))
    (hrem : Tendsto (fun i => depositResidual (Λ/ν) (time i+shift i) (rem i) (remD i) /
      meanMass ν (rate i) (time i)) atTop (𝓝 0)) :
    Tendsto (fun i => Y i (time i+shift i) / meanMass ν (rate i) (time i) -
      depositFactor σ (exposure ν s)*coeff i) atTop (𝓝 0) := by
  let m := fun i => meanMass ν (rate i) (time i)
  let H := fun i => time i+shift i
  let M := fun i => meanMass ν (rate i) (H i)
  let w := fun i => exp (ν*shift i)
  let F := fun i => depositFactor σ (acc i (H i))
  have ht : Tendsto H atTop atTop := hT.atTop_add hs
  have hw : Tendsto w atTop (𝓝 (exp (ν*s))) := (continuous_exp.tendsto _).comp (hs.const_mul ν)
  have hm : Tendsto (fun i => M i / m i) atTop (𝓝 (exp (-(ν*s)))) := by
    have he := ((continuous_exp.tendsto _).comp (hs.const_mul ν).neg).mul
      (shifted_length_limit hT hs hd)
    rw [mul_one] at he
    refine he.congr fun i => ?_
    simp only [Function.comp_apply]
    unfold M m meanMass H
    rw [show -(ν*shift i) = -(ν*(time i+shift i)) - -(ν*time i) by ring, exp_sub]
    exact div_mul_div_comm _ _ _ _
  have hr := hrem.div hm (exp_pos _).ne'
  rw [zero_div] at hr
  have hdev : Tendsto (fun i => Y i (H i)/M i - F i*(w i*coeff i)) atTop (𝓝 0) := by
    have hb := (((hw.mul herr).const_mul (1+2*(Λ/ν))).add
      (((tendsto_const_nhds (x := 2/ν)).div_atTop ht).const_mul
      (depositSlope (Λ/ν) ν (Λ*P) * Λ))).add hr
    simp only [mul_zero, add_zero] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hT.eventually (eventually_gt_atTop 0),ht.eventually (eventually_gt_atTop 0)]
      with i hti hhi
    have hmi : 0 < m i := mul_pos (exp_pos _) (deposit_positive (hd i) hti)
    have hci : |w i*coeff i| ≤ Λ*P := by
      rw [abs_mul,abs_of_pos (exp_pos _)]
      exact mul_le_mul (hA i) (hf i) (abs_nonneg _) hΛ.le
    rw [Real.norm_eq_abs]
    change _ ≤ (1+2*(Λ/ν))*(w i*err i) + depositSlope (Λ/ν) ν (Λ*P)*Λ*(2/ν/H i) +
      (depositResidual (Λ/ν) (H i) (rem i) (remD i)/m i)/(M i/m i)
    rw [div_div_div_cancel_right₀ hmi.ne']
    refine window_deposit hΛ hhi (hd i) hν hσ hci (h i) ?_ ?_ ?_
    · intro r hr'
      obtain ⟨h₁,h₂,h₃⟩ := hu i r hr'
      refine ⟨h₁,h₂,h₃.trans (div_le_div_of_nonneg_right ?_ hν.le)⟩
      rw [show ν*(r-time i) = ν*shift i+ν*(r-H i) by unfold H; ring,exp_add]
      exact mul_le_mul_of_nonneg_right (hA i) (exp_pos _).le
    · have h' := (hu i _ (right_mem_Icc.mpr hhi.le)).2.2
      rw [add_sub_cancel_left] at h'
      exact h'.trans (div_le_div_of_nonneg_right (hA i) hν.le)
    · intro r hr'
      unfold w
      rw [mul_assoc,← mul_sub,abs_mul,abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hz i r hr') (exp_pos _).le
  have hc : Continuous (depositFactor σ) := by unfold depositFactor; fun_prop
  have hF : Tendsto F atTop (𝓝 (depositFactor σ (exposure ν s))) :=
    (hc.tendsto _).comp hacc
  have hscale := ((hm.mul hw).mul hF).sub_const (depositFactor σ (exposure ν s))
  rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne', one_mul, sub_self] at hscale
  have hz' : Tendsto (fun i => ((M i / m i * w i)*F i - depositFactor σ (exposure ν s)) *
      coeff i) atTop (𝓝 0) := by
    have hh := hscale.abs.mul_const P
    rw [abs_zero, zero_mul] at hh
    refine squeeze_zero_norm (fun i => ?_) hh
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)
  have hh := (hm.mul hdev).add hz'
  rw [mul_zero, add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hT.eventually (eventually_gt_atTop 0),ht.eventually (eventually_gt_atTop 0)]
    with i hti hhi
  have h1 : 0 < m i := mul_pos (exp_pos _) (deposit_positive (hd i) hti)
  have h2 : 0 < M i := mul_pos (exp_pos _) (deposit_positive (hd i) hhi)
  change _ = Y i (H i)/m i - _
  field_simp
  ring

end PlacementProofs.After
end


