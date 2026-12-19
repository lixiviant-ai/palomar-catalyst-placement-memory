module

public import Placement.Duhamel
public import Placement.History

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs

variable {T t ν d W σ : ℝ}

theorem ForcedDeposit.bound {X D U Z e q c : ℝ → ℝ}
    (h : ForcedDeposit X D U Z e q c σ ν d T)
    (hν : 0 < ν) (hs : |σ| ≤ 1) (hW : 0 ≤ W)
    (hu : ∀ r ∈ Ioo 0 t, 0 ≤ U t-U r ∧ U t-U r ≤ 1/ν)
    (hz : ∀ r ∈ Ioo 0 T, |Z r| ≤ W) (ht : t ∈ Icc 0 T) :
    |X t| ≤ ((1+2*(1/ν))*W)*meanMass ν d T + depositResidual (1/ν) T e q := by
  let Y := fun r => depositFactor σ (U t-U r)*(exp (-(ν*T))*exp (-(d*r))*Z r) +
      exp (-2*(U t-U r))*(e r+(U t-U r)*q r)
  let R := fun r => |e r|+(1/ν)*|q r|
  let A := ((1+2*(1/ν))*W)*exp (-(ν*T))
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

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {C M x y k δ δ₀ a₀ : ℝ} {L : C(Ω,ℝ) → C(Ω,ℝ)}
  {P S : ℝ → C(Ω,ℝ) → C(Ω,ℝ)} {ψ : C(Ω,ℝ)} {a b c : ℝ → C(Ω,ℝ)}
  {H : ℝ → Ω → ℝ} {m z : ℝ → ℝ}

theorem HeatData.meanSize (h : HeatData μ n C ν M T k P c H)
    (hC : 1 ≤ C) (hk : 0 < k) (ht : t ∈ Icc 0 T) :
    0 ≤ average μ (c t) ∧ average μ (c t) ≤ exp (ν*(t-T)) := by
  rw [← mass_of_nonneg μ _ (h.positive t ht)]
  refine ⟨integral_nonneg (fun _ => abs_nonneg _),?_⟩
  rcases ht.1.eq_or_lt with he | he
  · rw [← he,h.start]
    simp [massNorm,(exp_pos _).le]
  obtain ⟨g,hg,heq⟩ := h.sink t ⟨he,ht.2⟩
  obtain ⟨hi,hm,hp⟩ := h.heat t ⟨he,ht.2⟩
  exact (mild_comparison μ (exp_pos _) _ (h.positive t ht) hg hi hm heq (by positivity) hp).2

theorem Experiment.scaledModeBound (h : Experiment μ n C M ν x y T k δ a₀ L P ψ a b c H m z)
    (hn : 0 < n) (hC : 1 ≤ C) (hν : 0 < ν) (hk : 0 < k) (hM : 0 ≤ M)
    (hξ : 1 ≤ k*T) (hrem : heatRemainder n C ν T ≤ 1)
    (hψ : moment μ ψ 1 = 0) (ht : t ∈ Ioo 0 T) :
    |scaleMode ν T k t*z t| ≤ spatialCost n C ν M * ‖ψ‖ := by
  have hi := (spatial_bounds μ h.heat hn hC hν hk hM hξ hrem (Ioo_subset_Icc_self ht)).2
  let v := removeMean μ (c t)
  have hz : z t = moment μ ψ v := by
    rw [h.mode t ht]
    change _ = moment μ ψ (c t - _)
    rw [map_sub,map_smul,hψ,smul_zero,sub_zero]
  have hv : |moment μ ψ v| ≤ massNorm μ v * ‖ψ‖ := by
    rw [moment, ← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    rw [massNorm,← integral_mul_const]
    exact integral_mono (field_integrable μ (v*ψ)).norm ((field_integrable μ v).abs.mul_const _)
      (fun r => by rw [norm_mul,Real.norm_eq_abs]
                   exact mul_le_mul_of_nonneg_left (ψ.norm_coe_le_norm r) (abs_nonneg _))
  rw [abs_mul,scaleMode,abs_of_pos (by positivity : 0 < exp (k*t)/exp (ν*(t-T))), hz]
  apply (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_right hi
    (norm_nonneg _))) (by positivity : 0 ≤ exp (k*t)/exp (ν*(t-T)))).trans_eq
  rw [exp_neg]
  field_simp


theorem Experiment.exposureSegment (h : Experiment μ n C M ν x y T k δ a₀ L P ψ a b c H m z)
    (hT : 0 < T) (hν : 0 < ν) (ht : t ∈ Icc 0 T)
    {r : ℝ} (hr : r ∈ Icc 0 t) :
    let W := fun s => ∫ w in (0:ℝ)..s, m w
    0 ≤ W t - W r ∧ W t - W r ≤ exp (ν*(t-T))/ν := by
  intro W
  have hi := Icc_subset_Icc hr.1 ht.2
  have he : W t - W r = ∫ s in r..t, m s := by
    unfold W
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((h.meanCont.mono (Icc_subset_Icc le_rfl (hr.2.trans ht.2))).intervalIntegrable_of_Icc hr.1)
      ((h.meanCont.mono hi).intervalIntegrable_of_Icc hr.2),add_sub_cancel_left]
  rw [he]
  have hx (s : ℝ) (hs : s ∈ Ioo r t) : 0 ≤ m s ∧ m s ≤ exp (ν*(s-T)) := by
    exact h.mean_bounds hT (hi (Ioo_subset_Icc_self hs))
  have hm := (h.meanCont.mono hi).intervalIntegrable_of_Icc (μ := volume) hr.2
  constructor
  · simpa using intervalIntegral.integral_mono_on_of_le_Ioo hr.2
      (intervalIntegrable_const (c := (0:ℝ))) hm (fun s hs => (hx s hs).1)
  · apply (intervalIntegral.integral_mono_on_of_le_Ioo hr.2 hm
      (Continuous.intervalIntegrable (u := fun s => exp (ν*(s-T))) (by fun_prop) _ _)
      (fun s hs => (hx s hs).2)).trans
    have hf (s : ℝ) : HasDerivAt (fun y => exp (ν*(y-T))/ν) (exp (ν*(s-T))) s := by
      convert ((((hasDerivAt_id' s).sub_const T).const_mul ν).exp.div_const ν) using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hf s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact sub_le_self _ (by positivity)

def meanSup (μ : Measure Ω) [IsProbabilityMeasure μ] (a b : ℝ → C(Ω,ℝ)) (T : ℝ) :=
  sSup ((fun r => max |average μ (a r)| |average μ (b r)|) '' Icc 0 T)

theorem SubstrateMild.meanMax (h : SubstrateMild μ S M x y δ T ψ a b c) (ht : 0 ≤ T) :
    ∃ r ∈ Icc 0 T, meanSup μ a b T = max |average μ (a r)| |average μ (b r)| ∧
      ∀ t ∈ Icc 0 T, |average μ (a t)| ≤ meanSup μ a b T ∧ |average μ (b t)| ≤ meanSup μ a b T := by
  let w := fun t => max |average μ (a t)| |average μ (b t)|
  have hw : ContinuousOn w (Icc 0 T) :=
    ((testCLM μ 1).continuous.comp_continuousOn h.contA).abs.sup
      ((testCLM μ 1).continuous.comp_continuousOn h.contB).abs
  obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hw
  have he : meanSup μ a b T = w r := IsGreatest.csSup_eq
    (show IsGreatest (w '' Icc 0 T) (w r) from ⟨⟨r,hr,rfl⟩,by
      rintro _ ⟨u,hu,rfl⟩
      exact hmax hu⟩)
  refine ⟨r,hr,he,?_⟩
  intro t ht'
  rw [he]
  exact max_le_iff.mp (hmax ht')

theorem SubstrateMild.meanMajorizes (h : SubstrateMild μ S M x y δ T ψ a b c)
    (ht : t ∈ Icc 0 T) :
    |average μ (a t)| ≤ meanSup μ a b T ∧ |average μ (b t)| ≤ meanSup μ a b T := by
  obtain ⟨_,_,_,hu⟩ := h.meanMax (ht.1.trans ht.2)
  exact hu t ht

def residualSize (ν : ℝ) (e f : ℝ → ℝ) (t : ℝ) :=
  |e t| + |f t| + (1/ν)*|e t - f t|

theorem Experiment.meanControl_of_mode (h : Experiment μ n C M ν x y T k δ a₀ L P ψ a b c H m z)
    (hs : SubstrateMild μ S M x y δ T ψ a b c)
    (ht' : 0 < T) (hν : 0 < ν) (hW : 0 ≤ W)
    (hz : ∀ r ∈ Ioo 0 T, |scaleMode ν T k r*z r| ≤ W)
    (hψ : moment μ ψ 1 = 0)
    (he : ContinuousOn (fun t => errorA μ δ (a t) (b t) (c t) (freeField x ψ t)) (Icc 0 T))
    (hf : ContinuousOn (fun t => errorB μ δ (a t) (b t) (c t) (freeField x ψ t)) (Icc 0 T)) :
    let e := fun t => errorA μ δ (a t) (b t) (c t) (freeField x ψ t)
    let f := fun t => errorB μ δ (a t) (b t) (c t) (freeField x ψ t)
    meanSup μ a b T ≤ (1+2*(1/ν))*W*meanMass ν (x-ν+k) T +
      ∫ r in (0:ℝ)..T, residualSize ν e f r := by
  intro e f
  have ht := ht'.le
  obtain ⟨r,hr,hmax,_⟩ := hs.meanMax ht
  obtain ⟨h₁,h₂⟩ := h.forcedDeposit hψ ht hs.contA hs.contB he hf
  have hu (s : ℝ) (hs' : s ∈ Ioo 0 r) := h.exposureSegment ht' hν hr (Ioo_subset_Icc_self hs')
  have hb : exp (ν*(r-T))/ν ≤ 1/ν := div_le_div_of_nonneg_right
    (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hν.le (sub_nonpos.mpr hr.2))) hν.le
  have he' : ContinuousOn e (Icc 0 T) := he
  have hf' : ContinuousOn f (Icc 0 T) := hf
  have hR : ContinuousOn (residualSize ν e f) (Icc 0 T) := by unfold residualSize; fun_prop
  rw [hmax]
  apply max_le
  · apply (h₁.bound hν (by norm_num) hW
      (fun s hs' => ⟨(hu s hs').1,(hu s hs').2.trans hb⟩) hz hr).trans
    apply add_le_add le_rfl
    unfold depositResidual
    refine intervalIntegral.integral_mono_on ht
      (ContinuousOn.intervalIntegrable_of_Icc ht (by fun_prop))
      (hR.intervalIntegrable_of_Icc ht) ?_
    exact fun _ _ => add_le_add (le_add_of_nonneg_right (abs_nonneg _)) le_rfl
  · apply (h₂.bound hν (by norm_num) hW
      (fun s hs' => ⟨(hu s hs').1,(hu s hs').2.trans hb⟩) hz hr).trans
    apply add_le_add le_rfl
    unfold depositResidual
    refine intervalIntegral.integral_mono_on ht
      (ContinuousOn.intervalIntegrable_of_Icc ht (by fun_prop))
      (hR.intervalIntegrable_of_Icc ht) ?_
    exact fun _ _ => add_le_add (le_add_of_nonneg_left (abs_nonneg _)) le_rfl


theorem Experiment.meanControl (h : Experiment μ n C M ν x y T k δ a₀ L P ψ a b c H m z)
    (hs : SubstrateMild μ S M x y δ T ψ a b c)
    (hn : 0 < n) (hC : 1 ≤ C) (hν : 0 < ν) (hk : 0 < k) (hM : 0 ≤ M)
    (hξ : 1 ≤ k*T) (hrem : heatRemainder n C ν T ≤ 1)
    (hψ : moment μ ψ 1 = 0)
    (he : ContinuousOn (fun t => errorA μ δ (a t) (b t) (c t) (freeField x ψ t)) (Icc 0 T))
    (hf : ContinuousOn (fun t => errorB μ δ (a t) (b t) (c t) (freeField x ψ t)) (Icc 0 T)) :
    let e := fun t => errorA μ δ (a t) (b t) (c t) (freeField x ψ t)
    let f := fun t => errorB μ δ (a t) (b t) (c t) (freeField x ψ t)
    meanSup μ a b T ≤ (1+2*(1/ν))*(spatialCost n C ν M * ‖ψ‖)*meanMass ν (x-ν+k) T +
      ∫ r in (0:ℝ)..T, residualSize ν e f r := by
  exact h.meanControl_of_mode hs (pos_of_mul_pos_right (zero_lt_one.trans_le hξ) hk.le) hν
    (by unfold spatialCost fluctuationCost; positivity : 0 ≤ spatialCost n C ν M * ‖ψ‖)
    (fun _ ht => h.scaledModeBound hn hC hν hk hM hξ hrem hψ ht) hψ he hf

def physicalBudget (g : ℝ → ℝ) (δ₀ p B x T : ℝ) :=
  freeConstant δ₀ p * ((∫ r in (0:ℝ)..T, g r * exp (-(x*r))) +
    B * freeCost g x (freeConstant δ₀ p) B T)

def meanCost (ν δ₀ p : ℝ) := (1+1/ν)*(6+4*δ₀*((1+p)+1))

def feedbackCost (n : ℕ) (C ν M δ₀ p B x T k : ℝ) :=
  meanCost ν δ₀ p * (reinsertionCost (weightedCost n C ν M δ₀ p) B * B *
    (∫ r in (0:ℝ)..T, heatDecay n C ν T k r) +
    physicalBudget (heatCap n C ν T k) δ₀ p B x T)

def absorptionCost (n : ℕ) (C ν M δ₀ p B : ℝ) :=
  2 * ((1+2*(1/ν))*(spatialCost n C ν M*p) +
    meanCost ν δ₀ p * reinsertionCost (weightedCost n C ν M δ₀ p) B)

/-- Small physical error, weighted reinsertion, integration and absorption for
one experiment. The final bound supplies the input of all three growth regimes. -/
theorem Experiment.absorb_of_peak (h : Experiment μ n C M ν x y T k δ a₀ L P ψ a b c H m z)
    (hs : SubstrateMild μ S M x y δ T ψ a b c)
    (hC : 1 ≤ C) (hν : 0 < ν) (hk : 0 < k) (hM : 0 ≤ M)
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
    (hsmall : meanCost ν δ₀ ‖ψ‖ * (reinsertionCost (‖ψ‖ + M * (2+J) * sourceCost δ₀ (1+‖ψ‖)) B * B *
      (∫ r in (0:ℝ)..T, G r) + physicalBudget g δ₀ ‖ψ‖ B x T) ≤ 1/2) :
    let e := fun t => errorA μ δ (a t) (b t) (c t) (freeField x ψ t)
    let f := fun t => errorB μ δ (a t) (b t) (c t) (freeField x ψ t)
    let K := meanCost ν δ₀ ‖ψ‖
    let D := reinsertionCost (‖ψ‖ + M * (2+J) * sourceCost δ₀ (1+‖ψ‖)) B
    (∫ r in (0:ℝ)..T, residualSize ν e f r) ≤ K * (D * depositError g ν x T +
      meanSup μ a b T * (D*B*(∫ r in (0:ℝ)..T, G r) +
        physicalBudget g δ₀ ‖ψ‖ B x T)) ∧
    meanSup μ a b T ≤ 2 * ((1+2*(1/ν))*W*meanMass ν (x-ν+k) T + K*D*depositError g ν x T) := by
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
  have herr : ContinuousOn (residualSize ν e f) (Icc 0 T) :=
    (he.abs.add hf.abs).add (continuousOn_const.mul (he.sub hf).abs)
  have hpt (r : ℝ) (hr : r ∈ Icc 0 T) :
      residualSize ν e f r ≤ K * (exp (ν*(r-T)) * (exp (-(x*r)) * R r + A*U r)) := by
    have hr' : exp (-(x*r))*R r =
        fieldSize (removeMean μ (a r)-freeField x ψ r) (removeMean μ (b r)) := by
      unfold R weightedError
      rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]
    rw [hr']
    exact mean_residual (h.heat.positive r hr) (h.heat.meanSize hC hk hr).2
      (le_max_left _ _) (le_max_right _ _) (hs.meanMajorizes hr).2
      (le_max_left _ _) (le_max_right _ _) (hu r hr) hd hν
  have hi := mean_error_integral (R := R) hT hK hD hA hx hg
    hE hB hG
    hG' hU (fun r _ => hU' r) hdev
    (herr.intervalIntegrable_of_Icc hT) hpt
  have hbound := hi.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hphys.2) hA)) hK)
  refine ⟨hbound,?_⟩
  have hc := h.meanControl_of_mode hs ht' hν hW hz hψ he hf
  exact mean_absorption hA hc hbound hsmall

theorem Experiment.absorb (h : Experiment μ n C M ν x y T k δ a₀ L P ψ a b c H m z)
    (hs : SubstrateMild μ S M x y δ T ψ a b c)
    (hn : 0 < n) (hC : 1 ≤ C) (hν : 0 < ν) (hk : 0 < k) (hM : 0 ≤ M)
    (hx : 0 ≤ x) (hy : x ≤ y) (hd : |δ| ≤ δ₀)
    (hξ : 1 ≤ k*T) (hrem : heatRemainder n C ν T ≤ 1)
    (hψ : moment μ ψ 1 = 0)
    (he : ContinuousOn (fun t => errorA μ δ (a t) (b t) (c t) (freeField x ψ t)) (Icc 0 T))
    (hf : ContinuousOn (fun t => errorB μ δ (a t) (b t) (c t) (freeField x ψ t)) (Icc 0 T))
    {B : ℝ} (hB : (∫ r in (0:ℝ)..T, heatCap n C ν T k r) ≤ B)
    (htube : freeCost (heatCap n C ν T k) x (freeConstant δ₀ ‖ψ‖) B T < 1)
    (hsmall : feedbackCost n C ν M δ₀ ‖ψ‖ B x T k ≤ 1/2) :
    let g := heatCap n C ν T k
    let e := fun t => errorA μ δ (a t) (b t) (c t) (freeField x ψ t)
    let f := fun t => errorB μ δ (a t) (b t) (c t) (freeField x ψ t)
    let K := meanCost ν δ₀ ‖ψ‖
    let D := reinsertionCost (weightedCost n C ν M δ₀ ‖ψ‖) B
    (∫ r in (0:ℝ)..T, residualSize ν e f r) ≤ K * (D * depositError g ν x T +
      meanSup μ a b T * (D*B*(∫ r in (0:ℝ)..T, heatDecay n C ν T k r) +
        physicalBudget g δ₀ ‖ψ‖ B x T)) ∧
    meanSup μ a b T ≤ absorptionCost n C ν M δ₀ ‖ψ‖ B *
      (meanMass ν (x-ν+k) T + depositError g ν x T) := by
  intro g e f K D
  have hg := heatCap_continuous hn (zero_lt_one.trans_le hC) hν hk T
  have hp (r : ℝ) := (heatCap_range n (zero_le_one.trans hC) ν T hk.le r).1
  have hG : ContinuousOn (heatDecay n C ν T k) (Icc 0 T) := hg.mul (by fun_prop)
  have ht := pos_of_mul_pos_right (zero_lt_one.trans_le hξ) hk.le
  have hT := ht.le
  have hδ := (abs_nonneg _).trans hd
  have hB0 := (intervalIntegral.integral_nonneg hT (fun r _ => hp r)).trans hB
  have hK : 0 ≤ K := by unfold K meanCost; positivity
  have hD : 0 ≤ D := by
    unfold D reinsertionCost weightedCost spatialCost fluctuationCost sourceCost
    positivity
  have haux := h.absorb_of_peak hs hC hν hk hM hx hy hd ht
    (by unfold spatialCost fluctuationCost; positivity : 0 ≤ spatialCost n C ν M * ‖ψ‖)
    (fun _ hr => h.scaledModeBound hn hC hν hk hM hξ hrem hψ hr)
    hg (fun _ hr => h.heat.peak hC hk hr) (fun _ hr => heatCap_dominates n hC hν.le hk hr.2)
    hG (fun r _ => mul_nonneg (hp r) (exp_pos _).le)
    (by unfold spatialCost fluctuationCost; positivity : 0 ≤ spatialCost n C ν M)
    (fun _ hr => (spatial_bounds μ h.heat hn hC hν hk hM hξ hrem hr).1)
    hψ he hf hB htube hsmall
  refine ⟨haux.1,haux.2.trans ?_⟩
  change 2 * ((1+2*(1/ν))*(spatialCost n C ν M*‖ψ‖)*meanMass ν (x-ν+k) T +
    K*D*depositError g ν x T) ≤ _
  have hmass : 0 ≤ meanMass ν (x-ν+k) T :=
    mul_nonneg (exp_pos _).le (intervalIntegral.integral_nonneg hT (fun _ _ => (exp_pos _).le))
  have hj : 0 ≤ depositError g ν x T := mul_nonneg (exp_pos _).le
    (intervalIntegral.integral_nonneg hT (fun r hr => mul_nonneg (exp_pos _).le
      (intervalIntegral.integral_nonneg hr.1 (fun s _ => hp s))))
  have hz : 0 ≤ (1+2*(1/ν))*(spatialCost n C ν M*‖ψ‖) := by
    unfold spatialCost fluctuationCost
    positivity
  change _ ≤ 2 * ((1+2*(1/ν))*(spatialCost n C ν M*‖ψ‖) + K*D) * _
  linarith only [mul_nonneg hz hj,mul_nonneg (mul_nonneg hK hD) hmass]

end PlacementProofs
end




