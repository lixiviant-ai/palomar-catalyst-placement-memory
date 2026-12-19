module
public import Placement.BiasReturn
public import Placement.Estimate
public import Placement.Absorb
public import Placement.Trace

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace PlacementProofs

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {m : Measure Ω} [IsProbabilityMeasure m]
  {ν x y T k η B L N δ₀ Φ : ℝ}

/-- One biased experiment. The continuous representative c₁ has the actual
initial trace, whereas c has the placeholder used by HeatData. Extend c₁
constantly to negative time for the reversed adjoint. -/
structure FastTrial (m : Measure Ω) [IsProbabilityMeasure m]
    (ν x y T k η B L δ₀ : ℝ) where
  n : ℕ
  C : ℝ
  M : ℝ
  δ : ℝ
  ψ : C(Ω,ℝ)
  a : ℝ → C(Ω,ℝ)
  b : ℝ → C(Ω,ℝ)
  c : ℝ → C(Ω,ℝ)
  c₁ : ℝ → C(Ω,ℝ)
  op : C(Ω,ℝ) → C(Ω,ℝ)
  S : ℝ → C(Ω,ℝ) → C(Ω,ℝ)
  P : ℝ → C(Ω,ℝ) → C(Ω,ℝ)
  full : ℝ → C(Ω,ℝ) →ₗ[ℝ] C(Ω,ℝ)
  profile : ℝ → Ω → ℝ
  run : BiasRun m full c₁ ψ ν T k η B L
  eq : ∀ t ∈ Ioc 0 T, c t = c₁ t
  past : ∀ t < 0, c₁ t = c₁ 0
  experiment : Experiment m n C M ν x y T k δ η op P ψ a b c profile
    (fun t => average m (c₁ t)) (fun t => moment m ψ (c₁ t))
  mild : SubstrateMild m S M x y δ T ψ a b c
  heatConst : 1 ≤ C
  kpos : 0 < k
  fast : ν ≤ x
  diff : x ≤ y
  contrast : |δ| ≤ δ₀

namespace FastTrial
variable (w : FastTrial m ν x y T k η B L δ₀)
def X (t : ℝ) := average m (w.a t)
def Y (t : ℝ) := average m (w.b t)
def A (r : ℝ) := average m (w.c₁ (T-r))
def Z (r : ℝ) := exp (k*(T-r))*moment m w.ψ (w.c₁ (T-r))/η
def coeff (r : ℝ) : ℝ × ℝ :=
  (w.X (T-r)/meanMass ν (x-ν+k) T/η,w.Y (T-r)/meanMass ν (x-ν+k) T/η)
def value := reading m w.ψ x w.a T
def errA (t : ℝ) := errorA m w.δ (w.a t) (w.b t) (w.c t) (freeField x w.ψ t)
def errB (t : ℝ) := errorB m w.δ (w.a t) (w.b t) (w.c t) (freeField x w.ψ t)
def total (t : ℝ) := fieldSize (w.a t) (w.b t)
def peak (ν T t : ℝ) := 2*exp (ν*(t-T))
def osc (B η ν T t : ℝ) := 4*B*η*exp (ν*(t-T))

/-- Four scalar budgets. They concern amplitudes and integrated errors,
not the shape, sign or value of the limiting return. -/
structure Budgets (N : ℝ) : Prop where
  mean : meanSup m w.a w.b T ≤ N*η*meanMass ν (x-ν+k) T
  residual : (∫ t in (0:ℝ)..T, residualSize ν w.errA w.errB t) ≤
    N*η^2*meanMass ν (x-ν+k) T
  fluct : ∀ t ∈ Ioo 0 T, weightedSize m x w.a w.b t ≤ N*η^2*returnScale (x-ν) T k
  weighted : (∫ t in (0:ℝ)..T, peak ν T t * w.total t) ≤ N*η

theorem cap {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖w.c t‖ ≤ peak ν T t ∧ ‖removeMean m (w.c t)‖ ≤ osc B η ν T t := by
  have h := w.run
  have hη := h.bias
  have hB := zero_lt_one.trans_le h.large
  rcases ht.1.eq_or_lt with he|he
  · rw [← he,w.experiment.heat.start,map_zero,norm_zero]
    unfold peak osc
    constructor <;> positivity
  have hh := (bias_shape h.heat h.nu h.time h.rate zero_le_one h.norm (by positivity)
    (by rw [abs_of_pos hη]; exact h.small) ht).1
  rw [w.eq t ⟨he,ht.2⟩]
  refine ⟨?_,h.fluctuation ht⟩
  have hE : exp (-ν*T) ≤ exp (ν*(t-T)) := exp_le_exp.mpr (by nlinarith [ht.1,h.nu])
  have hf : |flat ν T t| ≤ exp (ν*(t-T)) := by
    unfold flat
    have hp : 1 ≤ 1-exp (-ν*T)+exp (ν*(t-T)) := by linarith
    rw [abs_of_nonneg (div_nonneg (exp_pos _).le (zero_le_one.trans hp))]
    exact div_le_self (exp_pos _).le hp
  rw [abs_of_pos hη] at hh
  have hv := norm_add_le (w.c₁ t-flat ν T t • (1:C(Ω,ℝ))) (flat ν T t • (1:C(Ω,ℝ)))
  rw [sub_add_cancel,norm_smul,Real.norm_eq_abs] at hv
  apply (hv.trans (add_le_add hh
    ((mul_le_of_le_one_right (abs_nonneg _) unit_norm_bound).trans hf))).trans
  unfold peak
  linarith [exp_pos (ν*(t-T)),mul_lt_mul_of_pos_right h.small (exp_pos (ν*(t-T)))]

theorem a_cont : Continuous w.A := (testCLM m 1).continuous.comp
    (w.run.heat.cont.comp (continuous_const.sub continuous_id))

theorem a_range (r : ℝ) (hr : 0 ≤ r) : w.A r ∈ Icc 0 1 := by
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) : average m (w.c₁ t) ∈ Icc 0 1 := by
    have h := w.experiment.mean_bounds w.run.time ht
    exact ⟨h.1,h.2.trans (exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos w.run.nu.le (sub_nonpos.mpr ht.2)))⟩
  unfold A
  rcases lt_or_ge (T-r) 0 with ht|ht
  · rw [w.past _ ht]; exact hb 0 (left_mem_Icc.mpr w.run.time.le)
  exact hb _ ⟨ht,sub_le_self _ hr⟩

theorem adjoint : ∃ p q, Adjoint w.A p q (y-x) := by
  obtain ⟨p,q,h⟩ := actual_adjoint_exists (A := fun r => w.A (max r 0))
    (sub_nonneg.mpr w.diff) (w.a_cont.comp (continuous_id.max continuous_const))
    (fun r => w.a_range _ (le_max_right _ _))
  refine ⟨p,q,h.1,h.2.1,fun t ht => ?_,fun t ht => ?_⟩
  · simpa only [max_eq_left ht] using h.2.2.1 t ht
  · simpa only [max_eq_left ht] using h.2.2.2 t ht

theorem cost_cont :
    ContinuousOn w.errA (Icc 0 T) ∧ ContinuousOn w.errB (Icc 0 T) :=
  w.experiment.error_continuity w.run.orth w.mild.contA w.mild.contB
    (w.run.heat.cont.continuousOn.congr w.eq)

def meanTail (ν B L η H T : ℝ) :=
  earlyCost ν (biasCost B L*η^2 + 2*η) η*(2/ν/T)/η +
  2*H/T*(1+2/ν) + (4+4*(1/ν))*(exp (-ν*T)/ν)

def meanLead (ν N B : ℝ) := N + (4+4*(1/ν))*(4*B^2/ν)

include w in
theorem mass_pos : 0 < meanMass ν (x-ν+k) T :=
  mul_pos (exp_pos _) (deposit_positive (add_nonneg (sub_nonneg.mpr w.fast) w.kpos.le) w.run.time)

private theorem coordinate {f e : ℝ → ℝ} {σ H t : ℝ} (hw : w.Budgets N)
    (hσ : |σ| ≤ 1) (hη : η ≤ 1) (hH : 0 < H) (hT : 2*H < T) (ht : t ∈ Icc (T-H) T)
    (he : ContinuousOn e (Icc 0 T)) (he' : ∀ r, |e r| ≤ |w.errA r|+|w.errB r|)
    (hf : ForcedDeposit f (w.X-w.Y) (fun s => ∫ r in (0:ℝ)..s, average m (w.c₁ r))
      (fun r => scaleMode ν T k r * moment m w.ψ (w.c₁ r)) e (w.errA-w.errB)
      (fun r => average m (w.c₁ r)) σ ν (x-ν+k) T) :
    |f t / meanMass ν (x-ν+k) T / η - depositFactor σ (exposure ν (t-T))| ≤
      meanLead ν N B*η + meanTail ν B L η H T := by
  have hν := w.run.nu
  have hp := w.run.bias
  have ht' : 0 < t := by linarith [ht.1]
  have htT := ht.2
  have ht0 := w.run.time
  have h₁ := w.cost_cont.1
  have h₂ := w.cost_cont.2
  have hr : depositResidual (1/ν) t e (w.errA-w.errB) / meanMass ν (x-ν+k) T ≤ N*η^2 := by
    rw [div_le_iff₀ w.mass_pos]
    refine le_trans ?_ hw.residual
    have hc : ContinuousOn (residualSize ν w.errA w.errB) (Icc 0 T) := by
      unfold residualSize
      fun_prop
    apply le_trans _ (intervalIntegral.integral_mono_interval le_rfl ht'.le htT
      (Eventually.of_forall fun r => by unfold residualSize;positivity)
      (hc.intervalIntegrable_of_Icc ht0.le))
    have sub := Icc_subset_Icc (le_refl (0:ℝ)) htT
    have hcg : ContinuousOn (fun r => |e r| + 1/ν * |(w.errA-w.errB) r|) (Icc 0 T) := by
      simp only [Pi.sub_apply]
      fun_prop
    exact intervalIntegral.integral_mono_on ht'.le
      ((hcg.mono sub).intervalIntegrable_of_Icc ht'.le)
      ((hc.mono sub).intervalIntegrable_of_Icc ht'.le)
      (fun r _ => add_le_add (he' r) le_rfl)
  have hu (r : ℝ) (hr : r ∈ Icc 0 t) := w.experiment.exposureSegment
    ht0 hν (t := t) ⟨ht'.le,htT⟩ hr
  apply (w.run.mean_profile (add_nonneg (sub_nonneg.mpr w.fast) w.kpos.le) ht' htT hσ hf rfl
    (fun r hr => by
      have h₀ := w.experiment.exposureSegment ht0 hν
        (t := r) ⟨hr.1,hr.2.trans htT⟩ (left_mem_Icc.mpr hr.1)
      simp only [intervalIntegral.integral_same,sub_zero] at h₀
      exact ⟨h₀.1,sub_nonneg.mp (hu r hr).1,h₀.2⟩)).trans
  have hgap : (T-t)/t ≤ 2*H/T := by
    rw [div_le_div_iff₀ ht' ht0]
    nlinarith [mul_le_mul_of_nonneg_right (show T-t ≤ H by linarith [ht.1]) ht0.le,
      mul_le_mul_of_nonneg_left (show T ≤ 2*t by linarith [ht.1]) hH.le]
  apply le_trans (add_le_add
    (div_le_div_of_nonneg_right
      (add_le_add (add_le_add le_rfl hr) (mul_le_mul_of_nonneg_right hgap (by positivity))) hp.le)
    le_rfl)
  unfold meanLead meanTail
  rw [add_div,add_div,show N*η^2/η = N*η by field_simp,
    show 2*H/T*((1+2/ν)*η)/η = 2*H/T*(1+2/ν) by field_simp]
  have hb : (4+4*(1/ν))*(4*B^2*η^2/ν) ≤ (4+4*(1/ν))*(4*B^2/ν)*η := by
    rw [mul_assoc _ _ η,← mul_div_right_comm]
    gcongr
    nlinarith
  linarith

theorem mean_window {H t : ℝ} (hw : w.Budgets N) (hη : η ≤ 1)
    (hH : 0 < H) (hT : 2*H < T) (ht : t ∈ Icc (T-H) T) :
    dist (w.X t / meanMass ν (x-ν+k) T / η, w.Y t / meanMass ν (x-ν+k) T / η)
      (reactionFlow (exposure ν (t-T)) (reaction (1,0))) ≤
      meanLead ν N B*η + meanTail ν B L η H T := by
  obtain ⟨he,hf⟩ := w.cost_cont
  obtain ⟨hu,hv⟩ := w.experiment.forcedDeposit w.run.orth w.run.time.le
    w.mild.contA w.mild.contB he hf
  rw [depositFactor_flow,Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
  exact ⟨w.coordinate hw (by norm_num : |(-1:ℝ)| ≤ 1) hη hH hT ht he
    (fun _ => le_add_of_nonneg_right (abs_nonneg _)) hu,
    w.coordinate hw (by norm_num : |(1:ℝ)| ≤ 1) hη hH hT ht hf
    (fun _ => le_add_of_nonneg_left (abs_nonneg _)) hv⟩

def responseLead (B L N δ₀ : ℝ) := B * (6*N^2+4*δ₀*(N^3*exp L+2*N^2))

theorem response_residual {p q : ℝ → ℝ} (hw : w.Budgets N)
    (hN : 4*B/ν ≤ N) (hm : meanMass ν (x-ν+k) T ≤ 1)
    (had : Adjoint w.A p q (y-x)) :
    |(w.value-Φ)/returnScale (x-ν) T k -
      finiteReturn x k T (fun r => η*w.Z r) p q (fun r => η • w.coeff r)| ≤
      responseLead B L N δ₀*η^3 + (1+|Φ|)/returnScale (x-ν) T k := by
  let R := returnScale (x-ν) T k
  let G := osc B η ν T
  let D₀ := N*η^2*R
  let M₀ := meanSup m w.a w.b T
  have hν := w.run.nu
  have hη := w.run.bias
  have hT := w.run.time
  have hB := zero_lt_one.trans_le w.run.large
  have hδ := (abs_nonneg _).trans w.contrast
  have hR : 0 < R := returnScale_pos (sub_nonneg.mpr w.fast) hT w.kpos
  have hn : 0 ≤ N := (show 0 ≤ 4*B/ν by positivity).trans hN
  have hD : 0 ≤ D₀ := by unfold D₀;positivity
  have hM : 0 ≤ M₀ := (abs_nonneg _).trans
    (w.mild.meanMajorizes (left_mem_Icc.mpr hT.le)).1
  have ha := w.mild.contA
  have hb := w.mild.contB
  have hc : ContinuousOn G (Icc 0 T) := by unfold G osc;fun_prop
  have hg : ContinuousOn (peak ν T) (Icc 0 T) := by unfold peak;fun_prop
  have hu : ContinuousOn w.total (Icc 0 T) := ha.norm.sup hb.norm
  have hi : (∫ r in (0:ℝ)..T, G r) ≤ N*η :=
    (bias_mass hν hT.le hη.le (by positivity : 0 ≤ 4*B) hc
      (fun _ _ => le_rfl)).trans (mul_le_mul_of_nonneg_right hN hη.le)
  have hs := (bias_history hν w.fast hT w.kpos w.run.mix hη hn hc
    (fun _ _ => by unfold G osc;positivity) hi hM hw.mean hm).2
  have hz (t : ℝ) (ht : t ∈ Ioo 0 T) :
      exp (x*t)*‖removeMean m (w.a t)‖ ≤ D₀ ∧ exp (x*t)*‖removeMean m (w.b t)‖ ≤ D₀ :=
    ⟨(mul_le_mul_of_nonneg_left (le_max_left _ _) (exp_pos _).le).trans (hw.fluct t ht),
     (mul_le_mul_of_nonneg_left (le_max_right _ _) (exp_pos _).le).trans (hw.fluct t ht)⟩
  have he := w.experiment.return_estimate w.run.orth hT.le had w.diff
    (fun r hr => (w.a_range r hr).1) ha hb hc hg hu w.contrast
    (fun _ ht => w.cap (Ioo_subset_Icc_self ht)) hz
    (fun _ ht => w.mild.meanMajorizes (Ioo_subset_Icc_self ht))
    (fun _ _ => ⟨le_max_left _ _,le_max_right _ _⟩)
  rw [w.run.unit,mul_one,feedback_to_return w.fast w.kpos hT.le w.mass_pos.ne'] at he
  have hy : (fun r => η*w.Z r) = (fun r => exp (k*(T-r))*moment m w.ψ (w.c₁ (T-r))) := by
    funext r
    unfold Z
    field_simp
  have hy' : (fun r => η • w.coeff r) =
      (fun r => (w.X (T-r)/meanMass ν (x-ν+k) T,w.Y (T-r)/meanMass ν (x-ν+k) T)) := by
    funext r
    ext <;> simp [coeff,mul_div_cancel₀ _ hη.ne']
  rw [hy,hy']
  let F := finiteReturn x k T
    (fun r => exp (k*(T-r))*moment m w.ψ (w.c₁ (T-r))) p q
    (fun r => (w.X (T-r)/meanMass ν (x-ν+k) T,w.Y (T-r)/meanMass ν (x-ν+k) T))
  have hcost : |w.value-p T-R*F| ≤ responseLead B L N δ₀ * η^3 * R := by
    apply he.trans
    have h₁ := (mul_le_mul_of_nonneg_left hi (show 0 ≤ 6*D₀ by positivity))
    have h₂ := mul_le_mul_of_nonneg_left hw.weighted (show 0 ≤ 2*D₀ by positivity)
    apply (mul_le_mul_of_nonneg_left (add_le_add h₁
      (mul_le_mul_of_nonneg_left (add_le_add hs h₂) (show 0 ≤ 4*δ₀ by positivity)))
      (norm_nonneg w.ψ)).trans
    apply (mul_le_mul_of_nonneg_right w.run.norm (by positivity)).trans_eq
    unfold responseLead D₀ R
    ring
  have hp := (row_unit (sub_nonneg.mpr w.diff) (fun r hr => (w.a_range r hr).1) had hT.le).1
  change |(w.value-Φ)/R-F| ≤ _ + _/R
  rw [div_sub' hR.ne',abs_div,abs_of_pos hR,div_le_iff₀ hR,add_mul,div_mul_cancel₀ _ hR.ne',
    show w.value-Φ-R*F = (w.value-p T-R*F)+(p T-Φ) by ring]
  exact (abs_add_le _ _).trans (add_le_add hcost ((abs_sub _ _).trans (add_le_add hp le_rfl)))

def sampleCost (ν B L N δ₀ : ℝ) := max 1 (max (1+biasCost B L)
  (max (2*N) (max (4*B^2) (max (meanLead ν N B) (responseLead B L N δ₀)))))

theorem sample (hw : w.Budgets N) (hN : 4*B/ν ≤ N) (hη : η ≤ 1)
    (hm : meanMass ν (x-ν+k) T ≤ 1) {H ε : ℝ} (hH : 0 < H) (hT : 2*H < T)
    (h₁ : 2*exp (-ν*T) ≤ ε) (h₂ : meanTail ν B L η H T ≤ ε)
    (h₃ : (1+|Φ|)/returnScale (x-ν) T k ≤ ε*η^2) :
    Nonempty (FastSample ν (x-ν) (y-x) T k η (sampleCost ν B L N δ₀) H ε (w.value-Φ)) := by
  let C := sampleCost ν B L N δ₀
  have hh : 1 ≤ C ∧ 1+biasCost B L ≤ C ∧ 2*N ≤ C ∧ 4*B^2 ≤ C ∧
      meanLead ν N B ≤ C ∧ responseLead B L N δ₀ ≤ C := by
    simpa only [sampleCost,max_le_iff] using! (le_refl (sampleCost ν B L N δ₀))
  obtain ⟨_,hz,hn,ha,hc,hr⟩ := hh
  have hν := w.run.nu
  have hp := w.run.bias
  have ht := w.run.time
  have hB := zero_lt_one.trans_le w.run.large
  have hz' : biasCost B L ≤ C := by linarith
  have hcx : ContinuousOn w.X (Icc 0 T) := (testCLM m 1).continuous.comp_continuousOn w.mild.contA
  have hcy : ContinuousOn w.Y (Icc 0 T) := (testCLM m 1).continuous.comp_continuousOn w.mild.contB
  have hj : MapsTo (fun r => T-r) (Ioc 0 T) (Icc 0 T) :=
    fun _ h => ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1.le⟩
  have hpt (r : ℝ) (h : r ∈ Ioc 0 H) : T-r ∈ Icc 0 T :=
    hj ⟨h.1,by linarith [h.2]⟩
  obtain ⟨p,q,had⟩ := w.adjoint
  refine ⟨⟨w.A,w.Z,w.coeff,p,q,w.a_cont,w.a_range,had,⟨?_,?_⟩,?_,?_,?_,?_,?_⟩⟩
  · have hZ : Continuous (fun r => moment m w.ψ (w.c₁ (T-r))) := (testCLM m w.ψ).continuous.comp
      (w.run.heat.cont.comp ((continuous_const : Continuous (fun _ : ℝ => T)).sub continuous_id))
    exact ((show Continuous (fun r => exp (k*(T-r))) by fun_prop).mul hZ).continuousOn.div_const η
  · exact (((hcx.comp (by fun_prop) hj).div_const _).div_const _).prodMk
      (((hcy.comp (by fun_prop) hj).div_const _).div_const _)
  · intro r h
    have ht' := hj h
    obtain ⟨_,hz₀⟩ := w.run.modes ht'
    have hmass := w.mass_pos
    have he : exp (ν*(T-r-T)) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hν.le (sub_nonpos.mpr ht'.2))
    have hme (z : ℝ) (hle : |z| ≤ meanSup m w.a w.b T) :
        |z/meanMass ν (x-ν+k) T/η| ≤ N := by
      rw [abs_div,abs_div,abs_of_pos hp,abs_of_pos hmass,div_le_iff₀ hp,div_le_iff₀ hmass]
      exact hle.trans hw.mean
    obtain ⟨hu,hv⟩ := w.mild.meanMajorizes ht'
    constructor
    · unfold Z
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
      have hh' := (biasWeight_le hν ht ht'.1).trans he
      have h₀ := biasWeight_pos hν ht (T-r)
      have he' := (mul_le_of_le_one_right (show 0 ≤ biasCost B L*η^2 by unfold biasCost;positivity)
        (pow_le_one₀ (exp_pos _).le he (n := 2)))
      apply (abs_le.mpr ?_)
      have hb : 0 ≤ biasCost B L := by unfold biasCost;positivity
      have hzz := mul_le_mul_of_nonneg_right hz hp.le
      have hη' := mul_le_mul_of_nonneg_left (show η^2 ≤ η by nlinarith) hb
      have hb' := mul_le_mul_of_nonneg_left hh' hp.le
      have hm' := mul_pos hp h₀
      constructor <;> linarith [(abs_le.mp (hz₀.trans he')).1,(abs_le.mp (hz₀.trans he')).2]
    · refine le_trans ?_ hn
      have hu' := hme (w.X (T-r)) hu
      have hv' := hme (w.Y (T-r)) hv
      have hn' := (abs_nonneg _).trans hu'
      unfold coeff amplitude
      apply sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      dsimp only
      nlinarith [sq_le_sq.mpr (hu'.trans (le_abs_self _)),sq_le_sq.mpr (hv'.trans (le_abs_self _))]
  · intro r h
    have hlim := (w.run.centered (hpt r h)).1
    rw [show T-r-T=0-r by ring] at hlim
    exact hlim.trans (add_le_add (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
      (by linarith [exp_pos (-ν*T)]))
  · intro r h
    have hlim := (w.run.centered (hpt r h)).2
    rw [show T-r-T=0-r by ring] at hlim
    exact hlim.trans (add_le_add (mul_le_mul_of_nonneg_right hz' hp.le) h₁)
  · intro r h
    have hlim := w.mean_window hw hη hH hT (t := T-r) ⟨by linarith [h.2],(hpt r h).2⟩
    rw [show T-r-T=0-r by ring] at hlim
    exact hlim.trans (add_le_add (mul_le_mul_of_nonneg_right hc hp.le) h₂)
  · rw [add_sub_cancel]
    exact (w.response_residual hw hN hm had).trans
      (add_le_add (mul_le_mul_of_nonneg_right hr (by positivity)) h₃)

theorem mass_small {time rate : ℕ → ℝ} (hν : 0 < ν) (hx : ν ≤ x)
    (hT : Tendsto time atTop atTop) (ht : ∀ n, 0 < time n) (hk : ∀ n, 0 < rate n) :
    ∀ᶠ n in atTop, meanMass ν (x-ν+rate n) (time n) ≤ 1 := by
  have hh : Tendsto (fun t : ℝ => t * exp (-(ν*t))) atTop (𝓝 0) := by
    simpa [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 ν hν
  filter_upwards [(hh.comp hT).eventually (ge_mem_nhds zero_lt_one)] with n hn
  have hi : depositLength (x-ν+rate n) (time n) ≤ time n := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (ht n).le
      (Continuous.intervalIntegrable
        (u := fun r => exp (-((x-ν+rate n)*r))) (by fun_prop) _ _)
      (intervalIntegrable_const (c := (1:ℝ)))
      (fun r hr => exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (add_nonneg (sub_nonneg.mpr hx) (hk n).le) hr.1)))
    simpa [depositLength] using h
  exact (mul_le_mul_of_nonneg_left hi (exp_pos _).le).trans
    ((mul_comm _ _).trans_le hn)

/-- Assemble the fixed-bias asymptotics from a family of experiments with
uniform scalar budgets. The threshold on n may depend on the fixed bias. -/
theorem inputs {time rate : ℕ → ℝ} {U : ℝ → ℕ → ℝ}
    (hν : 0 < ν) (hx : ν ≤ x) (hN : 4*B/ν ≤ N)
    (hT : Tendsto time atTop atTop) (ht : ∀ n, 0 < time n) (hk : ∀ n, 0 < rate n)
    (hl : ∀ n, rate n*time n ≤ L)
    (hs : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      ∃ w : FastTrial m ν x y (time n) (rate n) η B L δ₀, w.Budgets N ∧ U η n = w.value-Φ) :
    FastInputs ν (x-ν) (y-x) (sampleCost ν B L N δ₀) time rate U := by
  have hR := bounded_scale_diverges (sub_nonneg.mpr hx) hT ht hk hl
  have he : Tendsto (fun n => exp (-ν*time n)) atTop (𝓝 0) := by
    simp only [neg_mul]
    exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hT.const_mul_atTop hν))
  filter_upwards [hs,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)] with η hn hη hη'
  have hp : 0 < η := hη
  intro H hH ε hε
  have hm : Tendsto (fun n => meanTail ν B L η H (time n)) atTop (𝓝 0) := by
    have hr := (((tendsto_const_nhds (x := 2/ν)).div_atTop hT).const_mul
      (earlyCost ν (biasCost B L*η^2 + 2*η) η)).div_const η
    have hh := ((tendsto_const_nhds (x := 2*H)).div_atTop hT).mul_const (1+2/ν)
    simpa [meanTail] using (hr.add hh).add ((he.div_const ν).const_mul (4+4*(1/ν)))
  have h₁ : Tendsto (fun n => 2*exp (-ν*time n)) atTop (𝓝 0) := by simpa using he.const_mul 2
  have h₃ := (tendsto_const_nhds (x := 1+|Φ|)).div_atTop hR
  filter_upwards [hn,hT.eventually (eventually_gt_atTop (2*H)),mass_small hν hx hT ht hk,
    h₁.eventually (ge_mem_nhds hε),hm.eventually (ge_mem_nhds hε),
    h₃.eventually (ge_mem_nhds (by positivity : 0 < ε*η^2))] with n hn' ht' hm' h₁' h₂' h₃'
  obtain ⟨w,hw,hU⟩ := hn'
  rw [hU]
  exact w.sample hw hN hη' hm' hH ht' h₁' h₂' h₃'

end FastTrial
end PlacementProofs
end

