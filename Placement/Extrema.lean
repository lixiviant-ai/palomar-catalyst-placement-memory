module

public import Placement.Family

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology

namespace PlacementProofs

/-- Taking the supremum costs at most the uniform remainder. No extremizer
of the perturbed problem is required. -/
theorem quadratic_sup_error {Y : Type*} {S : Set Y} {f g : Y → ℝ} {K E : ℝ}
    (hne : S.Nonempty) (hb : BddAbove ((fun y => |g y|) '' S))
    (hk : 0 < K) (h : ∀ y ∈ S, |f y-K*g y^2| ≤ E) :
    |sSup ((fun y => |f y|) '' S) - K*(sSup ((fun y => |g y|) '' S))^2| ≤ E := by
  let F := (fun y => |f y|) '' S
  let G := (fun y => |g y|) '' S
  have hu : ∀ y ∈ S, |f y| ≤ K*(sSup G)^2 + E := by
    intro y hy
    have hgy : |g y| ≤ sSup G := le_csSup hb ⟨y,hy,rfl⟩
    have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hgy 2) hk.le
    rw [sq_abs] at hs
    have h₁ := abs_le.mp (h y hy)
    rw [abs_le]
    constructor <;> linarith [mul_nonneg hk.le (sq_nonneg (g y))]
  have hub : K*(sSup G)^2 + E ∈ upperBounds F := forall_mem_image.mpr hu
  obtain ⟨y,hy⟩ := hne
  have hf : BddAbove F := ⟨_,hub⟩
  have hpos : 0 ≤ sSup G := (abs_nonneg (g y)).trans (le_csSup hb ⟨y,hy,rfl⟩)
  have hh : sSup G ≤ √((sSup F+E)/K) := by
    refine csSup_le (show G.Nonempty from ⟨_,y,hy,rfl⟩) ?_
    rintro _ ⟨v,hv,rfl⟩
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs,le_div_iff₀ hk]
    have hv' : |f v| ≤ sSup F := le_csSup hf ⟨v,hv,rfl⟩
    linarith [(abs_le.mp (h v hv)).1,le_abs_self (f v)]
  have hpf : 0 ≤ sSup F := (abs_nonneg (f y)).trans (le_csSup hf ⟨y,hy,rfl⟩)
  have he := (abs_nonneg _).trans (h y hy)
  have hs := (Real.le_sqrt hpos (by positivity : 0 ≤ (sSup F+E)/K)).mp hh
  rw [le_div_iff₀ hk] at hs
  have hl := csSup_le (show F.Nonempty from ⟨_,y,hy,rfl⟩) hub
  change |sSup F - K*(sSup G)^2| ≤ E
  rw [abs_le]
  constructor <;> linarith

namespace Family

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : System Ω} (b : Family V)

def extremalOverlap (i : ℕ) := sSup ((fun w => |overlap V w|) '' b.seeds i)
def modePeak (V : System Ω) := essSup (fun x => |V.ψ x|) V.μ
def coefficient (V : System Ω) (k : ℝ) :=
  forwardKernel V.ν 0 V.x k (sub_nonneg.mpr V.order)
def signalScale (i : ℕ) := returnScale (V.x-V.ν) (b.T i) (b.k i)
def maximalExcess (i : ℕ) := discrepancy b.seeds b.output (Series.baseline V) i

theorem attainable_eq (i : ℕ) :
    (fun w => |overlap V w|) '' b.seeds i =
      attainable V.μ V.ψ (exp (-(V.ν*b.T i))) := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w.1,hw.1,rfl⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨(f,V.δ₀),⟨hf,V.contrast,le_rfl⟩,rfl⟩

theorem extremalOverlap_limit :
    Tendsto (fun i => b.extremalOverlap i ^ 2) atTop (𝓝 (modePeak V ^ 2)) := by
  have he : Tendsto (fun i => exp (-(V.ν*b.T i))) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨Real.tendsto_exp_neg_atTop_nhds_zero.comp (b.grows.const_mul_atTop V.growth),
        Eventually.of_forall fun _ => exp_pos _⟩
  have hb : ∀ᵐ x ∂V.μ, |V.ψ x| ≤ ‖V.ψ‖ := Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using V.ψ.norm_coe_le_norm x
  simp_rw [extremalOverlap,b.attainable_eq]
  exact (domain_extremum_sq V.ψ.continuous.measurable hb).comp he

theorem modePeak_eq_norm (V : System Ω) [Measure.IsOpenPosMeasure V.μ] :
    modePeak V = ‖V.ψ‖ := by
  have hb : ∀ᵐ x ∂V.μ, |V.ψ x| ≤ ‖V.ψ‖ := Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using V.ψ.norm_coe_le_norm x
  have ha : ∀ᵐ x ∂V.μ, |V.ψ x| ≤ modePeak V := ae_le_essSup ⟨_,hb⟩
  have h : (fun x => max |V.ψ x| (modePeak V)) = fun _ => modePeak V :=
    Measure.eq_of_ae_eq (ha.mono fun _ hx => max_eq_right hx)
      (V.ψ.continuous.abs.max continuous_const) continuous_const
  obtain ⟨x,hx⟩ := ha.exists
  refine le_antisymm (essSup_le_of_ae_le _ hb
    (isCoboundedUnder_le_of_le (ae V.μ) (fun y => abs_nonneg (V.ψ y)))) ?_
  apply (ContinuousMap.norm_le _ ((abs_nonneg _).trans hx)).mpr
  intro y
  rw [Real.norm_eq_abs]
  exact (le_max_left _ _).trans_eq (congrFun h y)

private theorem low_uniform (hm : Mixing b.T b.k) (hΔ : V.ν ≤ V.x)
    (hc : ∀ᶠ i in atTop, b.k i ≤ V.x-V.ν+V.ν/2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ w ∈ b.seeds i, |b.output i w - Series.baseline V -
      coefficient V (b.k i)*overlap V w^2*b.signalScale i| ≤ ε*(1+b.signalScale i) := by
  filter_upwards [b.uniform_expansion hm ε he,hc] with i hi hi'
  intro w hw
  have h := (hi w hw).2 (sub_nonneg.mpr hΔ) hi'
  rw [sub_add_cancel] at h
  exact h

private theorem nonempty_data (i : ℕ) : (b.seeds i).Nonempty := by
  have he : 0 < exp (-(V.ν*b.T i)) := exp_pos _
  have hl : exp (-(V.ν*b.T i)) ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_pos V.growth (b.time i)).le)
  exact ⟨(fun _ => 1,V.δ₀),⟨integrable_const _,Eventually.of_forall fun _ =>
    ⟨zero_le_one,(one_le_inv₀ he).mpr hl⟩,by simp⟩,V.contrast,le_rfl⟩

theorem discrepancy_expansion (hm : Mixing b.T b.k) (hΔ : V.ν ≤ V.x)
    (hc : ∀ᶠ i in atTop, b.k i ≤ V.x-V.ν+V.ν/2) :
    Tendsto (fun i => (b.maximalExcess i -
      coefficient V (b.k i)*modePeak V ^ 2*b.signalScale i)/(1+b.signalScale i))
      atTop (𝓝 0) := by
  have hr (i) : 0 < b.signalScale i := returnScale_pos (sub_nonneg.mpr hΔ) (b.time i) (b.rate i)
  have hK (i) (hi : b.k i ≤ V.x-V.ν+V.ν/2) : 0 < coefficient V (b.k i) :=
    forwardKernel_pos _ V.growth _ (by linarith [V.growth])
  have h₁ : Tendsto (fun i => (b.maximalExcess i -
      coefficient V (b.k i)*b.extremalOverlap i ^ 2*b.signalScale i)/(1+b.signalScale i))
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [b.low_uniform hm hΔ hc (show 0 < ε/2 by positivity),hc] with i hi hci
    have h := quadratic_sup_error (g := overlap V) (f := fun w => b.output i w-Series.baseline V)
      (b.nonempty_data i) ⟨‖V.ψ‖,forall_mem_image.mpr fun _ hw => overlap_bound hw⟩
      (mul_pos (hK i hci) (hr i))
      (E := ε/2*(1+b.signalScale i)) (fun w hw => by
        rw [mul_right_comm (coefficient V _)]; exact hi w hw)
    rw [mul_right_comm (coefficient V _)] at h
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (add_pos zero_lt_one (hr i)),
      div_lt_iff₀ (add_pos zero_lt_one (hr i))]
    exact h.trans_lt (mul_lt_mul_of_pos_right (by linarith) (add_pos zero_lt_one (hr i)))
  obtain ⟨_,M,_,hM,hbd⟩ := kernel_interval_bounds V.growth (sub_nonneg.mpr hΔ)
    (sub_nonneg.mpr V.order)
  have h₂ := b.extremalOverlap_limit.sub_const (modePeak V ^ 2)
  rw [sub_self] at h₂
  have h₃ : Tendsto (fun i => (b.extremalOverlap i ^ 2-modePeak V ^ 2) *
      (coefficient V (b.k i)*b.signalScale i/(1+b.signalScale i))) atTop (𝓝 0) := by
    apply h₂.zero_mul_isBoundedUnder_le
    refine ⟨M,eventually_map.mpr ?_⟩
    filter_upwards [hc] with i hi
    have hk := (hbd (b.k i) ⟨(b.rate i).le,hi⟩).2
    rw [sub_add_cancel] at hk
    change ‖coefficient V (b.k i)*b.signalScale i/(1+b.signalScale i)‖ ≤ M
    rw [Real.norm_eq_abs,abs_of_pos (div_pos (mul_pos (hK i hi) (hr i))
      (add_pos zero_lt_one (hr i))),div_le_iff₀ (add_pos zero_lt_one (hr i))]
    exact (mul_le_mul_of_nonneg_right hk (hr i).le).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hM.le)
  have h := h₁.add h₃
  rw [zero_add] at h
  exact h.congr fun i => by ring

/-- Both a fixed profile and a moving sequence of trials with convergent
overlap are covered. The supremum has its own limit on the same scale. -/
def Transition (k r : ℝ) : Prop :=
  (∀ (w : ℕ → Initial Ω) (l : ℝ), (∀ᶠ i in atTop, w i ∈ b.seeds i) →
    Tendsto (fun i => overlap V (w i)) atTop (𝓝 l) →
    Tendsto (fun i => b.output i (w i)-Series.baseline V) atTop
      (𝓝 (coefficient V k*l^2*r))) ∧
  Tendsto b.maximalExcess atTop (𝓝 (coefficient V k*modePeak V ^ 2*r))

private theorem transition_of_scale {r : ℝ} (hm : Mixing b.T b.k) (hΔ : V.ν ≤ V.x)
    (hk : Tendsto b.k atTop (𝓝 (V.x-V.ν))) (hr : Tendsto b.signalScale atTop (𝓝 r)) :
    b.Transition (V.x-V.ν) r := by
  have hc : ∀ᶠ i in atTop, b.k i ≤ V.x-V.ν+V.ν/2 :=
    (hk.eventually (gt_mem_nhds (show V.x-V.ν < V.x-V.ν+V.ν/2 by
      linarith [V.growth]))).mono fun _ hi => hi.le
  have hpos (i) : 0 < b.signalScale i := returnScale_pos (sub_nonneg.mpr hΔ) (b.time i) (b.rate i)
  have hK : Tendsto (fun i => coefficient V (b.k i)) atTop (𝓝 (coefficient V (V.x-V.ν))) :=
    (forwardKernel_continuousAt 0 V.growth (sub_nonneg.mpr V.order)
      (show V.x-V.ν < V.x by linarith [V.growth])).tendsto.comp hk
  have transfer {f g : ℕ → ℝ} {l : ℝ} (hg : Tendsto g atTop (𝓝 l))
      (he : Tendsto (fun i => (f i-g i)/(1+b.signalScale i)) atTop (𝓝 0)) :
      Tendsto f atTop (𝓝 l) := by
    have h := (he.mul (hr.const_add 1)).add hg
    rw [zero_mul,zero_add] at h
    refine h.congr fun i => ?_
    rw [div_mul_cancel₀ _ (add_pos zero_lt_one (hpos i)).ne',sub_add_cancel]
  constructor
  · intro w l hw hl
    apply transfer ((hK.mul (hl.pow 2)).mul hr)
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [hw,b.low_uniform hm hΔ hc (show 0 < ε/2 by positivity)] with i hi hu
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (add_pos zero_lt_one (hpos i)),
      div_lt_iff₀ (add_pos zero_lt_one (hpos i))]
    exact (hu _ hi).trans_lt (mul_lt_mul_of_pos_right (by linarith)
      (add_pos zero_lt_one (hpos i)))
  · exact transfer ((hK.mul (tendsto_const_nhds (x := modePeak V ^ 2))).mul hr)
      (b.discrepancy_expansion hm hΔ hc)

/-- Equal rates. A finite limiting displacement from the Lambert clock gives
the factor exp(-s), for both individual readings and the worst discrepancy. -/
theorem critical_transition (hΔ : V.x = V.ν) {s : ℝ}
    (hs : Tendsto (fun i => b.k i*b.T i-clockRoot (b.T i)) atTop (𝓝 s)) :
    b.Transition 0 (exp (-s)) := by
  let w := fun i => clockRoot (b.T i)
  let z := fun i => b.k i*b.T i-w i
  have hz : Tendsto z atTop (𝓝 s) := hs
  have hp (i) : 0 < w i := (clockRoot_spec (b.time i)).1
  have he (i) : w i * exp (w i) = b.T i := (clockRoot_spec (b.time i)).2
  have hw := lambert_diverges b.grows hp he
  have hm : Mixing b.T b.k := (hw.atTop_add hz).congr fun i => by unfold z; ring
  have hw' : Tendsto (fun i => w i/b.T i) atTop (𝓝 0) := by
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hw).congr fun i => ?_
    change exp (-(w i)) = _
    rw [← he,Real.exp_neg]
    have h := hp i
    field_simp
  have hk : Tendsto b.k atTop (𝓝 (V.x-V.ν)) := by
    rw [hΔ,sub_self]
    have h := hw'.add (hz.div_atTop b.grows)
    rw [zero_add] at h
    refine h.congr fun i => ?_
    rw [← add_div]
    unfold z
    rw [add_sub_cancel, mul_div_cancel_right₀ _ (b.time i).ne']
  have hr : Tendsto b.signalScale atTop (𝓝 (exp (-s))) := by
    refine (critical_shift b.grows b.time hp he hz).congr fun i => ?_
    unfold signalScale z
    rw [hΔ, sub_self, add_sub_cancel, mul_div_cancel_right₀ _ (b.time i).ne']
  simpa only [hΔ,sub_self] using b.transition_of_scale hm hΔ.ge hk hr

/-- Faster substrate diffusion. The fixed-shift factor is exp(-s)/(2Δ). -/
theorem supercritical_transition (hΔ : V.ν < V.x) {s : ℝ}
    (hs : Tendsto (fun i => b.k i*b.T i-(V.x-V.ν)*b.T i) atTop (𝓝 s)) :
    b.Transition (V.x-V.ν) (exp (-s)/(2*(V.x-V.ν))) := by
  have hd := sub_pos.mpr hΔ
  have hm : Mixing b.T b.k :=
    ((b.grows.const_mul_atTop hd).atTop_add hs).congr fun i => by ring
  have hk : Tendsto b.k atTop (𝓝 (V.x-V.ν)) := by
    have h := (hs.div_atTop b.grows).const_add (V.x-V.ν)
    rw [add_zero] at h
    refine h.congr fun i => ?_
    rw [sub_div, mul_div_cancel_right₀ _ (b.time i).ne',
      mul_div_cancel_right₀ _ (b.time i).ne',add_sub_cancel]
  apply b.transition_of_scale hm hΔ.le hk
  refine (supercritical_shift hd b.grows b.time hs).congr fun i => ?_
  rw [add_sub_cancel,mul_div_cancel_right₀ _ (b.time i).ne']
  rfl

/-- For a normalized interval coordinate attaining the left endpoint, the
essential peak squared is exactly two. -/
theorem interval_discrepancy [Measure.IsOpenPosMeasure V.μ]
    (u : Ω → ℝ) (hψ : ∀ x, V.ψ x = firstCosine (u x)) (h₀ : ∃ x, u x = 0)
    (hm : Mixing b.T b.k) (hΔ : V.ν ≤ V.x)
    (hc : ∀ᶠ i in atTop, b.k i ≤ V.x-V.ν+V.ν/2) :
    Tendsto (fun i => (b.maximalExcess i -
      2*coefficient V (b.k i)*b.signalScale i)/(1+b.signalScale i)) atTop (𝓝 0) := by
  have hnorm : ‖V.ψ‖ = √2 := by
    obtain ⟨x,hx⟩ := h₀
    apply le_antisymm
    · apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro y
      rw [hψ,firstCosine,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
    · have h := V.ψ.norm_coe_le_norm x
      simpa [hψ x,hx,firstCosine,abs_of_nonneg (Real.sqrt_nonneg _)] using h
  have h := b.discrepancy_expansion hm hΔ hc
  simp_rw [modePeak_eq_norm,hnorm,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    mul_comm (coefficient V _) 2] at h
  exact h

end Family
end PlacementProofs
end
