module
public import Placement.Protocol
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter TopologicalSpace
open scoped Topology RealInnerProductSpace
namespace PlacementProofs.HeatExtension
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
variable {V : System Ω} {R : HeatFlow V} (E : HeatExtension R)

private theorem weak_subseq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (u : ℕ → X) (hu : ∀ n, ‖u n‖ ≤ 1) :
    ∃ v : X, ‖v‖ ≤ 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ l : X →L[ℝ] ℝ, Tendsto (fun n => l (u (φ n))) atTop (𝓝 (l v)) := by
  let S := (Submodule.span ℝ (range u)).topologicalClosure
  let : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hs : IsSeparable (S : Set X) := (countable_range u).isSeparable.span.closure
  let : SeparableSpace S := hs.separableSpace
  let w : ℕ → S := fun n => ⟨u n,Submodule.le_topologicalClosure _
    (Submodule.subset_span (mem_range_self n))⟩
  let J := InnerProductSpace.toDual ℝ S
  let a := fun n => StrongDual.toWeakDual (J (w n))
  have ha (n : ℕ) : a n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ S) 1 := by
    change J (w n) ∈ Metric.closedBall _ _
    rw [Metric.mem_closedBall,dist_zero_right,J.norm_map]
    exact hu n
  obtain ⟨b,hb,φ,hφ,hlim⟩ := (WeakDual.isSeqCompact_closedBall ℝ S (0 : StrongDual ℝ S) 1) ha
  let v := J.symm (WeakDual.toStrongDual b)
  refine ⟨v,?_,φ,hφ,?_⟩
  · change ‖v‖ ≤ 1
    rw [show ‖v‖ = ‖WeakDual.toStrongDual b‖ from J.symm.norm_map _]
    simpa only [mem_preimage,Metric.mem_closedBall,dist_zero_right] using hb
  intro l
  let y := J.symm (l.comp S.subtypeL)
  have hy (x : S) : J x y = l x := by
    rw [show J x y = ⟪x,y⟫ from rfl,real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have ht := (WeakDual.eval_continuous (𝕜 := ℝ) y).continuousAt.tendsto.comp hlim
  change Tendsto (fun n => J (w (φ n)) y) atTop (𝓝 (WeakDual.toStrongDual b y)) at ht
  rw [show WeakDual.toStrongDual b y = l v by rw [← hy v]; simp [v]] at ht
  simp_rw [hy] at ht
  exact ht

private abbrev J (V : System Ω) : C(Ω,ℝ) →L[ℝ] Lp ℝ 2 V.μ :=
  ContinuousMap.toLp 2 V.μ ℝ

private abbrev K (V : System Ω) := (J V).range.topologicalClosure

private def emb (V : System Ω) : C(Ω,ℝ) →L[ℝ] K V :=
  (J V).codRestrict (K V) fun f => Submodule.le_topologicalClosure _ ⟨f,rfl⟩

private theorem emb_inner (V : System Ω) (f g : C(Ω,ℝ)) :
    ⟪emb V f, emb V g⟫ = moment V.μ f g := by
  change ⟪J V f,J V g⟫ = _
  rw [J,MeasureTheory.ContinuousMap.inner_toLp]
  simp [moment]

private theorem emb_inj (V : System Ω) [Measure.IsOpenPosMeasure V.μ] :
    Function.Injective (emb V) := by
  intro f g he
  exact ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) V.μ (congrArg Subtype.val he)

private theorem emb_dense (V : System Ω) : DenseRange (emb V) := by
  intro x
  rw [closure_subtype,← range_comp]
  exact x.property

private def forgetL2 (V : System Ω) : Lp ℝ 2 V.μ →L[ℝ] Lp ℝ 1 V.μ :=
  let h := fun v : Lp ℝ 2 V.μ => (Lp.memLp v).integrable (by norm_num)
  let A : Lp ℝ 2 V.μ →ₗ[ℝ] Lp ℝ 1 V.μ := {
    toFun := fun v => (h v).toL1 v
    map_add' := by
      intro x y
      apply Lp.ext
      refine ((h _).coeFn_toL1.trans (Lp.coeFn_add x y)).trans ?_
      exact (((h x).coeFn_toL1.add (h y).coeFn_toL1).symm.trans (Lp.coeFn_add _ _).symm)
    map_smul' := by
      intro a x
      apply Lp.ext
      refine ((h _).coeFn_toL1.trans (Lp.coeFn_smul a x)).trans ?_
      exact ((EventuallyEq.rfl.smul ((h x).coeFn_toL1)).symm.trans (Lp.coeFn_smul a _).symm) }
  A.mkContinuous 1 fun v => by
    rw [one_mul,Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (show ⇑(A v) =ᵐ[V.μ] ⇑v from (h v).coeFn_toL1)]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v)
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

private def smoothAt : K V →L[ℝ] C(Ω,ℝ) :=
  (E.op 1).comp ((forgetL2 V).comp (K V).subtypeL)

private lemma smoothAt_emb (v : C(Ω,ℝ)) : E.smoothAt (emb V v) = R.act 1 v := by
  rw [← E.agrees 1 zero_lt_one]
  change E.op 1 (forgetL2 V (J V v)) = _
  congr 1
  apply Lp.ext
  exact (((Lp.memLp (J V v)).integrable (by norm_num)).coeFn_toL1.trans
    (v.coeFn_toLp (p := 2) (𝕜 := ℝ) V.μ)).trans (field_integrable V.μ v).coeFn_toL1.symm

private def timeOne : K V →L[ℝ] K V := (emb V).comp E.smoothAt

private lemma timeOne_emb (v : C(Ω,ℝ)) : E.timeOne (emb V v) = emb V (R.act 1 v) := by
  rw [timeOne,ContinuousLinearMap.comp_apply,smoothAt_emb]

private lemma timeOne_symm : E.timeOne.toLinearMap.IsSymmetric := by
  intro u v
  change ⟪E.timeOne u,v⟫ = ⟪u,E.timeOne v⟫
  induction u using (emb_dense V).induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a =>
    induction v using (emb_dense V).induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih b =>
      rw [timeOne_emb,timeOne_emb,emb_inner,emb_inner]
      exact (R.symmetric _ zero_le_one a b).symm

private lemma emb_dom {u : ℕ → C(Ω,ℝ)} {v : C(Ω,ℝ)} {A : ℝ}
    (hu : ∀ n, ‖u n‖ ≤ A) (hv : ‖v‖ ≤ A)
    (hx : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    Tendsto (fun n => emb V (u n)) atTop (𝓝 (emb V v)) := by
  let F := fun n x => (u n x-v x)*(u n x-v x)
  have hb (n : ℕ) : ∀ᵐ x ∂V.μ, ‖F n x‖ ≤ (A+A)*(A+A) := by
    filter_upwards with x
    have h := (norm_sub_le (u n x) (v x)).trans
      (add_le_add (((u n).norm_coe_le_norm x).trans (hu n)) ((v.norm_coe_le_norm x).trans hv))
    unfold F
    rw [norm_mul]
    exact mul_self_le_mul_self (norm_nonneg _) h
  have hi (n : ℕ) : AEStronglyMeasurable (F n) V.μ :=
    (field_integrable V.μ ((u n-v)*(u n-v))).aestronglyMeasurable
  have hm : ∀ᵐ x ∂V.μ, Tendsto (fun n => F n x) atTop (𝓝 0) := by
    filter_upwards with x
    simpa only [sub_self,mul_zero] using ((hx x).sub_const (v x)).mul ((hx x).sub_const (v x))
  have ht := tendsto_integral_of_dominated_convergence (f := fun _ => 0) _ hi
    (integrable_const _) hb hm
  rw [integral_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht' := ht.sqrt
  rw [sqrt_zero] at ht'
  apply ht'.congr
  intro n
  rw [← map_sub,← Real.sqrt_sq (norm_nonneg (emb V (u n-v))),← real_inner_self_eq_norm_sq,
    emb_inner]
  rfl

private lemma timeOne_compact : IsCompactOperator E.timeOne := by
  let : CompleteSpace (K V) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  apply (isCompactOperator_iff_image_closedBall_subset_compact E.timeOne.toLinearMap zero_lt_one).mpr
  refine ⟨_,?_,Subset.rfl⟩
  rw [isCompact_iff_isSeqCompact]
  intro y hy
  choose u hu he using hy
  have hb (n : ℕ) : ‖u n‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hu n
  obtain ⟨v,hv,φ,hφ,hw⟩ := weak_subseq u hb
  refine ⟨E.timeOne v,⟨v,by simpa [Metric.mem_closedBall] using hv,rfl⟩,φ,hφ,?_⟩
  have hB (w : K V) (h : ‖w‖ ≤ 1) : ‖E.smoothAt w‖ ≤ ‖E.smoothAt‖ :=
    (E.smoothAt.le_opNorm w).trans (mul_le_of_le_one_right (norm_nonneg _) h)
  have hp (x : Ω) : Tendsto (fun n => E.smoothAt (u (φ n)) x) atTop (𝓝 (E.smoothAt v x)) :=
    hw ((ContinuousMap.evalCLM ℝ x).comp E.smoothAt)
  simp only [Function.comp_def,← he]
  exact emb_dom (fun n => hB _ (hb (φ n))) (hB _ hv) hp

variable [Measure.IsOpenPosMeasure V.μ]

include E in
private theorem orthogonal_heat (u : C(Ω,ℝ))
    (h : ∀ v : C(Ω,ℝ), ∀ a : ℝ, a ≠ 0 → R.act 1 v = a • v → moment V.μ v u = 0) :
    R.act 1 u = 0 := by
  let : CompleteSpace (K V) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  apply emb_inj V
  rw [map_zero,← timeOne_emb E,← Submodule.mem_bot (R := ℝ),
    ← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
      E.timeOne_compact E.timeOne_symm,← Submodule.iInf_orthogonal,Submodule.mem_iInf]
  intro a
  rw [Submodule.mem_orthogonal]
  intro x hx
  rw [Module.End.mem_eigenspace_iff] at hx
  change ⟪x,E.timeOne.toLinearMap (emb V u)⟫ = 0
  rw [← E.timeOne_symm x (emb V u),hx]
  by_cases ha : a = 0
  · rw [ha,zero_smul,inner_zero_left]
  let v := E.smoothAt x
  have hv : emb V v = a • x := hx
  have he : R.act 1 v = a • v := by
    apply emb_inj V
    rw [← E.timeOne_emb,map_smul,hv,map_smul]
    exact congrArg (a • ·) hx
  rw [← hv,emb_inner]
  exact h v a ha he

omit [Measure.IsOpenPosMeasure V.μ] in
private theorem heat_nonneg (R : HeatFlow V) {t : ℝ} (ht : 0 ≤ t) (v : C(Ω,ℝ)) :
    0 ≤ ⟪emb V (R.act t v),emb V v⟫ := by
  rw [emb_inner,← R.symmetric _ ht]
  conv_rhs => rhs; arg 1; rw [← add_halves t]
  rw [R.evolution _ (div_nonneg ht zero_le_two) _ (div_nonneg ht zero_le_two),R.symmetric _ (div_nonneg ht zero_le_two),
    ← emb_inner,real_inner_self_eq_norm_sq]
  exact sq_nonneg _

private theorem zero_iff (V : System Ω) [Measure.IsOpenPosMeasure V.μ] (v : C(Ω,ℝ)) :
    ‖emb V v‖ = 0 ↔ v = 0 := by
  rw [norm_eq_zero,← map_zero (emb V)]
  exact (emb_inj V).eq_iff

private theorem half_eigen (R : HeatFlow V) {v : C(Ω,ℝ)} {t a : ℝ} (ht : 0 ≤ t)
    (ha : 0 < a) (h : R.act t v = (a^2) • v) : R.act (t/2) v = a • v := by
  let w := R.act (t/2) v - a • v
  have hw : R.act (t/2) w = (-a) • w := by
    unfold w
    rw [map_sub,map_smul,← R.evolution _ (div_nonneg ht zero_le_two) _ (div_nonneg ht zero_le_two),
      add_halves,h]
    module
  have hp := heat_nonneg R (div_nonneg ht zero_le_two) w
  rw [emb_inner,← R.symmetric _ (div_nonneg ht zero_le_two),hw,map_smul,smul_eq_mul,← emb_inner,real_inner_self_eq_norm_sq] at hp
  apply sub_eq_zero.mp
  apply (zero_iff V w).mp
  by_contra hn
  exact (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) (sq_pos_of_ne_zero hn)).not_ge hp

omit [Measure.IsOpenPosMeasure V.μ] in
private theorem heat_tendsto (R : HeatFlow V) (v : C(Ω,ℝ)) {u : ℕ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hu : ∀ n, 0 ≤ u n) (hl : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun n => R.act (u n) v) atTop (𝓝 (R.act t v)) := by
  have hp : Tendsto (fun n => (u n,v)) atTop (𝓝[Ici 0 ×ˢ univ] (t,v)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl.prodMk_nhds tendsto_const_nhds,
      Eventually.of_forall fun n => ⟨hu n,trivial⟩⟩
  exact (R.joint (t,v) ⟨ht,trivial⟩).tendsto.comp hp

private theorem heat_inj (R : HeatFlow V) {v : C(Ω,ℝ)} (h : R.act 1 v = 0) : v = 0 := by
  have hz (n : ℕ) : R.act ((1/2:ℝ)^n) v = 0 := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      let t := (1/2:ℝ)^n
      have ht : 0 ≤ t := by unfold t; positivity
      have he : moment V.μ v (R.act t v) = 0 := by rw [show R.act t v = 0 from ih,map_zero]
      rw [← add_halves t,R.evolution _ (div_nonneg ht zero_le_two) _ (div_nonneg ht zero_le_two),
        R.symmetric _ (div_nonneg ht zero_le_two),← emb_inner,real_inner_self_eq_norm_sq,sq_eq_zero_iff,
        zero_iff] at he
      rw [pow_succ,← div_eq_mul_one_div]
      exact he
  have hl := heat_tendsto R v le_rfl (fun n => by positivity)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num))
  simp only [hz,R.zero] at hl
  exact tendsto_nhds_unique hl tendsto_const_nhds

private theorem exp_eigen (R : HeatFlow V) {v : C(Ω,ℝ)} {b : ℝ}
    (h : R.act 1 v = exp b • v) (t : ℝ) (ht : 0 ≤ t) :
    R.act t v = exp (b*t) • v := by
  have hd (n : ℕ) : R.act (1/2^n) v = exp (b*(1/2^n)) • v := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ,← div_div]
      apply half_eigen R (by positivity) (exp_pos _)
      rw [sq,← exp_add,show b*(1/2^n/2)+b*(1/2^n/2) = b*(1/2^n) by ring]
      exact ih
  have hm (n m : ℕ) : R.act (m/2^n) v = exp (b*(m/2^n)) • v := by
    induction m with
    | zero => simp [R.zero]
    | succ m ih =>
      rw [Nat.cast_succ,add_div,R.evolution _ (by positivity) _ (by positivity),hd,
        map_smul,ih,smul_smul,mul_add,exp_add,mul_comm (exp _)]
  let u := fun n : ℕ => (⌊t*(2:ℝ)^n⌋₊:ℝ)/2^n
  have hl : Tendsto u atTop (𝓝 t) := (tendsto_nat_floor_mul_div_atTop ht).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  have hy := heat_tendsto R v ht (fun n => by unfold u; positivity) hl
  apply tendsto_nhds_unique hy
  apply ((Real.continuous_exp.continuousAt.tendsto.comp (hl.const_mul b)).smul (tendsto_const_nhds (x := v))).congr
  exact fun n => (hm n _).symm

private theorem centered_eigen (R : HeatFlow V) {v : C(Ω,ℝ)} {a : ℝ}
    (hv : v ≠ 0) (hm : average V.μ v = 0) (ha : a ≠ 0) (he : R.act 1 v = a • v) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ≥ 0, R.act t v = exp (-r*t) • v := by
  have hp : 0 < a := by
    have hh := heat_nonneg R zero_le_one v
    rw [emb_inner,← R.symmetric _ zero_le_one,he,map_smul,smul_eq_mul,← emb_inner,real_inner_self_eq_norm_sq] at hh
    have hn := sq_pos_of_ne_zero ((zero_iff V v).not.mpr hv)
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hh hn) ha.symm
  have h := exp_eigen R (b := log a) (v := v) (by rwa [exp_log hp])
  refine ⟨-log a,?_,by simpa only [neg_neg]⟩
  by_contra! hb
  have hlim : Tendsto (fun t => V.M/2*exp (-t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (V.M/2)
  obtain ⟨t,ht,hs⟩ := ((eventually_ge_atTop (0:ℝ)).and (hlim.eventually (gt_mem_nhds zero_lt_one))).exists
  have hg := R.gap t ht v hm
  rw [h _ ht,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)] at hg
  exact hs.not_ge ((one_le_exp (mul_nonneg (by linarith) ht)).trans
    (le_of_mul_le_mul_right hg (norm_pos_iff.mpr hv)))

/-- Index by all nonzero centered eigenfunctions and their decay rates.
The argument requires separation by eigenfunctions, not orthonormality. -/
def Modes (R : HeatFlow V) :=
  {p : C(Ω,ℝ) × ℝ // p.1 ≠ 0 ∧ average V.μ p.1 = 0 ∧ 0 < p.2 ∧
    ∀ t ≥ 0, R.act t p.1 = exp (-p.2*t) • p.1}

/-- Positive-time L¹ smoothing makes the time-one map compact in L².
The compact spectral theorem gives time-one eigenfunctions. Symmetry
and half-time positivity then give their full exponential trajectories. -/
def spectrum (E : HeatExtension R) : Spectrum R (Modes R) where
  basis i := i.val.1
  ev i := i.val.2
  centered i := i.property.2.1
  positive i := i.property.2.2.1
  eigen i := i.property.2.2.2
  complete u hu h := by
    apply heat_inj R
    apply E.orthogonal_heat
    intro v a ha he
    let w := removeMean V.μ v
    have hw : average V.μ w = 0 := by
      change moment V.μ 1 (v-moment V.μ 1 v • (1:C(Ω,ℝ))) = 0
      rw [map_sub,map_smul,moment_one,smul_eq_mul,mul_one,sub_self]
    have hs : R.act 1 w = a • w := by
      rw [show w = removeMean V.μ v from rfl,← R.commute zero_le_one,he]
      change a • v - moment V.μ 1 (a • v) • (1:C(Ω,ℝ)) =
        a • (v-moment V.μ 1 v • (1:C(Ω,ℝ)))
      rw [map_smul,smul_eq_mul,smul_sub,smul_smul]
    have ho : moment V.μ w u = 0 := by
      by_cases hz : w = 0
      · rw [hz,← emb_inner,map_zero,inner_zero_left]
      obtain ⟨r,hr,hr'⟩ := centered_eigen R hz hw ha hs
      exact h ⟨(w,r),hz,hw,hr,hr'⟩
    change moment V.μ (v-average V.μ v • (1:C(Ω,ℝ))) u = 0 at ho
    have hc (f : C(Ω,ℝ)) : moment V.μ f u = moment V.μ u f := by
      rw [← emb_inner,← emb_inner,real_inner_comm]
    rw [hc,map_sub,map_smul,← hc,← hc,hu,smul_zero,sub_zero] at ho
    exact ho

end PlacementProofs.HeatExtension
end
