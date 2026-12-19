module
public import Placement.SeedTrace
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter TopologicalSpace
open scoped Topology RealInnerProductSpace
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

/-- Unit-rate heat data with eigenvalue normalization. Neither a prior
decay bound nor a complete eigenfunction expansion is assumed. -/
structure NormalizedHeat (V : System Ω) where
  act : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)
  full : ∀ t v, V.S t v = act t v
  reduced : ∀ t v, V.P t v = act t (removeMean V.μ v)
  zero : ∀ v, act 0 v = v
  evolution : ∀ u ≥ 0, ∀ t ≥ 0, ∀ v, act (t+u) v = act t (act u v)
  joint : ContinuousOn (fun p : ℝ × C(Ω,ℝ) => act p.1 p.2) (Ici 0 ×ˢ univ)
  positive : ∀ t ≥ 0, ∀ v, (∀ x, 0 ≤ v x) → ∀ x, 0 ≤ act t v x
  constants : ∀ t ≥ 0, act t 1 = 1
  mass : ∀ t ≥ 0, ∀ v, average V.μ (act t v) = average V.μ v
  symmetric : ∀ t ≥ 0, ∀ u v, moment V.μ u (act t v) = moment V.μ (act t u) v
  first : ∀ t ≥ 0, act t V.ψ = exp (-t) • V.ψ
  op : ℝ → (Ω →₁[V.μ] ℝ) →L[ℝ] C(Ω,ℝ)
  agrees : ∀ u > 0, ∀ v : C(Ω,ℝ),
    op u ((field_integrable V.μ v).toL1 v) = act u v
  smoothing_evolution : ∀ u > 0, ∀ s ≥ 0, ∀ v, op (s+u) v = act s (op u v)
  smoothing_mass : ∀ u > 0, ∀ f : Ω → ℝ, ∀ hf : Integrable f V.μ,
    average V.μ (op u (hf.toL1 f)) = ∫ x, f x ∂V.μ
  smooth : ∀ u > 0, ∀ f : Ω → ℝ, ∀ hf : Integrable f V.μ, (∀ᵐ x ∂V.μ, 0 ≤ f x) →
    (∫ x, f x ∂V.μ) = 1 → ∀ x, op u (hf.toL1 f) x ≤ V.C*(1+u^(-(V.n:ℝ)/2))
  fixed : ∀ v, average V.μ v = 0 → (∀ t ≥ 0, act t v = v) → v = 0
  normalized : ∀ v, v ≠ 0 → average V.μ v = 0 → ∀ r > 0,
    (∀ t ≥ 0, act t v = exp (-r*t) • v) → 1 ≤ r

namespace NormalizedHeat
variable {V : System Ω} (R : NormalizedHeat V)

theorem order {s : ℝ} (hs : 0 ≤ s) {u v : C(Ω,ℝ)} (h : ∀ z, u z ≤ v z) (z : Ω) :
    R.act s u z ≤ R.act s v z := by
  have he := R.positive s hs (v-u) (fun z => sub_nonneg.mpr (h z)) z
  rwa [map_sub,ContinuousMap.sub_apply,sub_nonneg] at he

theorem abs_bound {s : ℝ} (hs : 0 ≤ s) (v : C(Ω,ℝ)) (z : Ω) :
    |R.act s v z| ≤ R.act s (|v|) z := by
  have ht := R.order hs (u := -v) (v := |v|) (fun x => neg_le_abs _) z
  rw [map_neg,ContinuousMap.neg_apply,neg_le] at ht
  exact abs_le.mpr ⟨ht,R.order hs (fun _ => le_abs_self _) z⟩


theorem contraction {s : ℝ} (hs : 0 ≤ s) (v : C(Ω,ℝ)) : ‖R.act s v‖ ≤ ‖v‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro z
  have hv : ∀ x, (|v| : C(Ω,ℝ)) x ≤ (‖v‖ • (1:C(Ω,ℝ))) x := by
    intro x
    simpa using! v.norm_coe_le_norm x
  rw [Real.norm_eq_abs]
  have he := (R.abs_bound hs v z).trans (R.order hs hv z)
  simpa only [map_smul,R.constants s hs,ContinuousMap.smul_apply,ContinuousMap.one_apply,
    smul_eq_mul,mul_one] using he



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
  (R.op 1).comp ((forgetL2 V).comp (K V).subtypeL)

private lemma smoothAt_emb (v : C(Ω,ℝ)) : R.smoothAt (emb V v) = R.act 1 v := by
  rw [← R.agrees 1 zero_lt_one]
  change R.op 1 (forgetL2 V (J V v)) = _
  congr 1
  apply Lp.ext
  exact (((Lp.memLp (J V v)).integrable (by norm_num)).coeFn_toL1.trans
    (v.coeFn_toLp (p := 2) (𝕜 := ℝ) V.μ)).trans (field_integrable V.μ v).coeFn_toL1.symm

private def timeOne : K V →L[ℝ] K V := (emb V).comp R.smoothAt

private lemma timeOne_emb (v : C(Ω,ℝ)) : R.timeOne (emb V v) = emb V (R.act 1 v) := by
  rw [timeOne,ContinuousLinearMap.comp_apply,smoothAt_emb]

private lemma timeOne_symm : R.timeOne.toLinearMap.IsSymmetric := by
  intro u v
  change ⟪R.timeOne u,v⟫ = ⟪u,R.timeOne v⟫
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

private lemma timeOne_compact : IsCompactOperator R.timeOne := by
  let : CompleteSpace (K V) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  apply (isCompactOperator_iff_image_closedBall_subset_compact R.timeOne.toLinearMap zero_lt_one).mpr
  refine ⟨_,?_,Subset.rfl⟩
  rw [isCompact_iff_isSeqCompact]
  intro y hy
  choose u hu he using hy
  have hb (n : ℕ) : ‖u n‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hu n
  obtain ⟨v,hv,φ,hφ,hw⟩ := weak_subseq u hb
  refine ⟨R.timeOne v,⟨v,by simpa [Metric.mem_closedBall] using hv,rfl⟩,φ,hφ,?_⟩
  have hB (w : K V) (h : ‖w‖ ≤ 1) : ‖R.smoothAt w‖ ≤ ‖R.smoothAt‖ :=
    (R.smoothAt.le_opNorm w).trans (mul_le_of_le_one_right (norm_nonneg _) h)
  have hp (x : Ω) : Tendsto (fun n => R.smoothAt (u (φ n)) x) atTop (𝓝 (R.smoothAt v x)) :=
    hw ((ContinuousMap.evalCLM ℝ x).comp R.smoothAt)
  simp only [Function.comp_def,← he]
  exact emb_dom (fun n => hB _ (hb (φ n))) (hB _ hv) hp

variable [Measure.IsOpenPosMeasure V.μ]

omit [Measure.IsOpenPosMeasure V.μ] in
private theorem heat_nonneg (R : NormalizedHeat V) {t : ℝ} (ht : 0 ≤ t) (v : C(Ω,ℝ)) :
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

private theorem half_eigen (R : NormalizedHeat V) {v : C(Ω,ℝ)} {t a : ℝ} (ht : 0 ≤ t)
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
private theorem heat_tendsto (R : NormalizedHeat V) (v : C(Ω,ℝ)) {u : ℕ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hu : ∀ n, 0 ≤ u n) (hl : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun n => R.act (u n) v) atTop (𝓝 (R.act t v)) := by
  have hp : Tendsto (fun n => (u n,v)) atTop (𝓝[Ici 0 ×ˢ univ] (t,v)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl.prodMk_nhds tendsto_const_nhds,
      Eventually.of_forall fun n => ⟨hu n,trivial⟩⟩
  exact (R.joint (t,v) ⟨ht,trivial⟩).tendsto.comp hp

private theorem exp_eigen (R : NormalizedHeat V) {v : C(Ω,ℝ)} {b : ℝ}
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

private theorem centered_eigen (R : NormalizedHeat V) {v : C(Ω,ℝ)} {a : ℝ}
    (hv : v ≠ 0) (hm : average V.μ v = 0) (ha : a ≠ 0) (he : R.act 1 v = a • v) :
    ‖a‖ ≤ exp (-1) := by
  have hp : 0 < a := by
    have hh := heat_nonneg R zero_le_one v
    rw [emb_inner,← R.symmetric _ zero_le_one,he,map_smul,smul_eq_mul,← emb_inner,real_inner_self_eq_norm_sq] at hh
    have hn := sq_pos_of_ne_zero ((zero_iff V v).not.mpr hv)
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hh hn) ha.symm
  have h := exp_eigen R (b := log a) (v := v) (by rwa [exp_log hp])
  have hl : a ≤ 1 := by
    have hs := R.contraction zero_le_one v
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hp] at hs
    exact le_of_mul_le_mul_right (by simpa using hs : a*‖v‖ ≤ 1*‖v‖) (norm_pos_iff.mpr hv)
  have hlt : a < 1 := lt_of_le_of_ne hl fun hh => hv (R.fixed v hm (by simpa [hh] using h))
  have hb := R.normalized v hv hm (-log a) (neg_pos.mpr (Real.log_neg hp hlt))
    (by simpa only [neg_neg] using h)
  rw [Real.norm_eq_abs,abs_of_pos hp,← Real.log_le_iff_le_exp hp]
  linarith

private abbrev centered (V : System Ω) : Submodule ℝ (K V) :=
  (InnerProductSpace.toDualMap ℝ (K V) (emb V 1)).ker

omit [Measure.IsOpenPosMeasure V.μ] in
private lemma preserves {x : K V} (hx : x ∈ centered V) : R.timeOne x ∈ centered V := by
  change ⟪emb V 1,x⟫ = 0 at hx
  change ⟪emb V 1,R.timeOne.toLinearMap x⟫ = 0
  rw [← R.timeOne_symm,ContinuousLinearMap.coe_coe,timeOne_emb,R.constants _ zero_le_one]
  exact hx

private def reducedOne : centered V →L[ℝ] centered V := R.timeOne.restrict (fun _ => R.preserves)

private lemma reduced_eigen {a : ℝ} (ha : a ≠ 0)
    (he : Module.End.HasEigenvalue R.reducedOne.toLinearMap a) : ‖a‖ ≤ exp (-1) := by
  obtain ⟨x,hx,hne⟩ := he.exists_hasEigenvector
  rw [Module.End.mem_genEigenspace_one] at hx
  have hh : R.timeOne x = a • (x : K V) := congrArg Subtype.val hx
  let v := R.smoothAt x
  have hv : emb V v = a • (x : K V) := hh
  have hv0 : v ≠ 0 := by
    intro h
    rw [h,map_zero] at hv
    exact hne (Subtype.ext ((smul_eq_zero.mp hv.symm).resolve_left ha))
  have hm : average V.μ v = 0 := by
    have hi : emb V v ∈ centered V := hv.symm ▸ (centered V).smul_mem a x.property
    exact (emb_inner V 1 v).symm.trans hi
  apply R.centered_eigen hv0 hm ha
  apply emb_inj V
  rw [← R.timeOne_emb,map_smul,hv,map_smul,hh]

private theorem compact_norm {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {A : X →L[ℝ] X} (hc : IsCompactOperator A)
    (hs : A.toLinearMap.IsSymmetric)
    (h : ∀ a : ℝ, a ≠ 0 → Module.End.HasEigenvalue A.toLinearMap a → ‖a‖ ≤ exp (-1)) :
    ‖A‖ ≤ exp (-1) := by
  let B : NNReal := ⟨exp (-1),(exp_pos _).le⟩
  change ‖A‖₊ ≤ B
  rw [← ENNReal.coe_le_coe,← A.spectralRadius_eq_nnnorm hs.isSelfAdjoint,
    spectralRadius_eq_of_unital]
  apply iSup₂_le
  intro a ha
  rw [ENNReal.coe_le_coe]
  by_cases hz : a = 0
  · simp [hz]
  exact h a hz ((IsCompactOperator.hasEigenvalue_iff_mem_spectrum (T := A) hc hz).mpr ha)

private lemma restricted_bound {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {A : X →L[ℝ] X} (hc : IsCompactOperator A)
    (hs : A.toLinearMap.IsSymmetric) (S : Submodule ℝ X) (hS : IsClosed (S : Set X))
    (hinv : ∀ v ∈ S, A v ∈ S)
    (h : ∀ a : ℝ, a ≠ 0 →
      Module.End.HasEigenvalue (A.restrict hinv).toLinearMap a → ‖a‖ ≤ exp (-1)) :
    ‖A.restrict hinv‖ ≤ exp (-1) := by
  let : CompleteSpace S := hS.completeSpace_coe
  have hc' : IsCompactOperator A.toLinearMap := hc
  exact compact_norm (A := A.restrict hinv) (hc'.restrict' hinv) (hs.restrict_invariant hinv) h

private theorem reduced_norm : ‖R.reducedOne‖ ≤ exp (-1) := by
  let : CompleteSpace (K V) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact restricted_bound (A := R.timeOne) R.timeOne_compact R.timeOne_symm (centered V)
    (ContinuousLinearMap.isClosed_ker (InnerProductSpace.toDualMap ℝ (K V) (emb V 1)))
    (fun _ => R.preserves) (fun a => R.reduced_eigen (a := a))

omit [Measure.IsOpenPosMeasure V.μ] in
private theorem emb_le (V : System Ω) (v : C(Ω,ℝ)) : ‖emb V v‖ ≤ ‖v‖ := by
  have h : ‖J V‖ ≤ 1 := by
    simpa [J,measureUnivNNReal] using ContinuousMap.toLp_norm_le (p := 2) (E := ℝ) (𝕜 := ℝ) V.μ
  exact ((J V).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) h)

private theorem integer_decay (n : ℕ) (v : C(Ω,ℝ)) (hv : average V.μ v = 0) :
    ‖emb V (R.act n v)‖ ≤ exp (-(n:ℝ))*‖v‖ := by
  induction n with
  | zero => simpa [R.zero] using emb_le V v
  | succ n ih =>
    have hz : emb V (R.act n v) ∈ centered V :=
      (emb_inner V 1 _).trans ((R.mass n (by positivity) v).trans hv)
    let w : centered V := ⟨_,hz⟩
    have hh := (R.reducedOne.le_opNorm w).trans (mul_le_mul R.reduced_norm ih
      (norm_nonneg _) (exp_pos _).le)
    rw [Nat.cast_succ,add_comm (n:ℝ),R.evolution _ (by positivity) _ zero_le_one,
      ← R.timeOne_emb,neg_add,exp_add,mul_assoc]
    exact hh

omit [Measure.IsOpenPosMeasure V.μ] in
private lemma one_smoothing (v : C(Ω,ℝ)) :
    ‖R.act 1 v‖ ≤ ‖R.op 1‖ * ‖emb V v‖ := by
  rw [← R.smoothAt_emb]
  have h : ‖forgetL2 V (J V v)‖ ≤ ‖J V v‖ := by
    have ha : ⇑(forgetL2 V (J V v)) =ᵐ[V.μ] ⇑(J V v) :=
      ((Lp.memLp (J V v)).integrable (by norm_num)).coeFn_toL1
    rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae ha]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  exact ((R.op 1).le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

/-- One unit for smoothing, at most one further unit for rounding time. -/
def bound := 2*exp 2*max 1 ‖R.op 1‖

theorem decay (t : ℝ) (ht : 0 ≤ t) (v : C(Ω,ℝ)) (hv : average V.μ v = 0) :
    ‖R.act t v‖ ≤ R.bound/2 * exp (-t) * ‖v‖ := by
  rcases le_total t 1 with hs | hs
  · apply (R.contraction ht v).trans
    apply le_mul_of_one_le_left (norm_nonneg _)
    have h := one_le_exp (show 0 ≤ 2 + -t by linarith)
    rw [exp_add] at h
    unfold bound
    nlinarith only [h,mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) ‖R.op 1‖)
      (mul_pos (exp_pos 2) (exp_pos (-t))).le]
  let n := ⌊t-1⌋₊
  have hn : (n:ℝ) ≤ t-1 := Nat.floor_le (by linarith)
  have hn' : t-1 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hu : 0 ≤ t-(1+n) := by linarith
  have hf : ‖R.act t v‖ ≤ ‖R.act 1 (R.act n v)‖ := by
    have h := R.contraction hu (R.act (1+n) v)
    rw [← R.evolution (1+n) (by positivity) _ hu,sub_add_cancel,
      R.evolution n (by positivity) _ zero_le_one] at h
    exact h
  apply (hf.trans (R.one_smoothing _)).trans
  apply (mul_le_mul (le_max_right (1:ℝ) ‖R.op 1‖) (R.integer_decay n v hv)
    (norm_nonneg _) (by positivity)).trans
  have he : exp (-(n:ℝ)) ≤ exp 2 * exp (-t) := by
    rw [← exp_add,exp_le_exp]; linarith
  unfold bound
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (norm_nonneg v))
    (show 0 ≤ max 1 ‖R.op 1‖ by positivity)).trans_eq
  ring

def flow (hM : R.bound ≤ V.M) : HeatFlow V where
  act := R.act
  full := R.full
  reduced := R.reduced
  zero := R.zero
  evolution := R.evolution
  joint := R.joint
  positive := R.positive
  constants := R.constants
  mass := R.mass
  symmetric := R.symmetric
  first := R.first
  gap t ht v hv := (R.decay t ht v hv).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : R.bound/2 ≤ V.M/2)
      (exp_pos _).le) (norm_nonneg _))

def extension (hM : R.bound ≤ V.M) : HeatExtension (R.flow hM) where
  op := R.op
  agrees := R.agrees
  evolution := R.smoothing_evolution
  mass := R.smoothing_mass
  smooth := R.smooth

end NormalizedHeat
end PlacementProofs
end
