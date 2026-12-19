module
public import Placement.Markov
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology NNReal
namespace PlacementProofs
namespace LocalMild
section FixedPoint

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {H : ℝ → X → X} {F : X → X} {T K L : ℝ}


/-- The integration region includes only positive source times and ends
at the observation time. -/
def kernel (H : ℝ → X → X) (g : ℝ → X) (t : ℝ) :=
  (Iic t).indicator fun r => H (t-r) (g r)

omit [CompleteSpace X] [NormedSpace ℝ X] in
theorem kernel_meas (hH : Continuous (fun p : ℝ × X => H p.1 p.2))
    {g : ℝ → X} (hg : ContinuousOn g (Ioc 0 T)) (t : ℝ) :
    AEStronglyMeasurable (kernel H g t) (volume.restrict (Ioc 0 T)) :=
  ((hH.comp_continuousOn ((continuousOn_const.sub continuousOn_id).prodMk hg)).aestronglyMeasurable
    measurableSet_Ioc).indicator measurableSet_Iic

omit [CompleteSpace X] [NormedSpace ℝ X] in
theorem kernel_bound
    (hn : ∀ t ≥ 0, ∀ x y, ‖H t x-H t y‖ ≤ ‖x-y‖)
    (g f : ℝ → X) (t r : ℝ) :
    ‖kernel H g t r - kernel H f t r‖ ≤ ‖g r-f r‖ := by
  by_cases hr : r ≤ t
  · simpa only [kernel,indicator_of_mem (show r ∈ Iic t from hr)] using hn _ (sub_nonneg.mpr hr) (g r) (f r)
  simp [kernel,hr]

/-- Zero-time data may be rough. Only the free orbit must be continuous
for positive times. The correction is continuous all the way to zero. -/
theorem solve {free : ℝ → X} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hfree : ContinuousOn free (Ioc 0 T)) (hcap : ∀ r ∈ Ioc 0 T, ‖free r‖ ≤ K)
    (hH : Continuous (fun p : ℝ × X => H p.1 p.2))
    (hn : ∀ t ≥ 0, ∀ x y, ‖H t x-H t y‖ ≤ ‖x-y‖)
    (hz : ∀ t ≥ 0, H t 0 = 0)
    (hf : Continuous F) (hf₀ : F 0 = 0)
    (hl : ∀ x, ‖x‖ ≤ 2*K → ∀ y, ‖y‖ ≤ 2*K → ‖F x-F y‖ ≤ L*‖x-y‖)
    (hL : 0 ≤ L) (hsmall : T*L ≤ 1/2) :
    ∃ v : ℝ → X, Continuous v ∧ v 0 = 0 ∧ ∀ t ∈ Icc 0 T, ‖v t‖ ≤ K ∧
      v t = ∫ r in (0:ℝ)..t, H (t-r) (F (free r + v r)) := by
  let S := Metric.closedBall (0 : C(Icc (0:ℝ) T,X)) K
  have hm {u} : u ∈ S ↔ ‖u‖ ≤ K := by simp [S,Metric.mem_closedBall]
  have hs : (0 : C(Icc (0:ℝ) T,X)) ∈ S := hm.mpr (by rwa [norm_zero])
  have : CompleteSpace S := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  let U := fun (u : S) (r : ℝ) => free r + u.val (projIcc 0 T hT r)
  let G := fun (u : S) (r : ℝ) => F (U u r)
  have hg (u) : ContinuousOn (G u) (Ioc 0 T) := hf.comp_continuousOn
    (hfree.add (u.val.continuous.comp continuous_projIcc).continuousOn)
  have hu (u : S) (r) (hr : r ∈ Ioc 0 T) : ‖U u r‖ ≤ 2*K := by
    have he := (u.val.norm_coe_le_norm (projIcc 0 T hT r)).trans (hm.mp u.property)
    unfold U
    rw [two_mul]
    exact (norm_add_le _ _).trans (add_le_add (hcap _ hr) he)
  have hb (u : S) (t : ℝ) : ∀ᵐ r ∂volume.restrict (Ioc 0 T),
      ‖kernel H (G u) t r‖ ≤ L*(2*K) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    by_cases h : r ≤ t
    · rw [kernel,indicator_of_mem (show r ∈ Iic t from h)]
      have he := hn _ (sub_nonneg.mpr h) (G u r) 0
      rw [hz _ (sub_nonneg.mpr h),sub_zero,sub_zero] at he
      have hj := hl _ (hu u r hr) 0 (by rw [norm_zero]; positivity)
      rw [hf₀,sub_zero,sub_zero] at hj
      exact he.trans (hj.trans (mul_le_mul_of_nonneg_left (hu u r hr) hL))
    rw [kernel,indicator_of_notMem (show r ∉ Iic t from h),norm_zero]
    positivity
  let Y := fun (u : S) (t : ℝ) => ∫ r in Ioc 0 T, kernel H (G u) t r
  have hy (u : S) : Continuous (Y u) := by
    refine continuous_iff_continuousAt.mpr fun t =>
      continuousAt_of_dominated (F := kernel H (G u)) (bound := fun _ => L*(2*K))
        (Eventually.of_forall (kernel_meas hH (hg u))) (Eventually.of_forall (hb u))
        (integrable_const _) ?_
    filter_upwards [ae_restrict_of_ae (volume.ae_ne t)] with r hr
    have hc : Continuous (fun q => H (q-r) (G u r)) :=
      hH.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
    change ContinuousAt ((Ici r).indicator (fun q => H (q-r) (G u r))) t
    exact hc.continuousOn.continuousAt_indicator fun h => hr
      (show t = r from frontier_Ici_subset r h).symm
  have hi (u : S) (t) : Integrable (kernel H (G u) t) (volume.restrict (Ioc 0 T)) :=
    (integrable_const _).mono' (kernel_meas hH (hg u) t) (hb u t)
  have hbound (f : ℝ → X) (B : ℝ)
      (h : ∀ᵐ r ∂volume.restrict (Ioc 0 T), ‖f r‖ ≤ B) :
      ‖∫ r in Ioc 0 T, f r‖ ≤ T*B := by
    have he := norm_integral_le_of_norm_le (integrable_const B) h
    simpa [Real.volume_real_Ioc, hT] using he
  let A (u : S) : S := ⟨⟨fun t => Y u t.val, (hy u).comp continuous_subtype_val⟩, by
    apply hm.mpr
    apply (ContinuousMap.norm_le _ hK).mpr
    intro t
    exact (hbound _ _ (hb u t.val)).trans (by nlinarith [mul_le_mul_of_nonneg_right hsmall hK])⟩
  have hA : ContractingWith (1/2 : ℝ≥0) A := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
    simp only [NNReal.coe_div,NNReal.coe_ofNat,NNReal.coe_one]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    change ‖Y u t.val - Y v t.val‖ ≤ _
    unfold Y
    rw [← integral_sub (hi u _) (hi v _)]
    apply (hbound _ (L*‖u.val-v.val‖) ?_).trans
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    apply (kernel_bound hn (G u) (G v) _ _).trans
    apply (hl _ (hu u r hr) _ (hu v r hr)).trans
    unfold U
    rw [add_sub_add_left_eq_sub]
    exact mul_le_mul_of_nonneg_left ((u.val-v.val).norm_coe_le_norm _) hL
  obtain ⟨u,hfix,_⟩ := hA.exists_fixedPoint ⟨0,hs⟩ (by finiteness)
  have eqn (t) (ht : t ∈ Icc 0 T) :
      u.val (projIcc 0 T hT t) = ∫ r in (0:ℝ)..t, H (t-r) (G u r) := by
    have hj : Y u t = u.val ⟨t,ht⟩ := congrArg (fun v : S => v.val ⟨t,ht⟩) hfix
    rw [projIcc_of_mem _ ht,← hj,intervalIntegral.integral_of_le ht.1]
    unfold Y kernel
    rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
      show Iic t ∩ Ioc 0 T = Ioc 0 t by ext r; simp; grind]
  refine ⟨fun r => u.val (projIcc 0 T hT r),u.val.continuous.comp continuous_projIcc,
    ?_,fun t ht => ⟨(u.val.norm_coe_le_norm _).trans (hm.mp u.property),eqn t ht⟩⟩
  simpa using eqn 0 ⟨le_rfl,hT⟩

end FixedPoint

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
abbrev State (Ω : Type*) [TopologicalSpace Ω] := C(Ω,ℝ) × C(Ω,ℝ) × C(Ω,ℝ)

def force (ν : ℝ) (u : State Ω) : State Ω :=
  let a := u.1
  let b := u.2.1
  let c := u.2.2
  (c-c*a*b,c+c*a*b-c*b*b-c*b*b,ν • (c-c*c))

def lip (ν R : ℝ) := 1+9*R^2 + |ν| * (1+2*R)

private theorem product_diff {a b x y : C(Ω,ℝ)} {R d : ℝ}
    (ha : ‖a‖ ≤ R) (hy : ‖y‖ ≤ R) (hx : ‖a-x‖ ≤ d) (hb : ‖b-y‖ ≤ d) :
    ‖a*b-x*y‖ ≤ (2*R)*d := by
  rw [show a*b-x*y = a*(b-y)+(a-x)*y by ring]
  apply (norm_add_le _ _).trans
  have h₁ := (norm_mul_le a (b-y)).trans
    (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
  have h₂ := (norm_mul_le (a-x) y).trans
    (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
  linarith

private theorem cubic_diff {a b c x y z : C(Ω,ℝ)} {R d : ℝ}
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R)
    (hx : ‖a-x‖ ≤ d) (hd : ‖b-y‖ ≤ d) (hc : ‖c-z‖ ≤ d) :
    ‖a*b*c-x*y*z‖ ≤ (3*R^2)*d := by
  rw [show a*b*c-x*y*z = a*b*(c-z)+(a*b-x*y)*z by ring]
  apply (norm_add_le _ _).trans
  have hR := (norm_nonneg _).trans ha
  have h₁ := (norm_mul_le (a*b) (c-z)).trans
    (mul_le_mul ((norm_mul_le a b).trans (mul_le_mul ha hb (norm_nonneg _) hR))
      hc (norm_nonneg _) (mul_nonneg hR hR))
  have h₂ := (norm_mul_le (a*b-x*y) z).trans
    (mul_le_mul (product_diff ha hy hx hd) hz (norm_nonneg _)
      ((norm_nonneg _).trans (product_diff ha hy hx hd)))
  linarith

theorem force_lip {ν R : ℝ} (u : State Ω) (hu : ‖u‖ ≤ R) (v : State Ω) (hv : ‖v‖ ≤ R) :
    ‖force ν u-force ν v‖ ≤ lip ν R*‖u-v‖ := by
  let d := ‖u-v‖
  have hd : ‖u-v‖ ≤ d := le_rfl
  have hR := (norm_nonneg _).trans hu
  have hd₀ : 0 ≤ d := norm_nonneg _
  simp only [Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub] at hu hv hd
  have h₁ := cubic_diff hu.2.2 hu.1 hv.1 hv.2.1 hd.2.2 hd.1 hd.2.1
  have h₂ := cubic_diff hu.2.2 hu.2.1 hv.2.1 hv.2.1 hd.2.2 hd.2.1 hd.2.1
  have h₃ := product_diff hu.2.2 hv.2.2 hd.2.2 hd.2.2
  change ‖force ν u-force ν v‖ ≤ lip ν R*d
  have h₄ : (1+9*R^2)*d ≤ lip ν R*d :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hd₀
  have h₅ : |ν| * (1+2*R) * d ≤ lip ν R*d :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hd₀
  simp only [force,Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub]
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ h₄
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (by linarith [hd.2.2,mul_nonneg (sq_nonneg R) hd₀])
  · apply le_trans _ h₄
    rw [sub_sub_sub_comm,sub_sub_sub_comm (u.2.2 + _),add_sub_add_comm]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (norm_sub_le _ _) h₂).trans
    apply (add_le_add (add_le_add (norm_add_le _ _) h₂) le_rfl).trans
    linarith [hd.2.2]
  · apply le_trans _ h₅
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,sub_sub_sub_comm, mul_assoc |ν|]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (by linarith [hd.2.2])) (abs_nonneg _)

variable [MeasurableSpace Ω] [BorelSpace Ω] {V : System Ω} (R : HeatFlow V)

def flow (k t : ℝ) (u : State Ω) : State Ω :=
  (R.act (V.x*t) u.1,R.act (V.y*t) u.2.1,R.act (k*t) u.2.2)

theorem flow_cont (k : ℝ) (hk : 0 ≤ k) :
    Continuous (fun p : ℝ × State Ω => flow R k (max 0 p.1) p.2) := by
  have aux (d : ℝ) (hd : 0 ≤ d) (f : State Ω → C(Ω,ℝ)) (hf : Continuous f) :
      Continuous (fun p : ℝ × State Ω => R.act (d*max 0 p.1) (f p.2)) :=
    R.joint.comp_continuous
      ((continuous_const.mul (continuous_const.max continuous_fst)).prodMk
        (hf.comp continuous_snd)) (fun _ => ⟨mul_nonneg hd (le_max_left _ _),trivial⟩)
  exact (aux _ V.slow.le _ continuous_fst).prodMk
    ((aux _ (V.slow.le.trans V.order) _ (continuous_fst.comp continuous_snd)).prodMk
      (aux _ hk _ (continuous_snd.comp continuous_snd)))

theorem flow_norm {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) (u v : State Ω) :
    ‖flow R k t u-flow R k t v‖ ≤ ‖u-v‖ := by
  simp only [flow,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,← map_sub]
  exact max_le_max (R.contraction (mul_nonneg V.slow.le ht) _)
    (max_le_max (R.contraction (mul_nonneg (V.slow.le.trans V.order) ht) _)
      (R.contraction (mul_nonneg hk ht) _))

def horizon (ν K : ℝ) := 1 / (2*lip ν (2*K))

theorem horizon_pos (ν : ℝ) {K : ℝ} (hK : 0 ≤ K) : 0 < horizon ν K := by
  unfold horizon lip
  positivity

def orbit (a b : C(Ω,ℝ)) (c : ℝ → C(Ω,ℝ)) (t : ℝ) : State Ω :=
  (R.act (V.x*t) a,R.act (V.y*t) b,c t)

/-- For A and B use the continuous free heat trajectories. For C any
bounded, positive-time continuous heat trajectory suffices, even when
the initial profile is only measurable. The existence time depends
only on the growth rate and a common bound for the three fields. -/
theorem start {T K k : ℝ} (hT : 0 ≤ T) (hk : 0 ≤ k)
    (ht : T ≤ horizon V.ν K)
    {a b : C(Ω,ℝ)} {c : ℝ → C(Ω,ℝ)}
    (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ K)
    (hc : ContinuousOn c (Ioc 0 T)) (hcap : ∀ r ∈ Ioc 0 T, ‖c r‖ ≤ K) :
    ∃ v : ℝ → State Ω, Continuous v ∧ v 0 = 0 ∧ ∀ t ∈ Icc 0 T, ‖v t‖ ≤ K ∧
      v t = ∫ r in (0:ℝ)..t, flow R k (t-r) (force V.ν (orbit R a b c r + v r)) := by
  have hK := (norm_nonneg _).trans ha
  have aux (u : C(Ω,ℝ)) (d : ℝ) (hd : 0 ≤ d) :
      ContinuousOn (fun t => R.act (d*t) u) (Ioc 0 T) :=
    R.joint.comp ((continuousOn_const.mul continuousOn_id).prodMk continuousOn_const)
      fun _ h => ⟨mul_nonneg hd h.1.le,trivial⟩
  have hfree : ContinuousOn (orbit R a b c) (Ioc 0 T) :=
    (aux a _ V.slow.le).prodMk ((aux b _ (V.slow.le.trans V.order)).prodMk hc)
  have hbound (r : ℝ) (hr : r ∈ Ioc 0 T) : ‖orbit R a b c r‖ ≤ K := by
    simp only [orbit,Prod.norm_def,max_le_iff]
    exact ⟨(R.contraction (mul_nonneg V.slow.le hr.1.le) _).trans ha,
      (R.contraction (mul_nonneg (V.slow.le.trans V.order) hr.1.le) _).trans hb,hcap r hr⟩
  have hl : 0 < lip V.ν (2*K) := by unfold lip; positivity
  have hs : T*lip V.ν (2*K) ≤ 1/2 := by
    have := (le_div_iff₀ (by positivity : 0 < 2*lip V.ν (2*K))).mp ht
    linarith
  obtain ⟨v,hv,hv₀,he⟩ := solve (H := fun t => flow R k (max 0 t)) (F := force V.ν)
    hT hK hfree hbound (flow_cont R k hk)
    (fun _ _ => flow_norm R hk (le_max_left _ _))
    (by intros; simp [flow])
    (by unfold force; fun_prop) (by simp [force])
    force_lip hl.le hs
  refine ⟨v,hv,hv₀,fun t ht => ⟨(he t ht).1,(he t ht).2.trans ?_⟩⟩
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht.1] at hr
  simp only [max_eq_right (sub_nonneg.mpr hr.2)]

end LocalMild
end PlacementProofs
end
