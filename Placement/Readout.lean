module
public import Placement.Mean
public import Placement.Return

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

def reading (μ : Measure Ω) [IsProbabilityMeasure μ] (ψ : C(Ω,ℝ)) (x : ℝ)
    (a : ℝ → C(Ω,ℝ)) (t : ℝ) := exp (x*t)*moment μ ψ (a t)

theorem reading_deriv {t : ℝ} (h : DifferentiableAt ℝ a t) (ψ : C(Ω,ℝ)) (x : ℝ) :
    HasDerivAt (reading μ ψ x a) (exp (x*t)*(x*moment μ ψ (a t)+moment μ ψ (deriv a t))) t := by
  have hd := (((hasDerivAt_id' t).const_mul x).exp).mul (test_deriv μ ψ h.hasDerivAt)
  convert hd using 1
  · rfl
  · ring

theorem Experiment.readoutRates (h : Experiment μ n C M ν x y T k δ a₀ L P ψ a b c H m z)
    (hψ : moment μ ψ 1 = 0) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    let u := average μ (a t)
    let v := average μ (b t)
    let A := reading μ ψ x a
    let B := reading μ ψ x b
    let r := restA (m t) u v δ (a t) (b t) (c t)
    let s := restB (m t) u v δ (a t) (b t) (c t)
    HasDerivAt A (-m t*(A t+B t) + exp (x*t)*z t*(-u-v) + exp (x*t)*moment μ ψ r) t ∧
    HasDerivAt B (m t*(A t-3*B t) - (y-x)*B t + exp (x*t)*z t*(u-3*v) +
      exp (x*t)*moment μ ψ s) t := by
  intro u v A B r s
  obtain ⟨ea,eb⟩ := readout_equations _ (h.modeTest ht) hψ (m t) u v
  have ha := reading_deriv (μ := μ) (h.eqn t ht).first.differentiableAt ψ x
  have hb := reading_deriv (μ := μ) (h.eqn t ht).second.differentiableAt ψ x
  rw [ea,← h.mode t ht] at ha
  rw [eb,← h.mode t ht] at hb
  constructor
  · convert ha using 1
    dsimp only [A,B,reading,r]
    ring
  · convert hb using 1
    dsimp only [A,B,reading,s]
    ring

/-- Pair the forced trajectory with the adjoint run back from observation.
The homogeneous terms cancel before we estimate either error. -/
theorem pair_forced {A B m p q : ℝ → ℝ} {d t R S : ℝ}
    (h : Adjoint (fun r => m (T-r)) p q d) (ht : t ≤ T)
    (ha : HasDerivAt A (-m t*(A t+B t)+R) t)
    (hb : HasDerivAt B (m t*(A t-3*B t)-d*B t+S) t) :
    HasDerivAt (fun u => p (T-u)*A u - q (T-u)*B u)
      (p (T-t)*R - q (T-t)*S) t := by
  have hr := (hasDerivAt_id' t).const_sub T
  have hp := (h.2.2.1 _ (sub_nonneg.mpr ht)).comp t hr
  have hq := (h.2.2.2 _ (sub_nonneg.mpr ht)).comp t hr
  have hd := (hp.mul ha).sub (hq.mul hb)
  simp only [Function.comp_def,sub_sub_cancel] at hd
  convert hd using 1
  all_goals ring

theorem integral_defect {A F G : ℝ → ℝ} (ht : 0 ≤ T)
    (ha : ContinuousOn A (Icc 0 T)) (hf : ContinuousOn F (Icc 0 T))
    (hg : ContinuousOn G (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, ∃ e, HasDerivAt A (F t + e) t ∧ |e| ≤ G t) :
    |A T - A 0 - ∫ r in (0:ℝ)..T, F r| ≤ ∫ r in (0:ℝ)..T, G r := by
  have hc (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 T)) :
      ContinuousOn (fun t => ∫ r in (0:ℝ)..t, w r) (Icc 0 T) := by
    have hh := intervalIntegral.continuousOn_primitive_interval'
      (hw.intervalIntegrable_of_Icc (μ := volume) ht) left_mem_uIcc
    rwa [uIcc_of_le ht] at hh
  have hi (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 T)) (t : ℝ) (h : t ∈ Ioo 0 T) :
      HasDerivAt (fun u => ∫ r in (0:ℝ)..u, w r) (w t) t := by
    have hu := hw.mono Ioo_subset_Icc_self
    exact intervalIntegral.integral_hasDerivAt_right
      ((hw.mono (Icc_subset_Icc le_rfl h.2.le)).intervalIntegrable_of_Icc h.1.le)
      (hu.stronglyMeasurableAtFilter isOpen_Ioo t h)
      (hu.continuousAt (isOpen_Ioo.mem_nhds h))
  choose! e he hb using hd
  refine damped_error (a := fun _ => 0) (A := fun _ => 0) (b := e)
    (u := fun t => A t - A 0 - ∫ r in (0:ℝ)..t, F r)
    ht ((ha.sub continuousOn_const).sub (hc F hf)) continuousOn_const (hc G hg)
    (by simp) (by simp) (fun t _ => hasDerivAt_const _ _) ?_ (hi G hg) (by simp) ?_
  · intro t h
    simpa only [add_sub_cancel_left] using! ((he t h).sub_const (A 0)).sub (hi F hf t h)
  · simpa using hb

def feedback (x T : ℝ) (z p q u v : ℝ → ℝ) (t : ℝ) :=
  exp (x*t)*z t*(p (T-t)*(-u t-v t) - q (T-t)*(u t-3*v t))

def response (p q A B : ℝ → ℝ) (T t : ℝ) := p (T-t)*A t-q (T-t)*B t

theorem Experiment.response_deriv
    (h : Experiment μ n C M ν x y T k δ a₀ L P ψ a b c H m z)
    (hψ : moment μ ψ 1 = 0) {p q : ℝ → ℝ}
    (had : Adjoint (fun r => m (T-r)) p q (y-x))
    (hxy : x ≤ y) (hm : ∀ r ≥ 0, 0 ≤ m (T-r))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    let u := fun r => average μ (a r)
    let v := fun r => average μ (b r)
    let r := restA (m t) (u t) (v t) δ (a t) (b t) (c t)
    let s := restB (m t) (u t) (v t) δ (a t) (b t) (c t)
    ∃ e, HasDerivAt (response p q (reading μ ψ x a) (reading μ ψ x b) T)
      (feedback x T z p q u v t + e) t ∧
      |e| ≤ exp (x*t) * (|moment μ ψ r| + |moment μ ψ s|) := by
  intro u v r s
  obtain ⟨ha,hb⟩ := h.readoutRates hψ ht
  rw [add_assoc] at ha hb
  have hd := pair_forced had ht.2.le ha hb
  refine ⟨exp (x*t)*(p (T-t)*moment μ ψ r - q (T-t)*moment μ ψ s),?_,?_⟩
  · convert hd using 1
    · rfl
    dsimp only [feedback,u,v,r,s]
    ring
  · obtain ⟨hp,hq⟩ := row_unit (sub_nonneg.mpr hxy) hm had (sub_nonneg.mpr ht.2.le)
    rw [abs_mul,abs_of_pos (exp_pos _)]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hp)
      (mul_le_of_le_one_left (abs_nonneg _) hq)

theorem Experiment.response_bound
    (h : Experiment μ n C M ν x y T k δ a₀ L P ψ a b c H m z)
    (hψ : moment μ ψ 1 = 0) (ht : 0 ≤ T) {p q G : ℝ → ℝ}
    (had : Adjoint (fun r => m (T-r)) p q (y-x))
    (hxy : x ≤ y) (hm : ∀ r ≥ 0, 0 ≤ m (T-r))
    (ha : ContinuousOn a (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hg : ContinuousOn G (Icc 0 T))
    (herr : ∀ t ∈ Ioo 0 T,
      let u := average μ (a t)
      let v := average μ (b t)
      exp (x*t) * (|moment μ ψ (restA (m t) u v δ (a t) (b t) (c t))| +
        |moment μ ψ (restB (m t) u v δ (a t) (b t) (c t))|) ≤ G t) :
    |reading μ ψ x a T - p T * moment μ ψ ψ -
      ∫ t in (0:ℝ)..T, feedback x T z p q (fun r => average μ (a r))
        (fun r => average μ (b r)) t| ≤ ∫ t in (0:ℝ)..T, G t := by
  have hp : ContinuousOn (fun t => p (T-t)) (Icc 0 T) := by
    intro t ht'
    exact ((had.2.2.1 _ (sub_nonneg.mpr ht'.2)).continuousAt.comp
      (show ContinuousAt (fun r => T-r) t by fun_prop)).continuousWithinAt
  have hq : ContinuousOn (fun t => q (T-t)) (Icc 0 T) := by
    intro t ht'
    exact ((had.2.2.2 _ (sub_nonneg.mpr ht'.2)).continuousAt.comp
      (show ContinuousAt (fun r => T-r) t by fun_prop)).continuousWithinAt
  have he : ContinuousOn (fun t => exp (x*t)) (Icc 0 T) := by fun_prop
  have hu : ContinuousOn (fun t => average μ (a t)) (Icc 0 T) :=
    (testCLM μ 1).continuous.comp_continuousOn ha
  have hv : ContinuousOn (fun t => average μ (b t)) (Icc 0 T) :=
    (testCLM μ 1).continuous.comp_continuousOn hb
  have hA : ContinuousOn (reading μ ψ x a) (Icc 0 T) :=
    he.mul ((testCLM μ ψ).continuous.comp_continuousOn ha)
  have hB : ContinuousOn (reading μ ψ x b) (Icc 0 T) :=
    he.mul ((testCLM μ ψ).continuous.comp_continuousOn hb)
  have hr : ContinuousOn (response p q (reading μ ψ x a) (reading μ ψ x b) T)
      (Icc 0 T) := (hp.mul hA).sub (hq.mul hB)
  have hf : ContinuousOn (feedback x T z p q (fun r => average μ (a r))
      (fun r => average μ (b r))) (Icc 0 T) :=
    (he.mul h.modeCont).mul ((hp.mul (hu.neg.sub hv)).sub
      (hq.mul (hu.sub (continuousOn_const.mul hv))))
  have hs := integral_defect ht hr hf hg (by
    intro t ht'
    obtain ⟨e,hd,he'⟩ := h.response_deriv hψ had hxy hm ht'
    exact ⟨e,hd,he'.trans (herr t ht')⟩)
  simpa only [response,sub_self,had.1,had.2.1,one_mul,zero_mul,sub_zero,
    reading,mul_zero,exp_zero,h.traceA,h.traceB,map_zero] using hs


/-- Exact conversion of the mean forcing term to the reversed-time
integral. The two normalizations cancel, even for a very small mean. -/
theorem feedback_to_return {u v p q z : ℝ → ℝ} (hν : ν ≤ x) (hk : 0 < k) (hT : 0 ≤ T)
    (hm : meanMass ν (x-ν+k) T ≠ 0) :
    (∫ t in (0:ℝ)..T, feedback x T z p q u v t) =
      returnScale (x-ν) T k * finiteReturn x k T
        (fun r => exp (k*(T-r))*z (T-r)) p q
        (fun r => (u (T-r)/meanMass ν (x-ν+k) T, v (T-r)/meanMass ν (x-ν+k) T)) := by
  have hrev := intervalIntegral.integral_comp_sub_left (a := 0) (b := T)
    (feedback x T z p q u v) T
  rw [sub_self,sub_zero] at hrev
  rw [← hrev,finiteReturn,← intervalIntegral.integral_of_le hT,
    ← intervalIntegral.integral_const_mul, ← depositLength_scale hν hk T]
  apply intervalIntegral.integral_congr
  intro r _
  change feedback _ _ _ _ _ _ _ _ = meanMass ν (x-ν+k) T * exp ((x-k)*T) * _
  have he : exp (x*(T-r)) = exp ((x-k)*T)*exp (-(x-k)*r)*exp (k*(T-r)) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  simp only [feedback,returnTerm,reaction,sub_sub_cancel,he]
  field_simp


/-- An integrable envelope retaining all three distinct scales. -/
def readoutCost (x D M K δ₀ : ℝ) (G g U : ℝ → ℝ) (t : ℝ) :=
  K * (6 * D * G t + 4 * δ₀ * (M^2 * (exp (x*t)*G t) + 2*D * (g t*U t)))

theorem readoutCost_integral {D K δ₀ : ℝ} {G g U : ℝ → ℝ} (ht : 0 ≤ T)
    (hG : ContinuousOn G (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hu : ContinuousOn U (Icc 0 T)) :
    (∫ r in (0:ℝ)..T, readoutCost x D M K δ₀ G g U r) =
      K * (6*D*(∫ r in (0:ℝ)..T, G r) + 4*δ₀ *
        (M^2 * returnHistory x G T + 2*D*(∫ r in (0:ℝ)..T, g r*U r))) := by
  have hi := hG.intervalIntegrable_of_Icc (μ := volume) ht
  have hj : IntervalIntegrable (fun r => exp (x*r)*G r) volume 0 T := ((show ContinuousOn (fun r => exp (x*r)) (Icc 0 T) by fun_prop).mul hG
    ).intervalIntegrable_of_Icc (μ := volume) ht
  have hh : IntervalIntegrable (fun r => g r*U r) volume 0 T := (hg.mul hu).intervalIntegrable_of_Icc (μ := volume) ht
  unfold readoutCost returnHistory
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi.const_mul _)
    (((hj.const_mul _).add (hh.const_mul _)).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hj.const_mul _) (hh.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

end PlacementProofs






