module
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology

noncomputable section
namespace PlacementProofs

/-- The logistic concentration in centered time. -/
def gate (ν t : ℝ) : ℝ := 1 / (1 + exp (-ν * t))

/-- Cumulative exposure through centered time t. -/
def exposure (ν t : ℝ) : ℝ := log (1 + exp (ν*t)) / ν

/-- Backward row equation for the first mode, with row (p,-q). -/
def Adjoint (a p q : ℝ → ℝ) (d : ℝ) : Prop :=
  p 0 = 1 ∧ q 0 = 0 ∧
  (∀ t ≥ 0, HasDerivAt p (-a t * (p t + q t)) t) ∧
  (∀ t ≥ 0, HasDerivAt q (a t * (p t - 3*q t) - d*q t) t)

private theorem min_deriv {T t D : ℝ} {f : ℝ → ℝ} (ht : t ∈ Icc 0 T)
    (hm : IsMinOn f (Icc 0 T) t) (hn : f t < 0) (hi : 0 ≤ f 0)
    (hd : HasDerivAt f D t) : D ≤ 0 := by
  have h : 0 < t := ht.1.lt_of_ne (by intro e; rw [← e] at hn; exact hn.not_ge hi)
  apply le_of_tendsto hd.tendsto_slope_zero_left
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (neg_neg_of_pos h))] with u hu hv
  change u < 0 at hu
  change -t < u at hv
  have hs : f t ≤ f (t+u) := hm (show t+u ∈ Icc 0 T from
    ⟨by linarith, by linarith [ht.2]⟩)
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hu.le) (sub_nonneg.mpr hs)

private lemma weight {g : ℝ → ℝ} {D t : ℝ} (c : ℝ) (hg : HasDerivAt g D t) :
    HasDerivAt (fun s => exp (c*s) * g s) (exp (c*t) * (c*g t + D)) t := by
  convert (((hasDerivAt_id' t).const_mul c).exp.mul hg) using 1
  ring

/-- The adjoint cone also holds for non-logistic time-dependent rates in (0,1]. -/
theorem adjoint_cone {a p q : ℝ → ℝ} {d : ℝ}
    (hd : 0 ≤ d) (ha : ∀ t ≥ 0, 0 < a t ∧ a t ≤ 1) (h : Adjoint a p q d)
    {T : ℝ} (hT : 0 ≤ T) : 0 ≤ q T ∧ q T < p T ∧ p T ≤ 1 := by
  obtain ⟨p0, q0, hp, hq⟩ := h
  let u := fun t => p t - q t
  have u0 : u 0 = 1 := by simp [u, p0, q0]
  have hu (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt u (-2*a t*u t + d*q t) t := by
    convert (hp t ht).sub (hq t ht) using 1
    unfold u
    ring
  have nonneg (R : ℝ) (hR : 0 ≤ R) : 0 ≤ u R ∧ 0 ≤ q R := by
    let U := fun t => exp (-d*t)*u t
    let V := fun t => exp (-d*t)*q t
    have e : (Icc 0 R).Nonempty := nonempty_Icc.mpr hR
    obtain ⟨s, hs, hms⟩ := isCompact_Icc.exists_isMinOn e (show ContinuousOn U (Icc 0 R)
      from fun t ht => (weight (-d) (hu t ht.1)).continuousAt.continuousWithinAt)
    obtain ⟨r, hr, hmr⟩ := isCompact_Icc.exists_isMinOn e (show ContinuousOn V (Icc 0 R)
      from fun t ht => (weight (-d) (hq t ht.1)).continuousAt.continuousWithinAt)
    have mn : 0 ≤ U s ∧ 0 ≤ V r := by
      rcases le_total (U s) (V r) with he | he
      · suffices 0 ≤ U s from ⟨this, this.trans he⟩
        by_contra! hn
        have hle : u s ≤ q s := (mul_le_mul_iff_right₀ (exp_pos (-d*s))).mp
          (he.trans (hmr hs))
        have hus : u s < 0 := neg_of_mul_neg_right hn (exp_pos _).le
        have hdiff := min_deriv hs hms hn (by simp [U,u0]) (weight (-d) (hu s hs.1))
        have hpos : 0 < -d*u s + (-2*a s*u s + d*q s) := by
          nlinarith [mul_neg_of_pos_of_neg (ha s hs.1).1 hus, mul_le_mul_of_nonneg_left hle hd]
        exact (mul_pos (exp_pos _) hpos).not_ge hdiff
      · suffices 0 ≤ V r from ⟨this.trans he, this⟩
        by_contra! hn
        have hle : q r ≤ u r := (mul_le_mul_iff_right₀ (exp_pos (-d*r))).mp
          (he.trans (hms hr))
        have hqr : q r < 0 := neg_of_mul_neg_right hn (exp_pos _).le
        have hdiff := min_deriv hr hmr hn (by simp [V,q0]) (weight (-d) (hq r hr.1))
        unfold u at hle
        have hpos : 0 < -d*q r + (a r * (p r - 3*q r) - d*q r) := by
          nlinarith [mul_pos (ha r hr.1).1 (show 0 < p r - 3*q r by linarith),
            mul_nonpos_of_nonneg_of_nonpos hd hqr.le]
        exact (mul_pos (exp_pos _) hpos).not_ge hdiff
    have hU : 0 ≤ U R := mn.1.trans (hms (right_mem_Icc.mpr hR))
    have hV : 0 ≤ V R := mn.2.trans (hmr (right_mem_Icc.mpr hR))
    exact ⟨nonneg_of_mul_nonneg_right hU (exp_pos _), nonneg_of_mul_nonneg_right hV (exp_pos _)⟩
  have inc : MonotoneOn (fun t => exp (2*t)*u t) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t ht => (weight 2 (hu t ht)).continuousAt.continuousWithinAt
    · exact fun t ht => (weight 2 (hu t (interior_subset ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 ≤ t := interior_subset ht
      rw [(weight 2 (hu t ht')).deriv]
      apply mul_nonneg (exp_pos _).le
      nlinarith [mul_nonneg hd (nonneg t ht').2,
        mul_nonneg (sub_nonneg.mpr (ha t ht').2) (nonneg t ht').1]
  have dec : AntitoneOn p (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t ht => (hp t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hp t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 ≤ t := interior_subset ht
      rw [(hp t ht').deriv]
      apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ha t ht').1.le)
      have hnn := nonneg t ht'
      unfold u at hnn
      linarith
  have hpos : 0 < exp (2*T)*u T :=
    lt_of_lt_of_le (by simp [u0]) (inc (self_mem_Ici) hT hT)
  exact ⟨(nonneg T hT).2, sub_pos.mp (pos_of_mul_pos_right hpos (exp_pos _).le),
    (dec self_mem_Ici hT hT).trans p0.le⟩


/-- Reaction matrix J acting on columns. -/
def reaction (w : ℝ × ℝ) : ℝ × ℝ := (-w.1 - w.2, w.1 - 3*w.2)

/-- J + 2 Id. -/
def shifted (w : ℝ × ℝ) : ℝ × ℝ := reaction w + (2 : ℝ) • w

theorem shifted_square (w : ℝ × ℝ) : shifted (shifted w) = 0 := by
  ext <;> simp [shifted, reaction] <;> ring

/-- The reaction flow in exposure time. -/
def reactionFlow (v : ℝ) (w : ℝ × ℝ) := exp (-2*v) • (w + v • shifted w)

theorem reactionFlow_zero (w : ℝ × ℝ) : reactionFlow 0 w = w := by
  simp [reactionFlow]

theorem reactionFlow_ode (v : ℝ) (w : ℝ × ℝ) :
    HasDerivAt (fun t => reactionFlow t w) (reaction (reactionFlow v w)) v := by
  have e := ((hasDerivAt_id' v).const_mul (-2 : ℝ)).exp
  have h (a b : ℝ) := e.mul (((hasDerivAt_id' v).mul_const b).const_add a)
  convert (h w.1 (shifted w).1).prodMk (h w.2 (shifted w).2) using 1
  all_goals ext <;> simp [reactionFlow, shifted, reaction] <;> ring

/-- Action of J exp(v J) J on e₁, paired with the backward row. -/
def coupling (v P Q : ℝ) : ℝ :=
  let w := reaction (reactionFlow v (reaction (1,0)))
  P*w.1 - Q*w.2

theorem coupling_eq (v P Q : ℝ) :
    coupling v P Q = 4 * exp (-2*v) * (v*(P-Q) + Q) := by
  simp [coupling, reactionFlow, shifted, reaction]
  ring

/-- Equation (3) before integration. -/
def kernelDensity (ν s x b : ℝ) (p q : ℝ → ℝ) (r : ℝ) : ℝ :=
  exp (-(x-b)*r) * gate ν (s-r) * (1-gate ν (s-r)) *
    coupling (exposure ν (s-r)) (p r) (q r)

/-- The first-mode return integral. -/
def returnKernel (ν s x b : ℝ) (p q : ℝ → ℝ) :=
  ∫ r in Ioi (0 : ℝ), kernelDensity ν s x b p q r

theorem gate_bounds (ν t : ℝ) : 0 < gate ν t ∧ gate ν t < 1 := by
  unfold gate
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith [exp_pos (-ν*t)])⟩

theorem exposure_pos {ν : ℝ} (hν : 0 < ν) (t : ℝ) : 0 < exposure ν t :=
  div_pos (log_pos (by linarith [exp_pos (ν*t)])) hν

theorem exposure_mono {ν : ℝ} (hν : 0 < ν) : Monotone (exposure ν) := by
  intro u v h
  exact div_le_div_of_nonneg_right
    (log_le_log (by positivity) (add_le_add_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left h hν.le)) _)) hν.le

theorem density_bounds {ν s x b d : ℝ} {p q : ℝ → ℝ}
    (hν : 0 < ν) (hd : 0 ≤ d) (h : Adjoint (fun t => gate ν (s-t)) p q d)
    {r : ℝ} (hr : 0 ≤ r) :
    0 < kernelDensity ν s x b p q r ∧
    kernelDensity ν s x b p q r ≤ 4*(exposure ν s + 1)*exp (-(x-b)*r) := by
  obtain ⟨hq, hpq, hp⟩ := adjoint_cone hd
    (fun t _ => ⟨(gate_bounds ν (s-t)).1, (gate_bounds ν (s-t)).2.le⟩) h hr
  have hv := exposure_pos hν (s-r)
  have hv' := exposure_mono hν (sub_le_self s hr)
  have hb : exposure ν (s-r)*(p r-q r) + q r ≤ exposure ν s + 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (show p r-q r ≤ 1 by linarith) hv.le]
  obtain ⟨hg,hg'⟩ := gate_bounds ν (s-r)
  have hu := sub_pos.mpr hpq
  have hg0 := sub_pos.mpr hg'
  unfold kernelDensity
  rw [coupling_eq]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ exp (-(x-b)*r) * 1 * 1 * (4 * 1 * (exposure ν s + 1)) := by
      have he : exp (-2*exposure ν (s-r)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      have hg1 : 1-gate ν (s-r) ≤ 1 := by linarith
      gcongr
    _ = _ := by ring

theorem density_integrable {ν s x b d : ℝ} {p q : ℝ → ℝ}
    (hν : 0 < ν) (hd : 0 ≤ d) (h : Adjoint (fun t => gate ν (s-t)) p q d)
    (hb : b < x) : IntegrableOn (kernelDensity ν s x b p q) (Ioi 0) := by
  have hc : ContinuousOn (kernelDensity ν s x b p q) (Ioi 0) := by
    have hp : ContinuousOn p (Ioi 0) := fun r hr =>
      (h.2.2.1 r (le_of_lt hr)).continuousAt.continuousWithinAt
    have hq : ContinuousOn q (Ioi 0) := fun r hr =>
      (h.2.2.2 r (le_of_lt hr)).continuousAt.continuousWithinAt
    unfold kernelDensity
    simp_rw [coupling_eq]
    unfold exposure gate
    fun_prop (disch := intros; positivity)
  have he := integrableOn_exp_mul_Ioi (a := -(x-b)) (by linarith) 0
  apply (he.const_mul (4*(exposure ν s + 1))).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hh := density_bounds (x := x) (b := b) hν hd h (le_of_lt hr)
  rw [Real.norm_of_nonneg hh.1.le]
  exact hh.2

/-- Strict positivity on the entire range b < x, for any solution of the
backward first-mode equation. No sign or integrability hypotheses on p,q. -/
theorem returnKernel_pos {ν s x b d : ℝ} {p q : ℝ → ℝ}
    (hν : 0 < ν) (hd : 0 ≤ d) (h : Adjoint (fun t => gate ν (s-t)) p q d)
    (hb : b < x) : 0 < returnKernel ν s x b p q := by
  have hh (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : 0 < kernelDensity ν s x b p q r :=
    (density_bounds hν hd h (le_of_lt hr)).1
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] kernelDensity ν s x b p q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (hh r hr).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn (density_integrable hν hd h hb)).mpr
  exact lt_of_lt_of_le (isOpen_Ioi.measure_pos volume (show (Ioi (0 : ℝ)).Nonempty from nonempty_Ioi))
    (measure_mono fun r hr => ⟨(hh r hr).ne', hr⟩)

/-- Continuity in the catalyst diffusion rate throughout b < x. -/
theorem returnKernel_continuousAt {ν s x b d : ℝ} {p q : ℝ → ℝ}
    (hν : 0 < ν) (hd : 0 ≤ d) (h : Adjoint (fun t => gate ν (s-t)) p q d)
    (hb : b < x) : ContinuousAt (fun c => returnKernel ν s x c p q) b := by
  obtain ⟨u, hbu, hux⟩ := exists_between hb
  have he := integrableOn_exp_mul_Ioi (a := -(x-u)) (by linarith) 0
  refine continuousAt_of_dominated (F := fun c => kernelDensity ν s x c p q)
    ?_ ?_ (he.const_mul (4*(exposure ν s + 1))) ?_
  · filter_upwards [gt_mem_nhds hb] with c hc
    exact (density_integrable hν hd h hc).aestronglyMeasurable
  · filter_upwards [gt_mem_nhds hbu] with c hc
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := hr
    have hh := density_bounds (x := x) (b := c) hν hd h hr'.le
    rw [Real.norm_of_nonneg hh.1.le]
    refine hh.2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith : -(x-c) ≤ -(x-u)) hr'.le)) ?_)
    have := exposure_pos hν s
    positivity
  · exact Eventually.of_forall fun r => by unfold kernelDensity; fun_prop

end PlacementProofs
end
