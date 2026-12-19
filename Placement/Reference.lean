module
public import Placement.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology

noncomputable section
namespace PlacementProofs

/-- Euclidean amplitude, distinct from the product topology's max norm. -/
def amplitude (x : ℝ × ℝ) : ℝ := √(x.1^2+x.2^2)

theorem amplitude_nonneg (x : ℝ × ℝ) : 0 ≤ amplitude x := sqrt_nonneg _

theorem amplitude_sq (x : ℝ × ℝ) : amplitude x ^ 2 = x.1^2+x.2^2 :=
  sq_sqrt (by positivity)

theorem amplitude_continuous : Continuous amplitude := by unfold amplitude; fun_prop

theorem dist_le_amplitude (x y : ℝ × ℝ) : dist x y ≤ amplitude (x-y) := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
  have hs := amplitude_sq (x-y)
  simp only [Prod.fst_sub,Prod.snd_sub] at hs
  constructor
  · nlinarith [amplitude_nonneg (x-y), sq_abs (x.1-y.1), sq_nonneg (x.2-y.2)]
  · nlinarith [amplitude_nonneg (x-y), sq_abs (x.2-y.2), sq_nonneg (x.1-y.1)]

/-- The physical two-component mode at absolute time t. -/
def ModeAt (a : ℝ → ℝ) (d : ℝ) (f : ℝ → ℝ × ℝ) (t : ℝ) : Prop :=
  HasDerivAt f (-a t*((f t).1+(f t).2), a t*((f t).1-3*(f t).2)-d*(f t).2) t

private theorem dot_le (x y : ℝ × ℝ) : x.1*y.1+x.2*y.2 ≤ amplitude x * amplitude y := by
  have hs : (amplitude x * amplitude y)^2 - (x.1*y.1+x.2*y.2)^2 =
      (x.1*y.2 - x.2*y.1)^2 := by
    rw [mul_pow, amplitude_sq, amplitude_sq]
    ring
  nlinarith [sq_nonneg (x.1*y.2-x.2*y.1),mul_nonneg (amplitude_nonneg x) (amplitude_nonneg y)]

/-- Dissipativity bounds the change in amplitude by the accumulated
forcing. Regularization by ε avoids division by zero at a zero of z. -/
private theorem energy_budget {u v : ℝ} {z : ℝ → ℝ × ℝ} {B g : ℝ → ℝ}
    (huv : u ≤ v) (hB : ∀ t ∈ Icc u v, HasDerivAt B (g t) t)
    (h : ∀ t ∈ Icc u v, ∃ w : ℝ × ℝ, HasDerivAt z w t ∧
      (z t).1*w.1+(z t).2*w.2 ≤ amplitude (z t)*g t ∧ 0 ≤ g t) :
    amplitude (z v) ≤ amplitude (z u) + (B v - B u) := by
  let A := fun ε t => √((z t).1^2+(z t).2^2+ε)
  have inc (ε : ℝ) (hε : 0 < ε) : AntitoneOn (fun t => A ε t - B t) (Icc u v) := by
    have key (t : ℝ) (ht : t ∈ Icc u v) :
        ∃ c : ℝ, HasDerivAt (fun t => A ε t - B t) c t ∧ c ≤ 0 := by
      obtain ⟨w,hw,hg,hg'⟩ := h t ht
      have hx : HasDerivAt (fun t => (z t).1) w.1 t := by
        simpa using hw.hasFDerivAt.fst.hasDerivAt
      have hy : HasDerivAt (fun t => (z t).2) w.2 t := by
        simpa using hw.hasFDerivAt.snd.hasDerivAt
      have hs := (((hx.pow 2).add (hy.pow 2)).add_const ε).sqrt
        (by dsimp; positivity)
      refine ⟨_,hs.sub (hB t ht),sub_nonpos.mpr ?_⟩
      have ha : amplitude (z t) ≤ A ε t := sqrt_le_sqrt (le_add_of_nonneg_right hε.le)
      have hp : 0 < A ε t := by unfold A; positivity
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.add_apply]
      apply (div_le_iff₀ (show 0 < 2 * A ε t by positivity)).mpr
      linarith [mul_le_mul_of_nonneg_right ha hg']
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t ht => (key t ht).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun t ht =>
        (key t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨c,hc,hn⟩ := key t (interior_subset ht)
      rwa [hc.deriv]
  have lim (t : ℝ) : Tendsto (fun ε => A ε t - B t) (𝓝[>] 0) (𝓝 (amplitude (z t)-B t)) := by
    have c : Continuous (fun ε => A ε t - B t) := by unfold A; fun_prop
    simpa [ContinuousWithinAt,A,amplitude] using c.continuousWithinAt (x := 0) (s := Ioi 0)
  have hi := le_of_tendsto_of_tendsto (lim v) (lim u)
    (eventually_mem_nhdsWithin.mono fun ε hε =>
      inc ε hε (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv)
  linarith

theorem mode_energy {a b B g : ℝ → ℝ} {u v d : ℝ} {f k : ℝ → ℝ × ℝ}
    (huv : u ≤ v) (hd : 0 ≤ d) (ha : ∀ t ∈ Icc u v, 0 ≤ a t)
    (hf : ∀ t ∈ Icc u v, ModeAt a d f t) (hk : ∀ t ∈ Icc u v, ModeAt b d k t)
    (hB : ∀ t ∈ Icc u v, HasDerivAt B (g t) t)
    (hg : ∀ t ∈ Icc u v, |a t-b t| *amplitude (reaction (k t)) ≤ g t) :
    amplitude (f v-k v) ≤ amplitude (f u-k u) + (B v-B u) := by
  apply energy_budget (z := fun t => f t-k t) huv hB
  intro t ht
  have hh := hg t ht
  have hn := (mul_nonneg (abs_nonneg _) (amplitude_nonneg _)).trans hh
  refine ⟨_,(show HasDerivAt f _ t from hf t ht).sub (hk t ht),?_,hn⟩
  let y := (a t-b t) • reaction (k t)
  have hy : amplitude y = |a t-b t| *amplitude (reaction (k t)) := by
    unfold amplitude y
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow,← mul_add]
    rw [sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs]
  have hl := (dot_le (f t-k t) y).trans
    (mul_le_mul_of_nonneg_left (hy.trans_le hh) (amplitude_nonneg _))
  have he : 0 ≤ a t * ((f t).1-(k t).1)^2 +
      (d+3*a t)*((f t).2-(k t).2)^2 := by have := ha t ht; positivity
  simp only [y,reaction,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Prod.fst_sub,Prod.snd_sub] at hl ⊢
  linarith only [hl,he]

theorem mode_contraction {a : ℝ → ℝ} {u v d : ℝ} {f k : ℝ → ℝ × ℝ}
    (huv : u ≤ v) (hd : 0 ≤ d) (ha : ∀ t ∈ Icc u v, 0 ≤ a t)
    (hf : ∀ t ∈ Icc u v, ModeAt a d f t) (hk : ∀ t ∈ Icc u v, ModeAt a d k t) :
    amplitude (f v-k v) ≤ amplitude (f u-k u) := by
  simpa using mode_energy (B := fun _ => 0) (g := fun _ => 0) huv hd ha hf hk
    (fun t _ => hasDerivAt_const t 0) (by simp)

theorem mode_amplitude {a : ℝ → ℝ} {u v d : ℝ} {f : ℝ → ℝ × ℝ}
    (huv : u ≤ v) (hd : 0 ≤ d) (ha : ∀ t ∈ Icc u v, 0 ≤ a t)
    (hf : ∀ t ∈ Icc u v, ModeAt a d f t) :
    amplitude (f v) ≤ amplitude (f u) := by
  have hz : ∀ t ∈ Icc u v, ModeAt a d (fun _ => 0) t := by
    intro t _
    simpa [ModeAt] using! hasDerivAt_const t (0 : ℝ × ℝ)
  simpa using mode_contraction huv hd ha hf hz

theorem reaction_bound (x : ℝ × ℝ) : amplitude (reaction x) ≤ 4 * amplitude x := by
  have h := amplitude_sq (reaction x)
  simp only [reaction] at h
  unfold reaction
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (amplitude_nonneg _))
  nlinarith [amplitude_sq x, amplitude_nonneg x, sq_nonneg (x.1+x.2),
    sq_nonneg x.1, sq_nonneg x.2, sq_nonneg (x.1-x.2)]

/-- Stability for any two continuous nonnegative catalyst histories. C may
be any bound for the operator norm of J, for example 4. -/
theorem history_stability {a b : ℝ → ℝ} {u v d C : ℝ} {f k : ℝ → ℝ × ℝ}
    (huv : u ≤ v) (hd : 0 ≤ d) (ha : ∀ t ∈ Icc u v, 0 ≤ a t)
    (hb : ∀ t ∈ Icc u v, 0 ≤ b t) (hc : Continuous (fun t => |a t-b t|))
    (hf : ∀ t ∈ Icc u v, ModeAt a d f t) (hk : ∀ t ∈ Icc u v, ModeAt b d k t)
    (hC : 0 ≤ C) (hJ : ∀ x, amplitude (reaction x) ≤ C * amplitude x)
    (hunit : amplitude (k u) ≤ 1) :
    amplitude (f v-k v) ≤ amplitude (f u-k u) + C * ∫ t in u..v, |a t-b t| := by
  have hbound (t : ℝ) (ht : t ∈ Icc u v) :
      |a t-b t| * amplitude (reaction (k t)) ≤ C * |a t-b t| := by
    have sub : Icc u t ⊆ Icc u v := Icc_subset_Icc_right ht.2
    have hkt := (mode_amplitude ht.1 hd (fun r hr => hb r (sub hr))
      (fun r hr => hk r (sub hr))).trans hunit
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left
      ((hJ _).trans (mul_le_of_le_one_right hC hkt)) (abs_nonneg _)
  simpa using mode_energy huv hd ha hf hk
    (fun t _ => (hc.integral_hasStrictDerivAt u t).hasDerivAt.const_mul C) hbound

theorem exposure_deriv {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    HasDerivAt (exposure ν) (gate ν t) t := by
  convert ((((hasDerivAt_id' t).const_mul ν).exp.const_add 1).log
    (by dsimp; positivity)).div_const ν using 1
  · rfl
  · unfold gate
    rw [neg_mul,exp_neg]
    field_simp
    ring

theorem exposure_atBot {ν : ℝ} (hν : 0 < ν) : Tendsto (exposure ν) atBot (𝓝 0) := by
  have he : Tendsto (fun t => exp (ν*t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hν).mpr tendsto_id)
  have hl := ((he.const_add 1).log (by norm_num : (1:ℝ)+0 ≠ 0)).div_const ν
  simpa [exposure] using! hl

/-- The finite-start trajectory in centered time. -/
def trajectory (ν : ℝ) {d : ℝ} (hd : 0 ≤ d) (u : ℝ) (w : ℝ × ℝ) (t : ℝ) :=
  propagate ν u hd w (t-u)

@[simp] theorem trajectory_start (ν : ℝ) {d : ℝ} (hd : 0 ≤ d) (u : ℝ) (w : ℝ × ℝ) :
    trajectory ν hd u w u = w := by
  unfold trajectory
  rw [sub_self]
  exact (propagate_solves ν u hd w).1

theorem trajectory_solves (ν : ℝ) {d u t : ℝ} (hd : 0 ≤ d) (w : ℝ × ℝ) (ht : u ≤ t) :
    ModeAt (gate ν) d (trajectory ν hd u w) t := by
  have h := ((propagate_solves ν u hd w).2 (t-u) (sub_nonneg.mpr ht)).scomp t
    ((hasDerivAt_id' t).sub_const u)
  simpa [ModeAt,trajectory,Function.comp_def] using! h

/-- The cost of starting the reference at u instead of r, uniformly in t ≥ u. -/
theorem earlier_start {ν d r u t : ℝ} (hν : 0 < ν) (hd : 0 ≤ d) (hr : r ≤ u) (hu : u ≤ t) :
    amplitude (trajectory ν hd r (1,0) t - trajectory ν hd u (1,0) t) ≤
      amplitude (reaction (1,0)) * exposure ν u := by
  have ha (x : ℝ) := (gate_bounds ν x).1.le
  have hc := mode_contraction hu hd (fun x _ => ha x)
    (fun _ hx => trajectory_solves ν hd (1,0) (hr.trans hx.1))
    (fun _ hx => trajectory_solves ν hd (1,0) hx.1)
  rw [trajectory_start] at hc
  have hk : ∀ x ∈ Icc r u, ModeAt (fun _ => 0) d (fun _ => (1,0)) x := by
    intro x _
    simpa [ModeAt] using! hasDerivAt_const x ((1,0) : ℝ × ℝ)
  have hb := mode_energy hr hd (fun x _ => ha x)
    (fun _ hx => trajectory_solves ν hd (1,0) hx.1) hk
    (fun x _ => (exposure_deriv hν x).const_mul (amplitude (reaction (1,0))))
    (fun x _ => by rw [sub_zero, abs_of_nonneg (ha x), mul_comm])
  rw [trajectory_start,sub_self] at hb
  have hz : amplitude 0 = 0 := by simp [amplitude]
  rw [hz] at hb
  exact hc.trans (hb.trans (by linarith [mul_nonneg (amplitude_nonneg (reaction (1,0))) (exposure_pos hν r).le]))

theorem trajectory_converges {ν d : ℝ} (hν : 0 < ν) (hd : 0 ≤ d) (t : ℝ) :
    ∃ y, Tendsto (fun r => trajectory ν hd r (1,0) t) atBot (𝓝 y) := by
  let f := fun r => trajectory ν hd r (1,0) t
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
  have hl : Tendsto (fun r => amplitude (reaction (1,0)) * exposure ν r) atBot (𝓝 0) := by
    simpa using (exposure_atBot hν).const_mul (amplitude (reaction (1,0)))
  let A := {r : ℝ | r ≤ t ∧ amplitude (reaction (1,0)) * exposure ν r < ε}
  have hA : A ∈ (atBot : Filter ℝ) :=
    inter_mem (Iic_mem_atBot t) (hl.eventually (gt_mem_nhds hε))
  have pair (u r : ℝ) (hr : r ≤ u) (hu : u ∈ A) : dist (f r) (f u) < ε :=
    lt_of_le_of_lt ((dist_le_amplitude _ _).trans (earlier_start hν hd hr hu.1)) hu.2
  refine ⟨f '' A, image_mem_map hA, ?_⟩
  rintro _ ⟨r,hr,rfl⟩ _ ⟨u,hu,rfl⟩
  rcases le_total r u with hr'|hu'
  · exact pair u r hr' hu
  · rw [dist_comm]
    exact pair r u hu' hr

/-- The normalized first mode selected by the boundary condition at minus infinity. -/
def reference {ν d : ℝ} (hν : 0 < ν) (hd : 0 ≤ d) (t : ℝ) : ℝ × ℝ :=
  (trajectory_converges hν hd t).choose

theorem trajectory_limit {ν d : ℝ} (hν : 0 < ν) (hd : 0 ≤ d) (t : ℝ) :
    Tendsto (fun r => trajectory ν hd r (1,0) t) atBot (𝓝 (reference hν hd t)) :=
  (trajectory_converges hν hd t).choose_spec

/-- The error bound holds simultaneously for every time after the chosen start. -/
theorem reference_error {ν d u t : ℝ} (hν : 0 < ν) (hd : 0 ≤ d) (hu : u ≤ t) :
    amplitude (reference hν hd t - trajectory ν hd u (1,0) t) ≤
      amplitude (reaction (1,0)) * exposure ν u := by
  apply le_of_tendsto (amplitude_continuous.continuousAt.tendsto.comp
    ((trajectory_limit hν hd t).sub_const (trajectory ν hd u (1,0) t)))
  filter_upwards [Iic_mem_atBot u] with r hr using earlier_start hν hd hr hu

theorem reference_uniform {ν d : ℝ} (hν : 0 < ν) (hd : 0 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in atBot, ∀ t ≥ u,
      amplitude (reference hν hd t - trajectory ν hd u (1,0) t) < ε := by
  have hl : Tendsto (fun r => amplitude (reaction (1,0)) * exposure ν r) atBot (𝓝 0) := by
    simpa using (exposure_atBot hν).const_mul (amplitude (reaction (1,0)))
  filter_upwards [hl.eventually (gt_mem_nhds hε)] with u hu
  exact fun t ht => (reference_error hν hd ht).trans_lt hu

theorem reference_atBot {ν d : ℝ} (hν : 0 < ν) (hd : 0 ≤ d) :
    Tendsto (reference hν hd) atBot (𝓝 (1,0)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hl : Tendsto (fun r => amplitude (reaction (1,0)) * exposure ν r) atBot (𝓝 0) := by
    simpa using (exposure_atBot hν).const_mul (amplitude (reaction (1,0)))
  refine squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) hl
  have he := reference_error (u := t) hν hd le_rfl
  rw [trajectory_start] at he
  exact (dist_le_amplitude _ _).trans he

theorem reference_restart {ν d u t : ℝ} (hν : 0 < ν) (hd : 0 ≤ d) (hu : u ≤ t) :
    reference hν hd t = trajectory ν hd u (reference hν hd u) t := by
  let k := trajectory ν hd u (reference hν hd u)
  have lim (s : ℝ) := amplitude_continuous.continuousAt.tendsto.comp
    ((trajectory_limit hν hd s).sub_const (k s))
  have hl : amplitude (reference hν hd t-k t) ≤ amplitude (reference hν hd u-k u) := by
    apply le_of_tendsto_of_tendsto (lim t) (lim u)
    filter_upwards [Iic_mem_atBot u] with r hr
    exact mode_contraction hu hd (fun x _ => (gate_bounds ν x).1.le)
      (fun _ hx => trajectory_solves ν hd (1,0) (le_trans hr hx.1))
      (fun _ hx => trajectory_solves ν hd (reference hν hd u) hx.1)
  have hz : k u = reference hν hd u := trajectory_start _ _ _ _
  rw [hz,sub_self] at hl
  exact dist_le_zero.mp ((dist_le_amplitude _ _).trans (hl.trans (by simp [amplitude])))

theorem reference_solves {ν d : ℝ} (hν : 0 < ν) (hd : 0 ≤ d) (t : ℝ) :
    ModeAt (gate ν) d (reference hν hd) t := by
  let u := t-1
  have hut : u < t := sub_lt_self _ zero_lt_one
  have heq : reference hν hd =ᶠ[𝓝 t] trajectory ν hd u (reference hν hd u) := by
    filter_upwards [lt_mem_nhds hut] with s hs using reference_restart hν hd hs.le
  unfold ModeAt
  rw [heq.eq_of_nhds]
  exact (show HasDerivAt _ _ t from trajectory_solves ν hd (reference hν hd u) hut.le
    ).congr_of_eventuallyEq heq

theorem reference_unique {ν d : ℝ} (hν : 0 < ν) (hd : 0 ≤ d)
    {f : ℝ → ℝ × ℝ} (hf : ∀ t, ModeAt (gate ν) d f t) (h0 : Tendsto f atBot (𝓝 (1,0))) :
    f = reference hν hd := by
  funext t
  have hl := amplitude_continuous.continuousAt.tendsto.comp (h0.sub (reference_atBot hν hd))
  have he : amplitude (f t-reference hν hd t) ≤ amplitude (((1,0) : ℝ × ℝ)-(1,0)) := by
    apply ge_of_tendsto hl
    filter_upwards [Iic_mem_atBot t] with u hu
    exact mode_contraction hu hd (fun x _ => (gate_bounds ν x).1.le)
      (fun x _ => hf x) (fun x _ => reference_solves hν hd x)
  exact dist_le_zero.mp ((dist_le_amplitude _ _).trans (he.trans (by simp [amplitude])))

end PlacementProofs
end

