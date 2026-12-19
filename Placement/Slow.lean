module

public import Placement.Return
public import Placement.Flat
public import Placement.Foundations
public import Placement.Boundary

@[expose] public section

/-!
## Slow diffusion and bounded mixing

The finite-clock proof uses the logistic solution from Flat, the adjoint
existence theorem from Return, and the cone theorem from Kernel. Pairing with
the backward row gives a uniform sign for every integrand. This removes the
need to replace exp(-μ κ t) by exp(-μ κ T). The result feeds directly into
BoundedMixingObstruction via the explicit hypothesis SlowControl.
That hypothesis still requires a spatial eigenfunction with positive overlap,
admissibility of the biased seeds, and a uniform estimate comparing the PDE
readout to its projected first variation, including the flat reference error.

The final three tangent lemmas give an independent limiting calculation using
Reference and ShapeTangent.forced from Foundations. They identify the derivative
of the time-translated reference and verify its inhomogeneous mode equation.
-/

open Real Filter Set
open scoped Topology

namespace PlacementProofs
noncomputable section

variable {ν T d μ κ β M : ℝ} {a p q I w u v : ℝ → ℝ}

/-- Scalar amplitude of the linearized catalyst on an eigenfunction. -/
def seedDerivative (ν T μ κ t : ℝ) :=
  exp (-μ*κ*t) * flat ν T t * (1-flat ν T t) / (1-exp (-ν*T))

theorem seedDerivative_initial (hν : 0 < ν) (hT : 0 < T) (μ κ : ℝ) :
    seedDerivative ν T μ κ 0 = exp (-ν*T) := by
  simp only [seedDerivative, mul_zero, exp_zero, one_mul, flat_initial]
  exact mul_div_cancel_right₀ _ (flat_denom hν hT).ne'

theorem seedDerivative_solves (hν : 0 < ν) (hT : 0 < T) (μ κ t : ℝ) :
    HasDerivAt (seedDerivative ν T μ κ)
      ((ν*(1-2*flat ν T t)-μ*κ)*seedDerivative ν T μ κ t) t := by
  have hc := flat_deriv hν hT t
  convert (((((hasDerivAt_id' t).const_mul (-μ*κ)).exp.mul hc).mul
    (hc.const_sub 1)).div_const (1-exp (-ν*T))) using 1
  · rfl
  unfold seedDerivative
  simp only [Pi.mul_apply]
  ring

/-- First variation of the projected linear problem, with forcing w(t) J P(t). -/
def ShapeAt (a w p q u v : ℝ → ℝ) (d t : ℝ) : Prop :=
  HasDerivAt u (-a t*(u t+v t) - w t*(p t+q t)) t ∧
  HasDerivAt v (a t*(u t-3*v t) - d*v t + w t*(p t-3*q t)) t

/-- The gap p-q retains at least the exponential of minus twice the exposure. -/
theorem cone_gap (hd : 0 ≤ d) (ha : ∀ t, 0 < a t ∧ a t ≤ 1)
    (hI : ∀ t, HasDerivAt I (a t) t) (hp : Adjoint a p q d) (hT : 0 ≤ T) :
    exp (-2*(I T-I 0)) ≤ p T-q T := by
  let F := fun t => exp (2*I t) * (p t - q t)
  have hF (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt F (exp (2*I t) * (d*q t)) t := by
    convert ((hI t).const_mul 2).exp.mul ((hp.2.2.1 t ht).sub (hp.2.2.2 t ht)) using 1
    simp only [Pi.sub_apply]
    ring
  have hmono : MonotoneOn F (Icc 0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => exp (2*I t) * (d*q t))
      (convex_Icc _ _) (fun t ht => (hF t ht.1).continuousAt.continuousWithinAt)
    · rw [interior_Icc]
      exact fun t ht => (hF t ht.1.le).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun t ht => mul_nonneg (exp_pos _).le
        (mul_nonneg hd (adjoint_cone hd (fun t _ => ha t) hp ht.1.le).1)
  have h := hmono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  simp only [F,hp.1,hp.2.1,sub_zero,mul_one] at h
  rw [show -2*(I T-I 0) = 2*I 0 - 2*I T by ring, Real.exp_sub, div_le_iff₀ (exp_pos _)]
  rwa [mul_comm (p T-q T)]

private theorem pairing_gap {P Q : ℝ → ℝ} {t : ℝ}
    (hd : 0 ≤ d) (ha : ∀ t, 0 < a t ∧ a t ≤ 1) (hI : ∀ t, HasDerivAt I (a t) t)
    (hp : Adjoint a p q d) (hb : Adjoint (fun s => a (T-s)) P Q d) (ht : t ∈ Icc 0 T) :
    exp (-2*(I T-I 0)) ≤ P (T-t)*(p t+q t) + Q (T-t)*(p t-3*q t) := by
  have hrev (s : ℝ) : HasDerivAt (fun r => -I (T-r)) (a (T-s)) s := by
    simpa [Function.comp_def] using! ((hI (T-s)).comp s ((hasDerivAt_id' s).const_sub T)).neg
  have hf := cone_gap hd ha hI hp ht.1
  have hr := cone_gap hd (fun s => ha (T-s)) hrev hb (sub_nonneg.mpr ht.2)
  simp only [sub_sub_cancel, sub_zero] at hr
  have hq := (adjoint_cone hd (fun s _ => ha s) hp ht.1).1
  have hQ := (adjoint_cone hd (fun s _ => ha (T-s)) hb (sub_nonneg.mpr ht.2)).1
  have hpq := (exp_pos _).le.trans hf
  have hPQ := (exp_pos _).le.trans hr
  have h := mul_le_mul hf hr (exp_pos _).le hpq
  rw [← Real.exp_add, show -2*(I t-I 0)+ -2*(-I t - -I T) = -2*(I T-I 0) by ring] at h
  linarith only [h, mul_nonneg hq hPQ, mul_nonneg hQ hpq]

/-- Pair the true first variation with the reversed homogeneous row. This avoids
an approximation by freezing the time-dependent exponential at its endpoint. -/
theorem negative_shape {L : ℝ} (hT : 0 ≤ T) (hν : 0 < ν) (hd : 0 ≤ d)
    (ha : ∀ t, 0 < a t ∧ a t ≤ 1) (hI : ∀ t, HasDerivAt I (a t) t)
    (hc : ∀ t, HasDerivAt a (ν*a t*(1-a t)) t)
    (hp : Adjoint a p q d) (hu : u 0 = 0) (hv : v 0 = 0)
    (hy : ∀ t ∈ Icc 0 T, ShapeAt a w p q u v d t)
    (hL : 0 < L) (hw : ∀ t ∈ Icc 0 T, L*a t*(1-a t) ≤ w t) :
    L * exp (-2*(I T-I 0)) * (a T-a 0) / ν ≤ -u T := by
  obtain ⟨P,Q,hb⟩ := actual_adjoint_exists (A := fun s => a (T-s)) hd
    ((continuous_iff_continuousAt.mpr fun t => (hc t).continuousAt).comp
      (continuous_const.sub continuous_id)) (fun s => ⟨(ha _).1.le,(ha _).2⟩)
  let C := exp (-2*(I T-I 0))
  let G := fun t => P (T-t)*(p t+q t) + Q (T-t)*(p t-3*q t)
  let F := fun t => Q (T-t)*v t - P (T-t)*u t - L*C*a t/ν
  have hF (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt F (w t * G t - (L*a t*(1-a t))*C) t := by
    have hP := (hb.2.2.1 (T-t) (sub_nonneg.mpr ht.2)).comp t ((hasDerivAt_id' t).const_sub T)
    have hQ := (hb.2.2.2 (T-t) (sub_nonneg.mpr ht.2)).comp t ((hasDerivAt_id' t).const_sub T)
    convert ((hQ.mul (hy t ht).2).sub (hP.mul (hy t ht).1)).sub
      (((hc t).const_mul (L*C)).div_const ν) using 1
    · rfl
    simp only [Function.comp_apply,sub_sub_cancel,G]
    field_simp
    ring
  have hmono : MonotoneOn F (Icc 0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t => w t * G t - (L*a t*(1-a t))*C) (convex_Icc _ _)
      (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
    · rw [interior_Icc]
      exact fun t ht => (hF t (Ioo_subset_Icc_self ht)).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      have h := Ioo_subset_Icc_self ht
      have hpos := mul_nonneg (mul_pos hL (ha t).1).le (sub_nonneg.mpr (ha t).2)
      exact sub_nonneg.mpr (mul_le_mul (hw t h) (pairing_gap hd ha hI hp hb h)
        (exp_pos _).le (hpos.trans (hw t h)))
  have hh := hmono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  simp only [F,C,hu,hv,sub_self,hb.1,hb.2.1] at hh
  rw [mul_sub,sub_div]
  linarith

/-- A finite-time lower bound on the magnitude of the negative tangent. -/
def slowGap (ν β μ M : ℝ) := β * exp (-μ*M) * exp (-2*(log 2 / ν)) * (1/4) / ν

theorem slowGap_pos (hν : 0 < ν) (hβ : 0 < β) (μ M : ℝ) : 0 < slowGap ν β μ M := by
  unfold slowGap
  positivity

theorem finite_shape_gap {μ : ℝ} (hν : 0 < ν) (hT : 0 < T) (hd : 0 ≤ d)
    (hμ : 0 ≤ μ) (hκ : 0 ≤ κ) (hβ : 0 < β) (hm : κ*T ≤ M) (he : exp (-ν*T) ≤ 1/4)
    (hp : Adjoint (flat ν T) p q d) (hu : u 0 = 0) (hv : v 0 = 0)
    (hy : ∀ t ∈ Icc 0 T, ShapeAt (flat ν T)
      (fun r => β * seedDerivative ν T μ κ r) p q u v d t) :
    slowGap ν β μ M ≤ -u T := by
  let A := fun t => log (1-exp (-ν*T)+exp (ν*(t-T))) / ν
  have hε := flat_denom hν hT
  have hA (t : ℝ) : HasDerivAt A (flat ν T t) t := by
    have H := (((hasDerivAt_id' t).sub_const T).const_mul ν).exp
    have h := ((H.const_add (1-exp (-ν*T))).log (by positivity)).div_const ν
    unfold A flat
    simp only [mul_one] at h
    convert h using 1
    all_goals field_simp
  have ha (t : ℝ) : 0 < flat ν T t ∧ flat ν T t ≤ 1 := by
    unfold flat
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have hL : 0 < β * exp (-μ*M) := by positivity
  have hw (t : ℝ) (ht : t ∈ Icc 0 T) :
      β * exp (-μ*M) * flat ν T t * (1-flat ν T t) ≤ β * seedDerivative ν T μ κ t := by
    have h₁ : exp (-μ*M) ≤ exp (-μ*κ*t) := by
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left ht.2 hκ).trans hm) hμ]
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₁ hβ.le) (ha t).1.le) (sub_nonneg.mpr (ha t).2)
    unfold seedDerivative
    rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc]
    exact h₂.trans (le_div_self (mul_nonneg (mul_nonneg
      (mul_pos hβ (exp_pos _)).le (ha t).1.le) (sub_nonneg.mpr (ha t).2))
      hε (sub_le_self _ (exp_pos _).le))
  have h₃ := negative_shape hT.le hν hd ha hA (flat_deriv hν hT) hp hu hv hy hL hw
  have h₄ : A T - A 0 ≤ log 2 / ν := by
    have h₀ : A 0 = 0 := by simp [A,neg_mul]
    rw [h₀, sub_zero]
    simp only [A,sub_self,mul_zero,exp_zero]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
      (by linarith [exp_pos (-ν*T)])) hν.le
  have h₅ : 1/4 ≤ flat ν T T-flat ν T 0 := by
    rw [flat_center, flat_initial]
    have h : 1/2 ≤ 1/(2-exp (-ν*T)) :=
      one_div_le_one_div_of_le (by linarith) (sub_le_self _ (exp_pos _).le)
    linarith
  refine le_trans ?_ h₃
  exact div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hL.le)
    h₅ (by norm_num) (mul_pos hL (exp_pos _)).le) hν.le

/-- A controlled quadratic remainder and a vanishing error suffice at one
fixed bias. The witness may vary with the cap and the contrast slice. -/
theorem finite_shape_separation {μ η B e R Φ : ℝ}
    (hν : 0 < ν) (hT : 0 < T) (hd : 0 ≤ d)
    (hμ : 0 ≤ μ) (hκ : 0 ≤ κ) (hβ : 0 < β) (hm : κ*T ≤ M) (he : exp (-ν*T) ≤ 1/4)
    (hp : Adjoint (flat ν T) p q d) (hu : u 0 = 0) (hv : v 0 = 0)
    (hy : ∀ t ∈ Icc 0 T, ShapeAt (flat ν T)
      (fun r => β * seedDerivative ν T μ κ r) p q u v d t)
    (hη : 0 < η) (hB : B*η ≤ slowGap ν β μ M / 4)
    (hsmall : e ≤ η * slowGap ν β μ M / 4)
    (hr : |R-Φ-η*u T| ≤ B*η^2 + e) :
    η * slowGap ν β μ M / 2 ≤ Φ-R := by
  have h := finite_shape_gap hν hT hd hμ hκ hβ hm he hp hu hv hy
  linarith only [mul_le_mul_of_nonneg_left h hη.le,
    mul_le_mul_of_nonneg_left hB hη.le,hsmall,(abs_le.mp hr).2]

/-- The missing PDE input for the slow regime. The bounds use the same
quadratic constant for all small biases. The vanishing error may depend on η. -/
def SlowControl {Y : Type*} (ν d μ β : ℝ) (time rate : ℕ → ℝ)
    (S : ℕ → Set Y) (U : ℕ → Y → ℝ) (Φ : ℝ) : Prop :=
  ∀ (M : ℝ) (φ : ℕ → ℕ), StrictMono φ → (∀ n, rate (φ n)*time (φ n) ≤ M) →
    ∃ B η₀ : ℝ, 0 < B ∧ 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
    ∃ y ∈ S (φ n), ∃ p q u v : ℝ → ℝ,
      Adjoint (flat ν (time (φ n))) p q d ∧ u 0 = 0 ∧ v 0 = 0 ∧
      (∀ t ∈ Icc 0 (time (φ n)), ShapeAt (flat ν (time (φ n)))
        (fun r => β * seedDerivative ν (time (φ n)) μ (rate (φ n)) r) p q u v d t) ∧
      |U (φ n) y - Φ - η*u (time (φ n))| ≤ B*η^2 + e n

theorem slow_obstruction {Y : Type*} {time rate : ℕ → ℝ} {S : ℕ → Set Y}
    {U : ℕ → Y → ℝ} {Φ μ : ℝ} (hν : 0 < ν) (hd : 0 ≤ d) (hμ : 0 ≤ μ) (hβ : 0 < β)
    (ht : ∀ n, 0 < time n) (hT : Tendsto time atTop atTop) (hk : ∀ n, 0 ≤ rate n)
    (hcontrol : SlowControl ν d μ β time rate S U Φ) :
    BoundedMixingObstruction time rate S U Φ := by
  intro M φ hφ hm
  obtain ⟨B,η₀,hB,h₀,h⟩ := hcontrol M φ hφ hm
  let G := slowGap ν β μ M
  have hG : 0 < G := slowGap_pos hν hβ μ M
  let η := min η₀ (G/4/B)
  have hη : 0 < η := by unfold η; positivity
  have hη' : B*η ≤ G/4 := by
    rw [mul_comm]
    exact (le_div_iff₀ hB).mp (min_le_right _ _)
  obtain ⟨e,he,hrem⟩ := h η hη (min_le_left _ _)
  have hε : Tendsto (fun n => exp (-ν*time (φ n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp ((hT.comp hφ.tendsto_atTop).const_mul_atTop hν)
  refine ⟨η*G/2, by positivity, Eventually.frequently ?_⟩
  filter_upwards [hrem,he.eventually (gt_mem_nhds (by positivity : 0 < η*G/4)),
    hε.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with n hn hen heps
  obtain ⟨y,hy,p,q,u,v,hp,hu,hv,hvar,hr⟩ := hn
  have hsep := finite_shape_separation hν (ht _) hd hμ (hk _) hβ (hm n)
    heps.le hp hu hv hvar hη hη' hen.le hr
  exact ⟨y,hy,hsep.trans (by rw [abs_sub_comm]; exact le_abs_self _)⟩

/-- The same cone bound survives the limit of increasingly early starts. -/
theorem reference_lower (hν : 0 < ν) (hd : 0 ≤ d) (s : ℝ) :
    exp (-2*exposure ν s) ≤ (reference hν hd s).1 + (reference hν hd s).2 := by
  have hbound (r : ℝ) (hr : r ≤ s) :
      exp (-2*exposure ν s) ≤ (trajectory ν hd r (1,0) s).1 +
        (trajectory ν hd r (1,0) s).2 := by
    let p := fun t => (propagate ν r hd (1,0) t).1
    let q := fun t => (propagate ν r hd (1,0) t).2
    let a := fun t => gate ν (r+t)
    have ha (t : ℝ) : 0 < a t ∧ a t ≤ 1 := ⟨(gate_bounds _ _).1,(gate_bounds _ _).2.le⟩
    have hsol := propagate_solves ν r hd (1,0)
    have hp : Adjoint a p q d := by
      refine ⟨congrArg Prod.fst hsol.1, congrArg Prod.snd hsol.1,
        fun t ht => ?_, fun t ht => ?_⟩
      · simpa [p,q,a] using! (hsol.2 t ht).hasFDerivAt.fst.hasDerivAt
      · simpa [p,q,a] using! (hsol.2 t ht).hasFDerivAt.snd.hasDerivAt
    have hI (t : ℝ) : HasDerivAt (fun x => exposure ν (r+x)) (a t) t := by
      simpa [Function.comp_def,a] using!
        (exposure_deriv hν (r+t)).comp t ((hasDerivAt_id' t).const_add r)
    have hl := cone_gap hd ha hI hp (sub_nonneg.mpr hr)
    rw [add_sub_cancel,add_zero] at hl
    have hq := (adjoint_cone hd (fun t _ => ha t) hp (sub_nonneg.mpr hr)).1
    change _ ≤ p (s-r) + q (s-r)
    refine le_trans (Real.exp_le_exp.mpr ?_) (hl.trans (by linarith))
    linarith [exposure_pos hν r]
  have hlim := trajectory_limit hν hd s
  exact ge_of_tendsto (((continuous_fst.tendsto _).comp hlim).add ((continuous_snd.tendsto _).comp hlim))
    ((eventually_le_atBot s).mono fun r hr => hbound r hr)

/-- The limiting profile with a time shift of Lη/ν has the exact tangent
(L/ν)P′. The coefficient L is β exp(-μ ξ) for a convergent bounded ξ. -/
theorem limiting_shape (hν : 0 < ν) (hd : 0 ≤ d) (L s : ℝ) :
    HasDerivAt (fun η => (reference hν hd (s + η * (L/ν))).1)
      (-gate ν s*((reference hν hd s).1+(reference hν hd s).2)*(L/ν)) 0 := by
  have hp := (show HasDerivAt _ _ _ from reference_solves hν hd s).hasFDerivAt.fst.hasDerivAt
  have hp' : HasDerivAt (fun x => (reference hν hd x).1)
      (-gate ν s*((reference hν hd s).1+(reference hν hd s).2)) (s+0*(L/ν)) := by
    simpa using! hp
  simpa [Function.comp_def] using! hp'.comp 0 (((hasDerivAt_id' (0:ℝ)).mul_const (L/ν)).const_add s)

theorem limiting_shape_negative {L : ℝ} (hν : 0 < ν) (hd : 0 ≤ d) (hL : 0 < L) :
    deriv (fun η => (reference hν hd (η*(L/ν))).1) 0 ≤
      -(1/2)*exp (-2*(log 2/ν))*(L/ν) := by
  have h := (limiting_shape hν hd L 0).deriv
  simp only [zero_add] at h
  rw [h]
  have h₀ : gate ν 0 = 1/2 := by norm_num [gate]
  have he : exposure ν 0 = log 2/ν := by norm_num [exposure]
  rw [h₀, ← he]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonpos_left (reference_lower hν hd 0) (by norm_num)) (by positivity)

/-- The limiting shape derivative solves the projected inhomogeneous system. -/
theorem limiting_shape_equation (hν : 0 < ν) (hd : 0 ≤ d) (L s : ℝ) :
    let f := reference hν hd
    let p := fun t => (f t).1
    let q := fun t => (f t).2
    ShapeAt (gate ν) (fun t => L*gate ν t*(1-gate ν t)) p q
      (fun t => L/ν * ShapeTangent.F (gate ν) p q t)
      (fun t => L/ν * ShapeTangent.G d (gate ν) p q t) d s := by
  intro f p q
  have hc : HasDerivAt (gate ν) (ν*gate ν s*(1-gate ν s)) s := by
    have h := (hasDerivAt_const s (1:ℝ)).div
      ((((hasDerivAt_id' s).const_mul (-ν)).exp).const_add 1) (by positivity)
    unfold gate
    convert h using 1
    field_simp
    ring
  have hsol := (show HasDerivAt _ _ _ from reference_solves hν hd s).hasFDerivAt
  have hp : HasDerivAt p (ShapeTangent.F (gate ν) p q s) s := by
    simpa [ShapeTangent.F,p,q,f] using! hsol.fst.hasDerivAt
  have hq : HasDerivAt q (ShapeTangent.G d (gate ν) p q s) s := by
    simpa [ShapeTangent.G,p,q,f] using! hsol.snd.hasDerivAt
  have h := ShapeTangent.forced hc hp hq
  constructor
  · convert h.1.const_mul (L/ν) using 1
    field_simp
  · convert h.2.const_mul (L/ν) using 1
    field_simp

end
end PlacementProofs
