module

public import Placement.Substrate
public import Placement.Kernel

@[expose] public section

open Real Filter MeasureTheory Set
open scoped Topology

noncomputable section
namespace PlacementProofs

variable {T t ν d : ℝ}

/-- First moment bound for the decreasing forcing weight. -/
theorem deposit_weight (hd : 0 ≤ d) (ht : t ∈ Icc 0 T) :
    t * exp (-(d*t)) ≤ depositLength d T := by
  have h := intervalIntegral.integral_mono_on (μ := volume) ht.1
    (intervalIntegrable_const (c := exp (-(d*t)))) (Continuous.intervalIntegrable
      (u := fun r : ℝ => exp (-(d*r))) (by fun_prop) _ _)
    (fun r hr => exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hr.2 hd)))
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  exact h.trans (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall fun _ => (exp_pos _).le) (Continuous.intervalIntegrable (by fun_prop) _ _))

theorem deposit_positive (hd : 0 ≤ d) (hT : 0 < T) : 0 < depositLength d T :=
  (mul_pos hT (exp_pos _)).trans_le (deposit_weight hd (right_mem_Icc.mpr hT.le))

/-- No auxiliary window cutoff is required. Decompose T as r+(T-r).
The first part uses monotonicity of the injection and the second the lag
from activation. -/
theorem early_injection (hd : 0 ≤ d) (hT : 0 < T) (hν : 0 < ν) :
    (∫ r in (0:ℝ)..T, exp (-(d*r))*exp (ν*(r-T))) ≤
      (2/ν/T) * depositLength d T := by
  have hL := deposit_positive hd hT
  have he : (∫ r in (0:ℝ)..T, exp (ν*(r-T))) ≤ 1/ν := by
    have hf (r : ℝ) : HasDerivAt (fun x => exp (ν*(x-T))/ν) (exp (ν*(r-T))) r := by
      convert ((((hasDerivAt_id' r).sub_const T).const_mul ν).exp.div_const ν) using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hf r)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [sub_self, mul_zero, exp_zero]
    exact sub_le_self _ (by positivity)
  have hi : T * (∫ r in (0:ℝ)..T, exp (-(d*r))*exp (ν*(r-T))) ≤
      ∫ r in (0:ℝ)..T, depositLength d T * exp (ν*(r-T)) + (1/ν) * exp (-(d*r)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hT.le (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro r hr
    have hlag : (T-r)*exp (ν*(r-T)) ≤ 1/ν := by
      rw [← neg_sub T r, mul_neg, exp_neg, ← div_eq_mul_inv]
      exact (div_le_div_iff₀ (exp_pos _) hν).mpr (by linarith [add_one_le_exp (ν*(T-r))])
    calc
      _ = r * exp (-(d*r)) * exp (ν*(r-T)) + ((T-r)*exp (ν*(r-T))) * exp (-(d*r)) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (deposit_weight hd hr) (exp_pos _).le)
        (mul_le_mul_of_nonneg_right hlag (exp_pos _).le)
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hi
  apply (mul_le_mul_iff_right₀ hT).mp
  exact hi.trans ((add_le_add (mul_le_mul_of_nonneg_left he hL.le) le_rfl).trans_eq
    (by unfold depositLength; field_simp; ring))

/-- Each component of the reaction flow applied to J e₁. -/
def depositFactor (σ u : ℝ) := exp (-2*u)*(σ - 2*u)

theorem depositFactor_flow (u : ℝ) :
    reactionFlow u (reaction (1,0)) = (depositFactor (-1) u, depositFactor 1 u) := by
  ext <;> simp [reactionFlow, reaction, shifted, depositFactor] <;> ring

private theorem atten_diff {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    |exp (-y) - exp (-x)| ≤ y-x := by
  rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_exp.mpr (neg_le_neg hy)))]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (x-y)) (exp_pos (-x)).le
  rw [← exp_add, show -x + (x-y) = -y by ring] at h
  nlinarith [mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr hx))
    (sub_nonneg.mpr hy)]

variable {σ u v B f P z η : ℝ}

theorem depositFactor_bound (hs : |σ| ≤ 1) (hv : 0 ≤ v) (hb : v ≤ B) :
    |depositFactor σ v| ≤ 1+2*B := by
  rw [depositFactor, abs_mul, abs_of_pos (exp_pos _)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (by linarith))).trans
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*v)]
  linarith

theorem depositFactor_lipschitz (hs : |σ| ≤ 1) (hv : 0 ≤ v) (hu : v ≤ u) (hb : u ≤ B) :
    |depositFactor σ v - depositFactor σ u| ≤ (4+4*B)*(u-v) := by
  have h := atten_diff (by positivity : 0 ≤ 2*v) (by linarith : 2*v ≤ 2*u)
  rw [← neg_mul, ← neg_mul, abs_sub_comm] at h
  have h' : |σ-2*u| ≤ 1+2*B := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (by linarith : 0 ≤ 2*u)]
    linarith
  rw [show depositFactor σ v - depositFactor σ u =
    exp (-2*v)*(2*(u-v))+(exp (-2*v)-exp (-2*u))*(σ-2*u) by unfold depositFactor; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul (_ - _) (_ - _), abs_of_pos (exp_pos _), abs_of_nonneg (by linarith : 0 ≤ 2*(u-v))]
  exact (add_le_add (mul_le_of_le_one_left (by linarith : 0 ≤ 2*(u-v))
    (exp_le_one_iff.mpr (by linarith : -2*v ≤ 0))) (mul_le_mul h h' (abs_nonneg _)
    (by linarith))).trans_eq (by ring)


/-- The contribution of the catalyst attenuates on the cumulative exposure
scale. Only the part of exposure already accrued at injection can affect
the approximation. -/
def depositSlope (B ν P : ℝ) := ((1+2*B)*(2*ν) + (4+4*B))*P/ν

theorem injection_error {w : ℝ} (hν : 0 < ν) (hs : |σ| ≤ 1) (hf : |f| ≤ P)
    (hv : 0 ≤ v) (hu : v ≤ u) (hB : u ≤ B) (hw : u-v ≤ w/ν)
    (hz : |z - f*exp (-(2*ν*(u-v)))| ≤ η) :
    |depositFactor σ v * z - depositFactor σ u * f| ≤
      (1+2*B)*η + depositSlope B ν P * w := by
  have hb := hv.trans (hu.trans hB)
  have hp := (abs_nonneg f).trans hf
  have ha := atten_diff (le_refl (0:ℝ)) (by
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hu) : 0 ≤ 2*ν*(u-v))
  rw [neg_zero,exp_zero,sub_zero] at ha
  have h' : |z-f| ≤ η + P*(2*ν*(u-v)) := by
    rw [show z-f = (z-f*exp (-(2*ν*(u-v)))) + f*(exp (-(2*ν*(u-v)))-1) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add hz (mul_le_mul hf ha (abs_nonneg _) hp)
  rw [show depositFactor σ v*z - depositFactor σ u*f =
    depositFactor σ v*(z-f)+(depositFactor σ v-depositFactor σ u)*f by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  apply (add_le_add
    (mul_le_mul (depositFactor_bound hs hv (hu.trans hB)) h' (abs_nonneg _) (by positivity))
    (mul_le_mul (depositFactor_lipschitz hs hv hu hB) hf (abs_nonneg _)
      (mul_nonneg (by positivity) (sub_nonneg.mpr hu)))).trans
  calc
    _ = (1+2*B)*η + (((1+2*B)*(2*ν) + (4+4*B))*P)*(u-v) := by ring
    _ ≤ _ := by unfold depositSlope; rw [div_mul_eq_mul_div, mul_div_assoc]; gcongr

/-- A scalar row of the reaction propagator. X is either coordinate of
the mean and D is the difference of the two coordinates. The signs of the
two injections are −1 and +1. -/
def depositRow (U X D : ℝ → ℝ) (T r : ℝ) :=
  exp (-2*(U T-U r)) * (X r + (U T-U r)*D r)

theorem depositRow_deriv {X D U : ℝ → ℝ} {c j e q : ℝ}
    (hu : HasDerivAt U c t)
    (hx : HasDerivAt X (-2*c*X t + c*D t + σ*j + e) t)
    (hd : HasDerivAt D (-2*c*D t - 2*j + q) t) (T : ℝ) :
    HasDerivAt (depositRow U X D T)
      (depositFactor σ (U T-U t)*j + exp (-2*(U T-U t))*(e+(U T-U t)*q)) t := by
  have hv := hu.const_sub (U T)
  convert ((hv.const_mul (-2:ℝ)).exp.mul (hx.add (hv.mul hd))) using 1
  all_goals first | rfl | (simp [depositFactor]; ring)

variable {X D U Z e q c : ℝ → ℝ}

/-- The tested forced equation with a scaled first catalyst mode Z.
The variable d is the sum of excess diffusion and catalyst diffusion. -/
structure ForcedDeposit (X D U Z e q c : ℝ → ℝ) (σ ν d T : ℝ) : Prop where
  zero : X 0 = 0 ∧ D 0 = 0
  contX : ContinuousOn X (Icc 0 T)
  contD : ContinuousOn D (Icc 0 T)
  contU : ContinuousOn U (Icc 0 T)
  contZ : ContinuousOn Z (Icc 0 T)
  contE : ContinuousOn e (Icc 0 T)
  contQ : ContinuousOn q (Icc 0 T)
  exposure : ∀ r ∈ Ioo 0 T, HasDerivAt U (c r) r
  coordinate : ∀ r ∈ Ioo 0 T, HasDerivAt X (-2*c r*X r + c r*D r +
    σ*(exp (-(ν*T)) * exp (-(d*r)) * Z r) + e r) r
  difference : ∀ r ∈ Ioo 0 T, HasDerivAt D (-2*c r*D r -
    2*(exp (-(ν*T)) * exp (-(d*r)) * Z r) + q r) r

theorem deposit_identity (hT : 0 ≤ T) (h : ForcedDeposit X D U Z e q c σ ν d T) :
    X T = ∫ r in (0:ℝ)..T, depositFactor σ (U T-U r)*(exp (-(ν*T))*exp (-(d*r))*Z r) +
      exp (-2*(U T-U r))*(e r+(U T-U r)*q r) := by
  have hx := h.contX
  have hd := h.contD
  have hu := h.contU
  have hz := h.contZ
  have he := h.contE
  have hq := h.contQ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (show ContinuousOn (depositRow U X D T) (Icc 0 T) by unfold depositRow; fun_prop)
    (fun r hr => depositRow_deriv (h.exposure r hr) (h.coordinate r hr) (h.difference r hr) T)
    (ContinuousOn.intervalIntegrable_of_Icc hT (by unfold depositFactor; fun_prop))]
  simp [depositRow, h.zero.1, h.zero.2]


def meanMass (ν d T : ℝ) := exp (-(ν*T))*depositLength d T

def depositResidual (B T : ℝ) (e q : ℝ → ℝ) :=
  ∫ r in (0:ℝ)..T, |e r| + B*|q r|

theorem deposit_estimate (hT : 0 < T) (hd : 0 ≤ d) (hν : 0 < ν)
    (hs : |σ| ≤ 1) (hf : |f| ≤ P)
    (h : ForcedDeposit X D U Z e q c σ ν d T)
    (hu : ∀ r ∈ Icc 0 T, 0 ≤ U r ∧ U r ≤ U T ∧ U r ≤ exp (ν*(r-T))/ν)
    (hB : U T ≤ B)
    (hz : ∀ r ∈ Icc 0 T, |Z r - f * exp (-(2*ν*U r))| ≤ η) :
    |X T / meanMass ν d T - depositFactor σ (U T)*f| ≤
      (1+2*B)*η + depositSlope B ν P * (2/ν/T) + depositResidual B T e q / meanMass ν d T := by
  let R := fun r => |e r| + B*|q r|
  let Y := fun r => depositFactor σ (U T-U r)*(exp (-(ν*T))*exp (-(d*r))*Z r) +
      exp (-2*(U T-U r))*(e r+(U T-U r)*q r)
  let W := fun r => exp (-(d*r))
  let E := fun r => exp (ν*(r-T))
  let H := depositSlope B ν P
  let A := (1+2*B)*η
  let L := depositFactor σ (U T)*f
  let ε := exp (-(ν*T))
  have hW : Continuous W := by unfold W; fun_prop
  have hE : Continuous E := by unfold E; fun_prop
  have he := h.contE
  have hq := h.contQ
  have hU := h.contU
  have hZ := h.contZ
  have hY : ContinuousOn Y (Icc 0 T) := by unfold Y depositFactor; fun_prop
  have hR : ContinuousOn R (Icc 0 T) := by unfold R; fun_prop
  have hε : 0 < ε := exp_pos _
  have hb := (hu T (right_mem_Icc.mpr hT.le)).1.trans hB
  have hp := (abs_nonneg _).trans hf
  have hH : 0 ≤ H := by unfold H depositSlope; positivity
  have hm : 0 < meanMass ν d T := mul_pos hε (deposit_positive hd hT)
  have hy : X T - meanMass ν d T * L = ∫ r in (0:ℝ)..T, Y r - (ε*L)*W r := by
    rw [intervalIntegral.integral_sub (hY.intervalIntegrable_of_Icc hT.le)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      deposit_identity hT.le h]
    change _ - (ε * depositLength d T) * L = _ - (ε*L) * depositLength d T
    rw [mul_right_comm ε]
  have hi : |X T - meanMass ν d T * L| ≤
      ∫ r in (0:ℝ)..T, (ε*A*W r + ε*H*(W r*E r)) + R r := by
    rw [hy, ← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hT.le
    · filter_upwards with r hr
      have hx : r ∈ Icc 0 T := ⟨hr.1.le,hr.2⟩
      obtain ⟨hr0,hr1,hr2⟩ := hu r hx
      have hv := sub_nonneg.mpr hr1
      have hv' : U T-U r ≤ U T := sub_le_self _ hr0
      have hmode := injection_error (z := Z r) (η := η) (u := U T) (v := U T-U r) (w := E r)
        hν hs hf hv hv' hB (by rw [sub_sub_cancel]; exact hr2)
        (by rw [sub_sub_cancel]; exact hz r hx)
      rw [Real.norm_eq_abs]
      change |Y r - (ε*L)*W r| ≤ _
      rw [show Y r - (ε*L)*W r =
        ε * W r * (depositFactor σ (U T-U r)*Z r-L) +
          exp (-2*(U T-U r))*(e r + (U T-U r)*q r) by unfold Y ε W; ring]
      apply (abs_add_le _ _).trans
      apply add_le_add
      · rw [abs_mul, abs_of_nonneg (mul_nonneg hε.le (exp_pos _).le)]
        exact (mul_le_mul_of_nonneg_left hmode (mul_nonneg hε.le (exp_pos _).le)).trans_eq
          (by unfold W A H; ring)
      · rw [abs_mul, abs_of_pos (exp_pos _)]
        apply (mul_le_of_le_one_left (abs_nonneg _)
          (exp_le_one_iff.mpr (by linarith : -2*(U T-U r) ≤ 0))).trans
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_of_nonneg hv]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hv'.trans hB) (abs_nonneg _))
    · exact ContinuousOn.intervalIntegrable_of_Icc hT.le (by fun_prop)
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (hR.intervalIntegrable_of_Icc hT.le),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
  change |X T / meanMass ν d T - L| ≤ A + H*(2/ν/T) + _
  rw [div_sub' hm.ne', abs_div, abs_of_pos hm, div_le_iff₀ hm]
  apply hi.trans
  rw [add_mul, div_mul_cancel₀ _ hm.ne']
  apply add_le_add _ le_rfl
  apply (add_le_add (le_refl (ε*A*∫ r in (0:ℝ)..T, W r))
    (mul_le_mul_of_nonneg_left (early_injection hd hT hν) (mul_nonneg hε.le hH))).trans_eq
  change ε*A*depositLength d T + ε*H*(2/ν/T*depositLength d T) =
    (A + H*(2/ν/T))*(ε*depositLength d T)
  ring


/-- The signed mean at activation for a varying sequence of placements. The
coefficient f may vary, including sign changes. Its only constraint is a
uniform bound. No ratio of the two diffusion rates needs to converge. -/
theorem signed_mean_limit {time rate coeff err : ℕ → ℝ}
    {mean diff acc mode rem remD cat : ℕ → ℝ → ℝ}
    (hν : 0 < ν) (hT : Tendsto time atTop atTop)
    (hpos : ∀ i, 0 < time i) (hd : ∀ i, 0 ≤ rate i)
    (hf : ∀ i, |coeff i| ≤ P)
    (h : ∀ i, ForcedDeposit (mean i) (diff i) (acc i) (mode i) (rem i) (remD i) (cat i)
      (-1) ν (rate i) (time i))
    (hu : ∀ i r, r ∈ Icc 0 (time i) → 0 ≤ acc i r ∧ acc i r ≤ acc i (time i) ∧
      acc i r ≤ exp (ν*(r-time i))/ν)
    (hz : ∀ i r, r ∈ Icc 0 (time i) →
      |mode i r - coeff i * exp (-(2*ν*acc i r))| ≤ err i)
    (hacc : Tendsto (fun i => acc i (time i)) atTop (𝓝 (exposure ν 0)))
    (herr : Tendsto err atTop (𝓝 0))
    (hrem : Tendsto (fun i => depositResidual (1/ν) (time i) (rem i) (remD i) /
      meanMass ν (rate i) (time i)) atTop (𝓝 0)) :
    Tendsto (fun i => mean i (time i) / meanMass ν (rate i) (time i) +
      exp (-2*exposure ν 0)*(1+2*exposure ν 0)*coeff i) atTop (𝓝 0) := by
  have hratio := (tendsto_const_nhds (x := 2/ν)).div_atTop hT
  have hh := ((herr.const_mul (1+2*(1/ν))).add
    (hratio.const_mul (depositSlope (1/ν) ν P))).add hrem
  have hc : Continuous (depositFactor (-1)) := by unfold depositFactor; fun_prop
  have hl := ((((hc.tendsto (exposure ν 0)).comp hacc).sub_const
    (depositFactor (-1) (exposure ν 0))).abs.mul_const P)
  have ht := hh.add hl
  simp only [mul_zero, zero_mul, add_zero, sub_self, abs_zero] at ht
  refine squeeze_zero_norm (fun i => ?_) ht
  rw [Real.norm_eq_abs]
  have hb := (hu i (time i) (right_mem_Icc.mpr (hpos i).le)).2.2
  simp only [sub_self, mul_zero, exp_zero] at hb
  have hm := deposit_estimate (hpos i) (hd i) hν (by norm_num : |(-1:ℝ)| ≤ 1)
    (hf i) (h i) (hu i) hb (hz i)
  rw [show mean i (time i) / meanMass ν (rate i) (time i) +
      exp (-2*exposure ν 0)*(1+2*exposure ν 0)*coeff i =
      (mean i (time i) / meanMass ν (rate i) (time i) -
        depositFactor (-1) (acc i (time i))*coeff i) +
      (depositFactor (-1) (acc i (time i))-depositFactor (-1) (exposure ν 0))*coeff i by
        unfold depositFactor; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add hm (mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _))


variable {a : ℝ}

theorem positive_return_rate {b : ℝ} (hν : 0 < ν) (hd : ν ≤ a) (ht : 0 < T)
    (hr : η ≤ returnScale (a-ν) T b)
    (hs : exp (-(ν/2*T)) * (1/(ν/2)) < η) :
    b ≤ a-ν+ν/2 := by
  by_contra! h
  have hx := (depositLength_upper (by linarith : 0 < a-ν+b) T).trans
    (one_div_le_one_div_of_le (half_pos hν) (by linarith : ν/2 ≤ a-ν+b))
  have he : exp ((a-ν)*T-b*T) ≤ exp (-(ν/2*T)) := exp_le_exp.mpr (by nlinarith)
  apply (not_le.mpr hs)
  apply hr.trans
  rw [returnScale, mul_div_assoc, ← depositLength_formula (by linarith : a-ν+b ≠ 0)]
  exact mul_le_mul he hx (deposit_positive (by linarith) ht).le (exp_pos _).le

/-- For positive return, the integrated Γ₀ error is negligible relative to
the injection mass, including zero excess diffusion. -/
theorem deposit_ratio_zero {n : ℕ} {C : ℝ} (hn : 0 < n) (hC : 0 < C)
    (hν : 0 < ν) (hd : ν ≤ a) (hη : 0 < η)
    {time rate : ℕ → ℝ} (hb : ∀ i, 0 < rate i)
    (hT : Tendsto time atTop atTop) (hξ : Tendsto (fun i => rate i * time i) atTop atTop)
    (hr : ∀ᶠ i in atTop, η ≤ returnScale (a-ν) (time i) (rate i)) :
    Tendsto (fun i => depositError (heatCap n C ν (time i) (rate i)) ν a (time i) /
      meanMass ν (a-ν+rate i) (time i)) atTop (𝓝 0) := by
  have hp (i : ℕ) (r : ℝ) := (heatCap_range n hC.le ν (time i) (hb i).le r).1
  rcases hd.eq_or_lt with he | he
  · subst a
    simp only [sub_self, zero_add] at hr ⊢
    let B := 2 + C * (1 + (1/2 : ℝ)^(-(n:ℝ)/2)) * (1/ν + (1/ν)/ν)
    have hz := (tendsto_exp_neg_atTop_nhds_zero.comp hξ).const_mul (B/η)
    rw [mul_zero] at hz
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [hr, hT.eventually (eventually_gt_atTop 0),
      heatCap_exposure_bounded hn hC.le hν hb hT hξ] with i hri ht hx
    have hh := hx.2
    rw [intervalIntegral.integral_add (heatCap_integrable n hC.le ν _ (hb i).le _ _)
      (heatExposure_integrable n hC.le ν _ (hb i).le _ _)] at hh
    have hB := (le_add_of_nonneg_left
      (intervalIntegral.integral_nonneg (μ := volume) ht.le (fun r _ => hp i r))).trans hh
    have ha := critical_deposit_ratio ht (hb i) hη hri (fun r _ => hp i r) hB ν
    rw [Real.norm_eq_abs, meanMass, abs_of_nonneg ha.1]
    exact ha.2
  · let m := exp (-(2*(a-ν)+ν/2))
    have hm : 0 < m := exp_pos _
    have hx := (depositError_zero hn hC hν he hb hT hξ).abs.div_const m
    rw [abs_zero, zero_div] at hx
    have hv := (tendsto_exp_neg_atTop_nhds_zero.comp
      (hT.const_mul_atTop (half_pos hν))).mul_const (1/(ν/2))
    rw [zero_mul] at hv
    refine squeeze_zero_norm' ?_ hx
    filter_upwards [hT.eventually (eventually_ge_atTop 1), hr,
      hv.eventually (gt_mem_nhds hη)] with i ht hri hsi
    have hk := positive_return_rate hν he.le (zero_lt_one.trans_le ht) hri hsi
    have hl := depositLength_lower (add_nonneg (sub_nonneg.mpr he.le) (hb i).le)
      (by linarith : a-ν+rate i ≤ 2*(a-ν)+ν/2) ht
    rw [Real.norm_eq_abs, meanMass, ← div_div, abs_div,
      abs_of_pos (hm.trans_le hl)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hm hl

/-- Quantitative residual reduction. Here I bounds ∫G and H bounds the
integrated physical error. No division by the mean itself is used. -/
theorem residual_ratio {mass err J M K L I H A : ℕ → ℝ}
    (hpos : ∀ᶠ i in atTop, 0 < mass i)
    (hM : ∀ᶠ i in atTop, M i ≤ A i * mass i)
    (he : ∀ᶠ i in atTop, 0 ≤ err i ∧
      err i ≤ K i * (L i * J i + M i * (L i * B * I i + H i)))
    (hp : ∀ᶠ i in atTop, 0 ≤ K i ∧ 0 ≤ L i * B * I i + H i)
    (hJ : Tendsto (fun i => J i / mass i) atTop (𝓝 0))
    (hI : Tendsto I atTop (𝓝 0)) (hH : Tendsto H atTop (𝓝 0))
    {k l α : ℝ} (hK : Tendsto K atTop (𝓝 k)) (hL : Tendsto L atTop (𝓝 l))
    (hA : Tendsto A atTop (𝓝 α)) :
    Tendsto (fun i => err i / mass i) atTop (𝓝 0) := by
  have hv := hK.mul ((hL.mul hJ).add (hA.mul (((hL.mul_const B).mul hI).add hH)))
  simp only [mul_zero, add_zero] at hv
  refine squeeze_zero_norm' ?_ hv
  filter_upwards [hpos, hM, he, hp] with i hmi hMi hei hpi
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hei.1 hmi.le), div_le_iff₀ hmi]
  apply hei.2.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hMi hpi.2)) hpi.1).trans_eq
  field_simp

theorem omitted_length (hd : 0 ≤ d) (ht : 0 < t) (hT : t ≤ T) :
    |depositLength d t / depositLength d T - 1| ≤ (T-t)/t := by
  have hp := deposit_positive hd (ht.trans_le hT)
  have he : depositLength d T = depositLength d t + ∫ r in t..T, exp (-(d*r)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
  have hi : depositLength d T - depositLength d t ≤ (T-t)*exp (-(d*t)) := by
    rw [he, add_sub_cancel_left]
    have h := intervalIntegral.integral_mono_on (μ := volume) hT
      (Continuous.intervalIntegrable (u := fun r => exp (-(d*r))) (by fun_prop) _ _)
      (intervalIntegrable_const (c := exp (-(d*t))))
      (fun r hr => exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hr.1 hd)))
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h
  have hle : depositLength d t ≤ depositLength d T := by
    rw [he]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hT (fun _ _ => (exp_pos _).le))
  rw [abs_of_nonpos (sub_nonpos.mpr (div_le_one_of_le₀ hle hp.le)), neg_sub,
    one_sub_div hp.ne', div_le_div_iff₀ hp ht]
  apply (mul_le_mul_of_nonneg_right hi ht.le).trans
  rw [mul_assoc, mul_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (deposit_weight hd ⟨ht.le,hT⟩) (sub_nonneg.mpr hT)

theorem deposit_restrict (hν : 0 < ν) (ht : 0 < t) (htT : t ≤ T)
    (hs : |σ| ≤ 1) (hf : |f| ≤ P)
    (h : ForcedDeposit X D U Z e q c σ ν d T)
    (hu : ∀ r ∈ Icc 0 t, 0 ≤ U r ∧ U r ≤ U t ∧ U r ≤ exp (ν*(r-T))/ν)
    (hz : ∀ r ∈ Icc 0 T, |Z r - f * exp (-(2*ν*U r))| ≤ η) (hd : 0 ≤ d) :
    |X t / meanMass ν d t - depositFactor σ (U t)*(exp (ν*(t-T))*f)| ≤
      (1+2*(1/ν))*η + depositSlope (1/ν) ν P * (2/ν/t) +
      depositResidual (1/ν) t e q / meanMass ν d t := by
  let m := exp (ν*(t-T))
  have hm : m ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos hν.le (sub_nonpos.mpr htT))
  have hp : 0 < m := exp_pos _
  have hi := Icc_subset_Icc (le_refl (0:ℝ)) htT
  have hj := Ioo_subset_Ioo (le_refl (0:ℝ)) htT
  have hx (r : ℝ) : exp (-(ν*t))*exp (-(d*r))*(m*Z r) =
      exp (-(ν*T))*exp (-(d*r))*Z r := by
    rw [show exp (-(ν*T)) = exp (-(ν*t))*m by unfold m; rw [← exp_add]; congr 1; ring]
    ring
  have h' : ForcedDeposit X D U (fun r => m*Z r) e q c σ ν d t := by
    refine ⟨h.zero,h.contX.mono hi,h.contD.mono hi,h.contU.mono hi,
      continuousOn_const.mul (h.contZ.mono hi),h.contE.mono hi,h.contQ.mono hi,
      fun r hr => h.exposure r (hj hr),?_,?_⟩
    · intro r hr
      rw [hx]
      exact h.coordinate r (hj hr)
    · intro r hr
      rw [hx]
      exact h.difference r (hj hr)
  have hu' (r : ℝ) (hr : r ∈ Icc 0 t) : 0 ≤ U r ∧ U r ≤ U t ∧ U r ≤ exp (ν*(r-t))/ν := by
    obtain ⟨h₁,h₂,h₃⟩ := hu r hr
    exact ⟨h₁,h₂,h₃.trans (div_le_div_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_left htT _) hν.le)) hν.le)⟩
  have hb := (hu' t (right_mem_Icc.mpr ht.le)).2.2
  simp only [sub_self, mul_zero, exp_zero] at hb
  have hf' : |m*f| ≤ P := by
    rw [abs_mul, abs_of_pos hp]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans hf
  refine deposit_estimate ht hd hν hs hf' h' hu' hb ?_
  intro r hr
  rw [mul_assoc, ← mul_sub, abs_mul, abs_of_pos hp]
  exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (hz r (hi hr))


/-- Centered windows, including arbitrary convergent sequences of nonpositive
shifts. Use σ = −1 for the first coordinate, σ = 1 for the second. -/
theorem centered_deposit_limit {time stop rate coeff err : ℕ → ℝ} {s : ℝ}
    {mean diff acc mode rem remD cat : ℕ → ℝ → ℝ}
    (hν : 0 < ν) (hT : Tendsto time atTop atTop)
    (ht : ∀ i, 0 < stop i) (htT : ∀ i, stop i ≤ time i)
    (hs : Tendsto (fun i => stop i - time i) atTop (𝓝 s))
    (hd : ∀ i, 0 ≤ rate i) (hσ : |σ| ≤ 1) (hf : ∀ i, |coeff i| ≤ P)
    (h : ∀ i, ForcedDeposit (mean i) (diff i) (acc i) (mode i) (rem i) (remD i) (cat i)
      σ ν (rate i) (time i))
    (hu : ∀ i r, r ∈ Icc 0 (stop i) → 0 ≤ acc i r ∧ acc i r ≤ acc i (stop i) ∧
      acc i r ≤ exp (ν*(r-time i))/ν)
    (hz : ∀ i r, r ∈ Icc 0 (time i) →
      |mode i r - coeff i * exp (-(2*ν*acc i r))| ≤ err i)
    (hacc : Tendsto (fun i => acc i (stop i)) atTop (𝓝 (exposure ν s)))
    (herr : Tendsto err atTop (𝓝 0))
    (hrem : Tendsto (fun i => depositResidual (1/ν) (time i) (rem i) (remD i) /
      meanMass ν (rate i) (time i)) atTop (𝓝 0)) :
    Tendsto (fun i => mean i (stop i) / meanMass ν (rate i) (time i) -
      depositFactor σ (exposure ν s)*coeff i) atTop (𝓝 0) := by
  let m := fun i => meanMass ν (rate i) (stop i)
  let M := fun i => meanMass ν (rate i) (time i)
  let F := fun i => depositFactor σ (acc i (stop i))
  let w := fun i => exp (ν*(stop i-time i))
  have htm : Tendsto stop atTop atTop := by
    simpa only [sub_add_cancel] using hs.add_atTop hT
  have hlen : Tendsto (fun i => depositLength (rate i) (stop i) /
      depositLength (rate i) (time i)) atTop (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) (hs.neg.div_atTop htm)
    rw [Real.norm_eq_abs, neg_sub]
    exact omitted_length (hd i) (ht i) (htT i)
  have hm : Tendsto (fun i => m i / M i) atTop (𝓝 (exp (-(ν*s)))) := by
    have he := ((continuous_exp.tendsto _).comp (hs.const_mul ν).neg).mul hlen
    rw [mul_one] at he
    refine he.congr fun i => ?_
    simp only [Function.comp_apply]
    unfold m M meanMass
    rw [show -(ν*(stop i-time i)) = -(ν*stop i) - -(ν*time i) by ring, exp_sub]
    exact div_mul_div_comm _ _ _ _
  have hmw (i : ℕ) : 0 < m i := mul_pos (exp_pos _) (deposit_positive (hd i) (ht i))
  have hMw (i : ℕ) : 0 < M i :=
    mul_pos (exp_pos _) (deposit_positive (hd i) ((ht i).trans_le (htT i)))
  have hr : Tendsto (fun i => depositResidual (1/ν) (stop i) (rem i) (remD i) / m i)
      atTop (𝓝 0) := by
    have hy := hrem.div hm (exp_pos _).ne'
    rw [zero_div] at hy
    refine squeeze_zero (fun i => div_nonneg (intervalIntegral.integral_nonneg
      (ht i).le (fun r _ => by positivity)) (hmw i).le) (fun i => ?_) hy
    change _ ≤ (depositResidual (1/ν) (time i) (rem i) (remD i) / M i) / (m i / M i)
    rw [div_div_div_cancel_right₀ (hMw i).ne']
    apply div_le_div_of_nonneg_right _ (hmw i).le
    have h1 := (h i).contE
    have h2 := (h i).contQ
    exact intervalIntegral.integral_mono_interval le_rfl (ht i).le (htT i)
      (Eventually.of_forall fun r => by positivity)
      (ContinuousOn.intervalIntegrable_of_Icc ((ht i).le.trans (htT i)) (by fun_prop))
  have hδ : Tendsto (fun i => mean i (stop i) / m i - F i * (w i * coeff i))
      atTop (𝓝 0) := by
    have hb := ((herr.const_mul (1+2*(1/ν))).add
      (((tendsto_const_nhds (x := 2/ν)).div_atTop htm).const_mul
      (depositSlope (1/ν) ν P))).add hr
    simp only [mul_zero, add_zero] at hb
    refine squeeze_zero_norm (fun i => ?_) hb
    rw [Real.norm_eq_abs]
    exact deposit_restrict hν (ht i) (htT i) hσ (hf i) (h i) (hu i) (hz i) (hd i)
  have hc : Continuous (depositFactor σ) := by unfold depositFactor; fun_prop
  have hF : Tendsto F atTop (𝓝 (depositFactor σ (exposure ν s))) :=
    (hc.tendsto _).comp hacc
  have hscale := ((hm.mul ((continuous_exp.tendsto _).comp (hs.const_mul ν))).mul hF).sub_const (depositFactor σ (exposure ν s))
  rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne', one_mul, sub_self] at hscale
  have hz' : Tendsto (fun i => ((m i / M i * w i)*F i - depositFactor σ (exposure ν s)) *
      coeff i) atTop (𝓝 0) := by
    have hh := hscale.abs.mul_const P
    rw [abs_zero, zero_mul] at hh
    refine squeeze_zero_norm (fun i => ?_) hh
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)
  have hh := (hm.mul hδ).add hz'
  rw [mul_zero, add_zero] at hh
  refine hh.congr fun i => ?_
  change _ = mean i (stop i) / M i - _
  have h1 := hmw i
  have h2 := hMw i
  field_simp
  ring

end PlacementProofs
end


