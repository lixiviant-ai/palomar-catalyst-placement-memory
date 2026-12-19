module
public import Placement.ClassicalPath
public import Mathlib.Analysis.Calculus.FDeriv.Extend

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : System Ω} {R : HeatFlow V} {w : Initial Ω}
  {u : Trajectory Ω} {T k : ℝ}

/-- Right derivative of the spatial average of A. The catalyst at time zero
enters only through its integral trace, allowing discontinuous placements. -/
theorem ClassicalPath.initial_mean_derivative (h : ClassicalPath R T k w u)
    (hT : 0 < T) (hf : Integrable w.1 V.μ) :
    HasDerivWithinAt (fun t => 1 + w.2 * average V.μ (u.a t))
      (-w.2 * exp (-V.ν*T) * overlap V w) (Ici 0) 0 := by
  let g (t : ℝ) := sourceA w.2 (u.a t) (u.b t) + V.ψ
  have hs : Ioo (0:ℝ) T ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT hT
  have hg : ContinuousOn g (Icc 0 T) := by
    have ha := h.ca
    have hb := h.cb
    unfold g sourceA
    fun_prop
  have ht : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have h₀ : g 0 = 0 := by simp [g,h.a₀,h.b₀,sourceA]
    rw [← h₀]
    exact (hg 0 ⟨le_rfl,hT.le⟩).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset hs Ioo_subset_Icc_self)))
  have he : Tendsto (fun t => moment V.μ (g t) (u.c t)) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using ht.norm : Tendsto (fun t => ‖g t‖) _ (𝓝 0))
    filter_upwards [hs] with t h₁
    rw [Real.norm_eq_abs]
    exact (moment_bound _ _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (h.cap t ⟨h₁.1,h₁.2.le⟩))
  have hd (t) (hr : t ∈ Ioo 0 T) : HasDerivAt (fun r => average V.μ (u.a r))
      (moment V.μ (g t) (u.c t) - moment V.μ V.ψ (u.c t)) t := by
    have hp := test_deriv V.μ 1 (h.eqn t hr).first
    rw [map_add,map_smul,(R.green (h.ra t hr)).1,smul_zero,zero_add] at hp
    have hx : moment V.μ (g t) (u.c t) = moment V.μ 1
        (u.c t * sourceA w.2 (u.a t) (u.b t)) + moment V.μ V.ψ (u.c t) := by
      have hi := map_add (moment V.μ 1) (u.c t * sourceA w.2 (u.a t) (u.b t)) (u.c t * V.ψ)
      rw [← mul_add] at hi
      simpa [g,moment] using hi
    rw [hx,add_sub_cancel_right]
    exact hp
  have hd₀ : HasDerivWithinAt (fun r => average V.μ (u.a r))
      (0-exp (-V.ν*T)*overlap V w) (Ici 0) 0 := by
    apply hasDerivWithinAt_Ici_of_tendsto_deriv (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      _ hs
    · exact (he.sub (h.trace.moment_limit hf V.ψ)).congr'
        (eventually_of_mem hs fun t hr => (hd t hr).deriv.symm)
    · exact ((testCLM V.μ 1).continuous.comp_continuousOn h.ca 0
        ⟨le_rfl,hT.le⟩).mono Ioo_subset_Icc_self
  convert (hd₀.const_mul w.2).const_add (1:ℝ) using 1
  ring

namespace Scaling
variable {ν ε x b : ℝ}

def center (ν ε : ℝ) := log (1/ε) / ν

theorem clock (hν : 0 < ν) (hε : ε ∈ Ioo (0:ℝ) 1) :
    0 < center ν ε ∧ exp (-ν*center ν ε) = ε ∧
    flat ν (center ν ε) 0 = ε ∧ flat ν (center ν ε) (center ν ε) = 1/(2-ε) := by
  have he : exp (-ν*center ν ε) = ε := by
    rw [center,neg_mul,mul_div_cancel₀ _ hν.ne',one_div,log_inv,neg_neg,exp_log hε.1]
  rw [flat_initial,flat_center,he]
  exact ⟨div_pos (log_pos ((lt_div_iff₀ hε.1).mpr (by simpa using hε.2))) hν,rfl,rfl,rfl⟩

theorem deposit_zero (T : ℝ) : depositLength 0 T = T := by
  simp [depositLength]

theorem leading_mean (ν x b ε f T : ℝ) :
    (∫ t in (0:ℝ)..T, -(ε*f*exp ((ν-b)*t))*exp (-(x*t))) =
      -f*(ε*depositLength (x-ν+b) T) := by
  unfold depositLength
  rw [← mul_assoc,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [neg_mul,mul_assoc (ε*f),← exp_add, show (ν-b)*t+-(x*t) = -((x-ν+b)*t) by ring]
  ring

theorem return_ratio (ν x b T : ℝ) :
    exp (-ν*T)*depositLength (x-ν+b) T * exp (-(b*T)) / exp (-(x*T)) =
      exp ((x-ν)*T-b*T)*depositLength (x-ν+b) T := by
  rw [div_eq_mul_inv,← exp_neg,neg_neg]
  have he : exp ((x-ν)*T-b*T) = exp (-ν*T)*exp (-(b*T))*exp (x*T) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  rw [he]
  ring

theorem slow_mean (hx : x < ν) (hb : 0 ≤ b) (ht : 0 ≤ T) :
    exp (-ν*T)*depositLength (x-ν+b) T ≤ exp (-(x*T))/(ν-x) := by
  have hp : 0 < ν-x := sub_pos.mpr hx
  have hm : depositLength (x-ν+b) T ≤ depositLength (x-ν) T := by
    apply intervalIntegral.integral_mono_on ht (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro r hr
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) hr.1))
  apply (mul_le_mul_of_nonneg_left hm (exp_pos _).le).trans
  rw [depositLength_formula (by linarith : x-ν ≠ 0),show x-ν = -(ν-x) by ring,
    div_neg,← neg_div,neg_sub,← mul_div_assoc,mul_sub,← exp_add,
    show -ν*T + -(-(ν-x)*T) = -(x*T) by ring]
  exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hp.le

theorem fast_relative (hx : ν < x) (hb : 0 ≤ b) (ht : 0 ≤ T) :
    0 ≤ 1 - (x-ν+b)*depositLength (x-ν+b) T ∧
      1 - (x-ν+b)*depositLength (x-ν+b) T ≤ exp (-((x-ν)*T)) := by
  have hd : x-ν+b ≠ 0 := by linarith
  rw [depositLength_formula hd,mul_div_cancel₀ _ hd,sub_sub_cancel]
  exact ⟨(exp_pos _).le,exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) ht))⟩

theorem equal_ratio (hb : 0 < b) (ht : 0 < T) :
    returnScale 0 T b = T*exp (-(b*T))*(1-exp (-(b*T)))/(b*T) := by
  simp only [returnScale,zero_mul,zero_sub,zero_add]
  field_simp

theorem center_tendsto (hν : 0 < ν) : Tendsto (center ν) (𝓝[>] 0) atTop := by
  unfold center
  simpa only [one_div,Function.comp_def] using
    (tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).atTop_div_const hν

theorem equilibrium {A B C : ℝ} (hb : 0 < B) (hc : 0 < C) :
    (C*(1-A*B) = 0 ∧ C*(A*B+1-2*B^2) = 0 ∧ C*(1-C) = 0) ↔
      A = 1 ∧ B = 1 ∧ C = 1 := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    have hu := (mul_eq_zero.mp h₁).resolve_left hc.ne'
    have hv := (mul_eq_zero.mp h₂).resolve_left hc.ne'
    have hw := (mul_eq_zero.mp h₃).resolve_left hc.ne'
    have he : (B-1)*(B+1) = 0 := by linarith
    have h : B = 1 := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by positivity))
    rw [h,mul_one] at hu
    exact ⟨by linarith,h,by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num

theorem slow_return (hx : x < ν) (hb : 0 ≤ b) (ht : 0 ≤ T) :
    exp ((x-ν)*T-b*T)*depositLength (x-ν+b) T ≤ exp (-(b*T))/(ν-x) := by
  rw [← return_ratio,div_le_div_iff₀ (exp_pos _) (sub_pos.mpr hx)]
  have hu := (le_div_iff₀ (sub_pos.mpr hx)).mp (slow_mean hx hb ht)
  linarith only [mul_le_mul_of_nonneg_right hu (exp_pos (-(b*T))).le]

theorem slow_return_limit {t d : ℕ → ℝ} (hx : x < ν) (hb : ∀ i, 0 ≤ d i)
    (ht : ∀ i, 0 ≤ t i) (hξ : Tendsto (fun i => d i*t i) atTop atTop) :
    Tendsto (fun i => exp ((x-ν)*t i-d i*t i)*depositLength (x-ν+d i) (t i))
      atTop (𝓝 0) := by
  apply squeeze_zero _ (fun i => slow_return hx (hb i) (ht i))
  · simpa only [zero_div,Function.comp_def] using
      (tendsto_exp_neg_atTop_nhds_zero.comp hξ).div_const (ν-x)
  · exact fun i => mul_nonneg (exp_pos _).le
      (intervalIntegral.integral_nonneg (ht i) fun _ _ => (exp_pos _).le)

/-- At a fixed spatial point lA,lB,lC denote the Neumann Laplacians in
physical units, before division by the first positive eigenvalue μ. -/
theorem physical_rates {A B C : ℝ → ℝ} {γ μ DA DB DC lA lB lC r : ℝ}
    (hk : 0 < k) (hμ : 0 < μ)
    (ha : HasDerivAt A (DA*lA + k*C r*(1-A r*B r)) r)
    (hb : HasDerivAt B (DB*lB + k*C r*(A r*B r+1-2*B r^2)) r)
    (hc : HasDerivAt C (DC*lC + γ*C r*(1-C r)) r) :
    HasDerivAt (fun t => A (t/k)-1)
      (μ*DA/k * (lA/μ) + C r*sourceA 1 (A r-1) (B r-1)) (k*r) ∧
    HasDerivAt (fun t => B (t/k)-1)
      (μ*DB/k * (lB/μ) + C r*sourceB 1 (A r-1) (B r-1)) (k*r) ∧
    HasDerivAt (fun t => C (t/k))
      (μ*DC/k * (lC/μ) + γ/k*C r*(1-C r)) (k*r) := by
  have ht := (hasDerivAt_id' (k*r)).div_const k
  have scale {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d r) :
      HasDerivAt (fun t => f (t/k)) (d*(1/k)) (k*r) :=
    HasDerivAt.comp (k*r) (show HasDerivAt f d (k*r/k) by rwa [mul_div_cancel_left₀ _ hk.ne']) ht
  refine ⟨?_,?_,?_⟩
  · convert (scale ha).sub_const 1 using 1
    simp only [sourceA,one_smul]
    field_simp
    ring
  · convert (scale hb).sub_const 1 using 1
    simp only [sourceB,one_smul]
    field_simp
    ring
  · convert scale hc using 1
    field_simp

theorem first_decay {μ D r : ℝ} (hk : 0 < k) :
    exp (-((μ*D/k)*(k*r))) = exp (-(μ*D*r)) := by
  rw [← mul_assoc,div_mul_cancel₀ _ hk.ne']

theorem free_readout (V : System Ω) {δ : ℝ} (hδ : δ ≠ 0) (T : ℝ) :
    moment V.μ V.ψ (δ • freeField V.x V.ψ T) / (δ*exp (-(V.x*T))) = 1 := by
  rw [freeField,map_smul,map_smul,V.unit,smul_eq_mul,smul_eq_mul,mul_one]
  exact div_self (mul_ne_zero hδ (exp_ne_zero _))

end Scaling
end PlacementProofs
end
