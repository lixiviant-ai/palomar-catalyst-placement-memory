module
public import Placement.KernelSlope
public import Placement.KernelTimeDiff
public import Placement.SmoothVessel

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.SmoothVessel
open KernelOperator GaussianBound CatalystPlacement

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℝ → Kernel Ω}
  {n : ℕ} {A b σ r₀ t s B C : ℝ} {U : Set Ω}

namespace Data

private def budget (n : ℕ) (B C : ℝ) := 4*B+48*C*(1+2^((n:ℝ)/2))

private theorem budget_pos (n : ℕ) (hB : 0 ≤ B) (hC : 0 ≤ C) : 0 ≤ budget n B C := by
  unfold budget
  positivity

private theorem time_power (n : ℕ) (ht : t ∈ Ioc (0:ℝ) 1) :
    1 ≤ t^(-(n:ℝ)/2) :=
  one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) zero_le_two)

private theorem power_bound (n : ℕ) (ht : t ∈ Ioc (0:ℝ) 1) :
    1+(t/2)^(-(n:ℝ)/2) ≤ (1+2^((n:ℝ)/2))*t^(-(n:ℝ)/2) := by
  rw [Real.div_rpow ht.1.le (by norm_num),
    show (2:ℝ)^(-(n:ℝ)/2) = ((2:ℝ)^((n:ℝ)/2))⁻¹ by rw [neg_div,Real.rpow_neg (by norm_num)],
    div_inv_eq_mul]
  linarith [time_power n ht]

omit [MeasurableSpace Ω] [BorelSpace Ω] in
private theorem difference {q : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (hq : 0 < q) (hq' : q ≤ 1)
    (hC : 0 ≤ C)
    (he : ∀ h > 0, h < t/2 →
      ‖slope K t (t+h) - deriv K t‖ ≤ 12*h*(C*(1+(t/2)^(-(n:ℝ)/2)))/(t-h-t/2)^2)
    (x y : Ω) (h : ∀ s ∈ Icc t (2*t), K s x y ∈ Icc 0 (B*t^(-(n:ℝ)/2)*q^2)) :
    |deriv K t x y| ≤ budget n B C*t^(-(n:ℝ)/2)/t*q := by
  let u := t*q/4
  have hp := ht.1
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ t/4 := by unfold u; gcongr; exact mul_le_of_le_one_right hp.le hq'
  have hi := h t ⟨le_rfl,by linarith⟩
  have hj := h (t+u) ⟨by linarith,by linarith⟩
  have hs : |slope K t (t+u) x y| ≤ B*t^(-(n:ℝ)/2)*q^2/u := by
    rw [slope_def_module,add_sub_cancel_left,ContinuousMap.smul_apply,
      ContinuousMap.smul_apply,ContinuousMap.sub_apply,ContinuousMap.sub_apply,smul_eq_mul,
      abs_mul,abs_of_pos (inv_pos.mpr hu),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hi.2,hj.1],
      by linarith [hi.1,hj.2]⟩) (inv_pos.mpr hu).le
  let g := slope K t (t+u) - deriv K t
  have hg : |slope K t (t+u) x y - deriv K t x y| ≤
      12*u*(C*((1+2^((n:ℝ)/2))*t^(-(n:ℝ)/2)))/(t/4)^2 := by
    have hxy := ((g x).norm_coe_le_norm y).trans (g.norm_coe_le_norm x)
    rw [Real.norm_eq_abs] at hxy
    apply (hxy.trans (he u hu (by linarith))).trans
    have hh : t/4 ≤ t-u-t/2 := by linarith
    gcongr
    exact power_bound _ ht
  have htri := abs_sub (slope K t (t+u) x y) (slope K t (t+u) x y - deriv K t x y)
  rw [sub_sub_cancel] at htri
  apply (htri.trans (add_le_add hs hg)).trans_eq
  unfold budget u
  field_simp
  ring

/-- The intermediate difference estimate is used at the spatially adapted
step t exp(−dist(x,y)/√t)/4. The Gaussian factor absorbs the reciprocal
step. Integrating the resulting envelope removes the factor t^(-n/2). -/
private theorem row_control (H : Data μ K U n A b σ r₀) (hB : 0 < B)
    (hvol : ∀ x : Ω, ∀ r ∈ Ioc 0 r₀, vol μ x r ≤ B*r^n)
    (he : ∀ t > 0, ∀ h > 0, h < t/2 →
      ‖slope K t (t+h) - deriv K t‖ ≤
        12*h*(cost n A b σ r₀*(1+(t/2)^(-(n:ℝ)/2)))/(t-h-t/2)^2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ x, (∫ y, |deriv K t x y| ∂μ) ≤ D/t := by
  let u := r₀^2/σ/2
  have hu : 0 < u := half_pos (div_pos (pow_pos H.radius _) H.scale)
  let L := cost n A b σ r₀
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  let F := factor n A b σ * exp (16*σ)
  let B' := max B (r₀^n)⁻¹
  have hF : 0 ≤ F := by
    have := H.constant
    have := H.lower
    have := H.scale
    unfold F factor
    positivity
  have hB' : 0 ≤ B' := hB.le.trans (le_max_left _ _)
  have hD := mul_nonneg (mul_nonneg (budget_pos n hF hL) hB') (shellCost_nonneg n)
  refine ⟨max (budget n F L*B'*shellCost n) (budget n (2*L) L*u^(-(n:ℝ)/2)),
    hD.trans (le_max_left _ _),?_⟩
  intro t ht x
  have hp := ht.1
  have hi := (field_integrable μ (deriv K t x)).abs
  rcases le_total t u with hs|hs
  · have hz (y : Ω) : |deriv K t x y| ≤
        budget n F L*t^(-(n:ℝ)/2)/t*exp (-(dist x y/√t)) := by
      apply difference ht (exp_pos _) (exp_le_one_iff.mpr
        (neg_nonpos.mpr (div_nonneg dist_nonneg (Real.sqrt_nonneg _)))) hL (he _ hp) x y
      intro s hs'
      refine ⟨(H.pos _ (hp.trans_le hs'.1) _ _).le,?_⟩
      apply (H.envelope hp (by unfold u at hs; linarith) hs'.1 hs'.2 x y).trans_eq
      unfold F
      ring
    have hf : Integrable (fun y => exp (-(dist x y/√t))) μ :=
      field_integrable _ ⟨_,by fun_prop⟩
    have hq : 0 ≤ budget n F L*t^(-(n:ℝ)/2)/t := by
      have := budget_pos n hF hL
      positivity
    apply (integral_mono hi (hf.const_mul _) hz).trans
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (shells hp hB' (fun z _ hr =>
      volume_upper H.radius hvol z hr) x) hq).trans
    apply le_trans _ (div_le_div_of_nonneg_right (le_max_left _ _) hp.le)
    rw [in_scale _ hp]
    apply le_of_eq
    field_simp
  · have hz (y : Ω) : |deriv K t x y| ≤ budget n (2*L) L*t^(-(n:ℝ)/2)/t := by
      rw [← mul_one (budget n _ _ * _ / t)]
      apply difference ht zero_lt_one le_rfl hL (he _ hp) x y
      intro s hs'
      have hsp := hp.trans_le hs'.1
      refine ⟨(H.pos _ hsp _ _).le,?_⟩
      apply (GaussianBound.smooth H.toLocalEstimate (fun r hr a b => (H.pos r hr a b).le)
        H.mass H.restart s hsp x y).trans
      have hd := Real.rpow_le_rpow_of_nonpos hp hs'.1
        (show -(n:ℝ)/2 ≤ 0 by linarith [(Nat.cast_nonneg (α := ℝ) n)])
      have hh : 1+s^(-(n:ℝ)/2) ≤ 2*t^(-(n:ℝ)/2) := by linarith [time_power n ht]
      exact (mul_le_mul_of_nonneg_left hh hL).trans_eq (by ring)
    apply (integral_mono hi (integrable_const _) hz).trans
    simp only [integral_const,probReal_univ,one_smul]
    apply div_le_div_of_nonneg_right _ hp.le
    apply le_trans _ (le_max_right _ _)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hu hs
      (by linarith [(Nat.cast_nonneg (α := ℝ) n)])) (budget_pos n (by positivity) hL)

end Data

/-- Spatial kernel hypotheses plus spectral normalization for a connected
vessel. Neither time derivatives nor existence of solutions are inputs. -/
structure KernelData (V : Vessel Ω) (K : ℝ → Kernel Ω) (U : Set Ω)
    (n : ℕ) (A b σ r₀ B : ℝ) : Prop extends Data V.μ K U n A b σ r₀ where
  dim : 0 < n
  upper : 0 < B
  volume_upper : ∀ x : Ω, ∀ r ∈ Ioc 0 r₀, vol V.μ x r ≤ B*r^n
  first : ∀ t > 0, continuousOp V.μ (K t) V.ψ = exp (-t) • V.ψ
  normalized : ∀ v : C(Ω,ℝ), v ≠ 0 → (∫ z, v z ∂V.μ) = 0 → ∀ r > 0,
    (∀ t > 0, continuousOp V.μ (K t) v = exp (-r*t) • v) → 1 ≤ r

namespace KernelData
variable {V : Vessel Ω} (H : KernelData V K U n A b σ r₀ B)

include H in
theorem control : ∃ D : ℝ, Inputs V K U n A b σ r₀ D := by
  obtain ⟨D,hD,hrow⟩ := Data.row_control H.toData H.upper H.volume_upper H.toData.slope_error
  exact ⟨D,H.toData,H.dim,H.first,H.normalized,hD,
    fun t ht => H.toData.diff_kernel t ht.1,hrow⟩

theorem inputs (H : KernelData V K U n A b σ r₀ B) :
    Inputs V K U n A b σ r₀ H.control.choose := H.control.choose_spec

/-- The vessel heat operator obtained from the supplied spatial kernel. -/
def heat (H : KernelData V K U n A b σ r₀ B) : Heat V := H.inputs.heat

theorem act (t : ℝ) (ht : 0 < t) : H.heat.S t = continuousOp V.μ (K t) := by
  change heatOperator V.μ K t = _
  rw [heatOperator,ite_eq_left ht]

theorem trials {T k : ℕ → ℝ} (ht : ∀ i, 0 < T i) (hk : ∀ i, 0 < k i)
    (hg : Tendsto T atTop atTop) :
    ∃ p : Trials H.heat, p.T = T ∧ p.k = k :=
  H.inputs.trials ht hk hg

theorem solution {T k : ℝ} (ht : 0 < T) (hk : 0 < k)
    {w : (Ω → ℝ) × ℝ} (hw : w ∈ seeds V T) :
    ∃ u, SolutionOn H.heat T k w u :=
  has_solution (H := H.heat) H.inputs.core.generator
    (D := deriv H.heat.S) (H.inputs.bound.trans (le_max_left _ _))
    (fun s hs => (H.inputs.derivative s hs).1)
    (fun s hs => (H.inputs.derivative s hs).2) ht hk hw

end KernelData
end PlacementProofs.SmoothVessel
end
