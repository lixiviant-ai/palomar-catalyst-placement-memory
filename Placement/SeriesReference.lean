module
public import Placement.Reference
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section
noncomputable section
open Real Set Filter FormalMultilinearSeries
open scoped Topology ENNReal
namespace PlacementProofs

private abbrev FPS := FormalMultilinearSeries ℝ ℝ ℝ
private def nextSeries (p : FPS) : FPS :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compFormalMultilinearSeries p.derivSeries

private lemma next_coeff (p : FPS) (n : ℕ) :
    (nextSeries p).coeff n = (n+1:ℝ)*p.coeff (n+1) := by
  change p.derivSeries.coeff n 1 = _
  rw [FormalMultilinearSeries.derivSeries_coeff_one]
  simp [nsmul_eq_mul]

private lemma next_ball {f : ℝ → ℝ} {p : FPS} (hf : HasFPowerSeriesOnBall f p 0 1) :
    HasFPowerSeriesOnBall (deriv f) (nextSeries p) 0 1 :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp_hasFPowerSeriesOnBall hf.fderiv

private lemma ball_sum {f : ℝ → ℝ} {p : FPS} (hf : HasFPowerSeriesOnBall f p 0 1)
    {z : ℝ} (hz : z ∈ Metric.eball (0 : ℝ) 1) :
    HasSum (fun n => p.coeff n * z^n) (f z) := by
  simpa only [sub_zero,FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,mul_comm]
    using hf.hasSum_sub hz

private lemma shift_sum (a : ℕ → ℝ) {z B : ℝ}
    (h : HasSum (fun n : ℕ => (n+1:ℝ)*a (n+1)*z^n) B) :
    HasSum (fun n : ℕ => (n:ℝ)*a n*z^n) (z*B) := by
  apply (hasSum_nat_add_iff' 1).mp
  simpa [pow_succ,mul_comm,mul_assoc,mul_left_comm] using h.mul_left z

variable {ν d h β z ρ : ℝ}

theorem hypergeom_ball (h : ℝ) (hβ : 0 < β) :
    HasFPowerSeriesOnBall (ordinaryHypergeometric (-h) (-h) β)
      (ordinaryHypergeometricSeries ℝ (-h) (-h) β) 0 1 := by
  have hr : 1 ≤ (ordinaryHypergeometricSeries ℝ (-h) (-h) β).radius := by
    by_cases hn : ∃ n : ℕ, h = (n:ℝ)
    · obtain ⟨n,rfl⟩ := hn
      rw [ordinaryHypergeometric_radius_top_of_neg_nat₁]
      exact le_top
    rw [ordinaryHypergeometricSeries_radius_eq_one]
    intro n
    rw [neg_neg]
    exact ⟨fun he => hn ⟨n,he.symm⟩,fun he => hn ⟨n,he.symm⟩,by linarith [(Nat.cast_nonneg (α := ℝ) n)]⟩
  exact ((ordinaryHypergeometricSeries ℝ (-h) (-h) β).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le hr)).mono zero_lt_one hr

theorem hypergeom_recurrence (h : ℝ) (hβ : 0 < β) (n : ℕ) :
    ((n:ℝ)+β)*((n:ℝ)+1)*(ordinaryHypergeometricSeries ℝ (-h) (-h) β).coeff (n+1) =
      ((n:ℝ)-h)^2*(ordinaryHypergeometricSeries ℝ (-h) (-h) β).coeff n := by
  simp only [ordinaryHypergeometricSeries,FormalMultilinearSeries.coeff_ofScalars,
    ordinaryHypergeometricCoefficient,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    ascPochhammer_succ_eval,mul_inv_rev]
  rw [add_comm β]
  field_simp
  ring

private lemma abs_ball (hz : |z| < 1) : z ∈ Metric.eball (0:ℝ) 1 := by
  rw [Metric.mem_eball,edist_dist,dist_zero_right,Real.norm_eq_abs,← ENNReal.ofReal_one]
  exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hz

/-- Gauss's equation, including the polynomial cases in which the recurrence stops. -/
theorem hypergeom_ode (h : ℝ) (hβ : 0 < β) (hz : |z| < 1) :
    let F := fun x : ℝ => ordinaryHypergeometric (-h) (-h) β x
    z*(1-z)*deriv (deriv F) z + (β-(1-2*h)*z)*deriv F z - h^2*F z = 0 := by
  intro F
  let p := ordinaryHypergeometricSeries ℝ (-h) (-h) β
  have hf : HasFPowerSeriesOnBall F p 0 1 := hypergeom_ball h hβ
  have ha := ball_sum hf (abs_ball hz)
  have hb := ball_sum (next_ball hf) (abs_ball hz)
  have hc := ball_sum (next_ball (next_ball hf)) (abs_ball hz)
  have had := shift_sum p.coeff (z := z) (B := deriv F z)
    (hb.congr_fun fun n => by rw [next_coeff])
  have hbd := shift_sum (nextSeries p).coeff (z := z) (B := deriv (deriv F) z)
    (hc.congr_fun fun n => by simp only [next_coeff])
  have hadd := shift_sum (fun n : ℕ => (n:ℝ)*p.coeff n) (z := z)
    (B := z*deriv (deriv F) z + deriv F z)
    ((hbd.add hb).congr_fun fun n => by simp only [Nat.cast_add,Nat.cast_one,next_coeff]; ring)
  have he : z*deriv (deriv F) z + β*deriv F z =
      z*(z*deriv (deriv F) z + deriv F z) - 2*h*(z*deriv F z) + h^2*F z := by
    apply (hbd.add (hb.mul_left β)).unique
    apply ((hadd.sub (had.mul_left (2*h))).add (ha.mul_left (h^2))).congr_fun
    intro n
    simp only [next_coeff]
    have hh : ((n:ℝ)+β)*((n:ℝ)+1)*p.coeff (n+1) = ((n:ℝ)-h)^2*p.coeff n :=
      hypergeom_recurrence h hβ n
    linear_combination z^n * hh
  linarith

theorem damping_parameter (hd : 0 < d) :
    ∃ ρ ∈ Ioo (0:ℝ) 1, (1-ρ)^2 = d*ρ := by
  obtain ⟨ρ,hρ,he⟩ := intermediate_value_Icc' (zero_le_one (α := ℝ))
    (f := fun r => (1-r)^2-d*r) (by fun_prop) (show (0:ℝ) ∈ _ from
      ⟨by norm_num; linarith,by norm_num⟩)
  refine ⟨ρ,⟨lt_of_le_of_ne hρ.1 ?_,lt_of_le_of_ne hρ.2 ?_⟩,sub_eq_zero.mp he⟩
  · rintro rfl
    norm_num at he
  · rintro rfl
    norm_num at he
    linarith

private lemma gate_diff (ν t : ℝ) :
    HasDerivAt (gate ν) (ν*gate ν t*(1-gate ν t)) t := by
  have hg := (((hasDerivAt_id' t).const_mul (-ν)).exp.const_add 1).inv (by positivity)
  simp only [gate,one_div]
  convert hg using 1
  · ext x; simp [gate]
  field_simp
  ring

private lemma gate_limit (hν : 0 < ν) : Tendsto (gate ν) atBot (𝓝 0) := by
  have hx : Tendsto (fun t : ℝ => exp (ν*t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hν).mpr tendsto_id)
  have he : gate ν = fun t => exp (ν*t)/(1+exp (ν*t)) := by
    ext t
    rw [gate,neg_mul,exp_neg]
    field_simp
    ring
  rw [he]
  simpa using! hx.div (hx.const_add 1) (by norm_num : (1:ℝ)+0 ≠ 0)

def gaussMode (ν d ρ z : ℝ) : ℝ × ℝ :=
  let F := fun x : ℝ => ordinaryHypergeometric (-((1-ρ)/ν)) (-((1-ρ)/ν)) (d/ν) x
  let R := (1-z)^((1+ρ)/ν)
  (R*F z, R*(ρ*F z - ν*((1-z)*deriv F z)))

private lemma gate_power (hν : 0 < ν) (ρ t : ℝ) :
    HasDerivAt (fun s => (1-gate ν s)^((1+ρ)/ν))
      (-(1+ρ)*gate ν t*(1-gate ν t)^((1+ρ)/ν)) t := by
  have hn := (sub_pos.mpr (gate_bounds ν t).2).ne'
  convert ((gate_diff ν t).const_sub 1).rpow_const (p := (1+ρ)/ν) (.inl hn) using 1
  rw [Real.rpow_sub_one hn]
  field_simp

private lemma transformed_ode (hν : 0 < ν) (hr : (1-ρ)^2 = d*ρ)
    {u v w : ℝ} (R : ℝ)
    (he : z*(1-z)*w + (d/ν-(1-2*((1-ρ)/ν))*z)*v - ((1-ρ)/ν)^2*u = 0) :
    z*(R*u-3*(R*(ρ*u-ν*((1-z)*v))))-d*(R*(ρ*u-ν*((1-z)*v))) =
      -(1+ρ)*z*R*(ρ*u-ν*((1-z)*v)) +
      R*(ρ*(v*(ν*z*(1-z)))-ν*(-(ν*z*(1-z))*v+(1-z)*(w*(ν*z*(1-z))))) := by
  field_simp at he
  linear_combination R*(1-z)*he + R*u*hr

theorem gauss_mode_ode (hν : 0 < ν) (hd : 0 < d) (hr : (1-ρ)^2 = d*ρ) (t : ℝ) :
    ModeAt (gate ν) d (fun s => gaussMode ν d ρ (gate ν s)) t := by
  let h := (1-ρ)/ν
  let F := fun x : ℝ => ordinaryHypergeometric (-h) (-h) (d/ν) x
  have hz := (abs_of_pos (gate_bounds ν t).1).trans_lt (gate_bounds ν t).2
  have hf := hypergeom_ball h (div_pos hd hν)
  have hg := gate_diff ν t
  have hu : HasDerivAt (F ∘ gate ν) (deriv F (gate ν t)*(ν*gate ν t*(1-gate ν t))) t :=
    (hf.analyticAt_of_mem (abs_ball hz)).differentiableAt.hasDerivAt.comp t hg
  have hv : HasDerivAt (deriv F ∘ gate ν)
      (deriv (deriv F) (gate ν t)*(ν*gate ν t*(1-gate ν t))) t :=
    ((next_ball hf).analyticAt_of_mem (abs_ball hz)).differentiableAt.hasDerivAt.comp t hg
  have hR := gate_power hν ρ t
  have hq := hR.mul ((hu.const_mul ρ).sub ((((hg.const_sub 1).mul hv)).const_mul ν))
  unfold ModeAt
  convert (hR.mul hu).prodMk hq using 1
  · rfl
  apply Prod.ext
  · dsimp [gaussMode,Function.comp_def,F,h]
    ring
  · exact transformed_ode hν hr _ (hypergeom_ode h (div_pos hd hν) hz)

theorem gauss_mode_initial (hν : 0 < ν) (hd : 0 < d) (hr : (1-ρ)^2 = d*ρ) :
    gaussMode ν d ρ 0 = (1,0) := by
  have he := hypergeom_ode ((1-ρ)/ν) (div_pos hd hν) (z := 0) (by norm_num)
  simp only [gaussMode,zero_mul,sub_zero,one_rpow,ordinaryHypergeometric_zero,
    one_mul,mul_one,zero_add] at he ⊢
  field_simp at he
  congr 1
  apply sub_eq_zero.mpr
  apply mul_left_cancel₀ hd.ne'
  linarith

theorem gauss_reference (hν : 0 < ν) (hd : 0 < d) (hr : (1-ρ)^2 = d*ρ) :
    reference hν hd.le = fun t => gaussMode ν d ρ (gate ν t) := by
  let h := (1-ρ)/ν
  let F := fun x : ℝ => ordinaryHypergeometric (-h) (-h) (d/ν) x
  have hf := hypergeom_ball h (div_pos hd hν)
  have hz := abs_ball (z := 0) (by norm_num)
  have hu : ContinuousAt F 0 := (hf.analyticAt_of_mem hz).continuousAt
  have hv : ContinuousAt (deriv F) 0 := ((next_ball hf).analyticAt_of_mem hz).continuousAt
  have hR : ContinuousAt (fun z : ℝ => (1-z)^((1+ρ)/ν)) 0 :=
    (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))
  have hc : ContinuousAt (gaussMode ν d ρ) 0 :=
    (hR.mul hu).prodMk (hR.mul ((continuousAt_const.mul hu).sub
      (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).mul hv))))
  apply Eq.symm
  apply reference_unique hν hd.le (gauss_mode_ode hν hd hr)
  rw [← gauss_mode_initial hν hd hr]
  exact hc.tendsto.comp (gate_limit hν)

/-- The first component at time zero in the differentially damped case. -/
theorem gauss_baseline (hν : 0 < ν) (hd : 0 < d) (hr : (1-ρ)^2 = d*ρ) :
    (reference hν hd.le 0).1 = (2:ℝ)^(-((1+ρ)/ν)) *
      ordinaryHypergeometric (-((1-ρ)/ν)) (-((1-ρ)/ν)) (d/ν) ((1:ℝ)/2) := by
  simp only [gauss_reference hν hd hr, show gate ν 0 = 1/2 by norm_num [gate],gaussMode]
  rw [show (1:ℝ)-1/2 = (2:ℝ)⁻¹ by norm_num,Real.inv_rpow (by norm_num),
    Real.rpow_neg (by norm_num)]

end PlacementProofs
end
