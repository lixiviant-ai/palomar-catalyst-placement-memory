module
public import Placement.Reference

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace PlacementProofs

variable {ν : ℝ}

/-- When no differential damping remains, all time dependence enters through
the scalar exposure. -/
theorem exposure_mode {v : ℝ → ℝ} {a t : ℝ} (hv : HasDerivAt v a t) :
    ModeAt (fun _ => a) 0 (fun s => reactionFlow (v s) (1,0)) t := by
  have hh := (reactionFlow_ode (v t) (1,0)).scomp t hv
  unfold ModeAt
  convert hh using 1
  · rfl
  ext <;> simp [reaction]
  ring

theorem equal_reference (hν : 0 < ν) (s : ℝ) :
    reference hν (le_refl (0:ℝ)) s =
      (exp (-2*exposure ν s)*(1+exposure ν s),exp (-2*exposure ν s)*exposure ν s) := by
  have hlim : Tendsto (fun t => reactionFlow (exposure ν t) (1,0)) atBot (𝓝 (1,0)) := by
    have hc : Continuous (fun t => reactionFlow t (1,0)) := continuous_iff_continuousAt.mpr
      (fun t => (reactionFlow_ode t (1,0)).continuousAt)
    simpa [Function.comp_def,reactionFlow_zero] using (hc.tendsto 0).comp (exposure_atBot hν)
  have h := reference_unique hν (le_refl (0:ℝ))
    (fun t => exposure_mode (exposure_deriv hν t)) hlim
  rw [← h]
  ext <;> simp [reactionFlow,shifted,reaction]
  ring

theorem equal_baseline (hν : 0 < ν) :
    (reference hν (le_refl (0:ℝ)) 0).1 = exp (-2*(log 2/ν))*(1+log 2/ν) := by
  rw [equal_reference]
  norm_num [exposure]

private def oneFlow (ν s r : ℝ) :=
  reactionFlow (exposure ν s - exposure ν (s-r)) (1,0)

private theorem oneFlow_adjoint (hν : 0 < ν) (s : ℝ) :
    Adjoint (fun t => gate ν (s-t)) (fun r => (oneFlow ν s r).1)
      (fun r => (oneFlow ν s r).2) 0 := by
  have h (t : ℝ) : HasDerivAt (fun r => exposure ν s - exposure ν (s-r))
      (gate ν (s-t)) t := by
    simpa [Function.comp_def] using ((exposure_deriv hν (s-t)).comp t
      ((hasDerivAt_id' t).const_sub s)).const_sub (exposure ν s)
  have H (t : ℝ) : ModeAt (fun t => gate ν (s-t)) 0 (oneFlow ν s) t :=
    exposure_mode (h t)
  refine ⟨by simp [oneFlow,reactionFlow_zero],by simp [oneFlow,reactionFlow_zero],?_,?_⟩
  · intro t _
    have ht := H t
    unfold ModeAt at ht
    simpa using! ht.hasFDerivAt.fst.hasDerivAt
  · intro t _
    have ht := H t
    unfold ModeAt at ht
    simpa using! ht.hasFDerivAt.snd.hasDerivAt

/-- The matrix factor loses its dependence on backward time. -/
theorem equal_coupling (v w : ℝ) :
    coupling w (reactionFlow (v-w) (1,0)).1 (reactionFlow (v-w) (1,0)).2 =
      4*v*exp (-2*v) := by
  rw [coupling_eq]
  have he : exp (-2*v) = exp (-2*w)*exp (-2*(v-w)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [he]
  simp [reactionFlow,shifted,reaction]
  ring

private def prim (ν r : ℝ) :=
  -(log (1+exp (-ν*r)) - exp (-ν*r)/(1+exp (-ν*r)))/ν

private theorem prim_deriv (hν : 0 < ν) (r : ℝ) :
    HasDerivAt (prim ν) (exp (-ν*r)*gate ν (0-r)*(1-gate ν (0-r))) r := by
  have he := ((hasDerivAt_id' r).const_mul (-ν)).exp
  have ha := he.const_add 1
  have hn : 1+exp (-ν*r) ≠ 0 := by positivity
  have hg : gate ν (0-r) = exp (-ν*r)/(1+exp (-ν*r)) := by
    unfold gate
    rw [zero_sub, mul_neg,exp_neg]
    field_simp
    ring
  rw [hg]
  convert (((ha.log hn).sub (he.div ha hn)).neg.div_const ν) using 1
  · rfl
  field_simp
  ring

private theorem prim_limit (hν : 0 < ν) : Tendsto (prim ν) atTop (𝓝 0) := by
  have he : Tendsto (fun r => exp (-ν*r)) atTop (𝓝 0) := by
    simp only [neg_mul]
    exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hν))
  have hn : (1:ℝ)+0 ≠ 0 := by norm_num
  unfold prim
  simpa using! ((((he.const_add 1).log hn).sub
    (he.div (he.const_add 1) hn)).neg.div_const ν)

/-- The equal-rate kernel is explicit at the compensating catalyst rate.
The integral is over the entire positive half-line. -/
theorem equal_kernel (hν : 0 < ν) (x : ℝ) :
    forwardKernel ν 0 x (x-ν) (le_refl (0:ℝ)) =
      4*exposure ν 0*exp (-2*exposure ν 0)*((log 2-1/2)/ν) := by
  let A := 4*exposure ν 0*exp (-2*exposure ν 0)
  let f := fun r => prim ν r*A
  let p := fun r => (oneFlow ν 0 r).1
  let q := fun r => (oneFlow ν 0 r).2
  have h := oneFlow_adjoint hν 0
  have hd (r : ℝ) (_ : r ∈ Ici (0:ℝ)) :
      HasDerivAt f (kernelDensity ν 0 x (x-ν) p q r) r := by
    unfold kernelDensity p q oneFlow
    rw [equal_coupling,sub_sub_cancel]
    exact (prim_deriv hν r).mul_const A
  have hl : Tendsto f atTop (𝓝 0) := by simpa [f] using (prim_limit hν).mul_const A
  have hi := density_integrable hν (le_refl (0:ℝ)) h (by linarith : x-ν < x)
  rw [forwardKernel_eq _ h,returnKernel,integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hl]
  unfold f prim A
  norm_num
  ring

theorem equal_kernel_unit (x : ℝ) :
    forwardKernel 1 0 x (x-1) (le_refl (0:ℝ)) = log 2*(log 2-1/2) := by
  rw [equal_kernel zero_lt_one]
  have he : exp (-2*log 2) = 1/4 := by
    rw [neg_mul, exp_neg, two_mul, exp_add,exp_log (by norm_num : (0:ℝ)<2)]
    norm_num
  rw [show exposure 1 0 = log 2 by norm_num [exposure],he]
  ring

end PlacementProofs
end

