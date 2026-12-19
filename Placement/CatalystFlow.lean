module
public import Placement.ScaledPath
public import Placement.Generator

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

namespace HeatFlow
variable {V : System Ω} (R : HeatFlow V)
variable {T k t r : ℝ} {c : ℝ → C(Ω,ℝ)}

theorem sink {H : C(Ω,ℝ)} (hk : 0 < k) (ht : t ∈ Ioc 0 T)
    (hc : ContinuousOn c (Ioc 0 T)) (hr : ∀ r ∈ Ioo 0 T, R.regular (c r))
    (he : ∀ r ∈ Ioo 0 T, HasDerivAt c (k • V.L (c r) + V.ν • (c r - (c r)^2)) r)
    (hlim : Tendsto (fun r => R.act (k*(t-r)) (c r)) (𝓝[>] 0)
      (𝓝 (exp (-V.ν*T) • H))) :
    ∃ g : Ω → ℝ, (∀ x, 0 ≤ g x) ∧
      ∀ x, c t x = exp (V.ν*(t-T))*(H x-g x) := by
  let v := (1/exp (V.ν*(t-T))) • c t
  refine ⟨fun x => H x - v x,?_,?_⟩
  · intro x
    apply sub_nonneg.mpr
    let L : C(Ω,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
    have hc₁ : Continuous (fun d => 1/exp (V.ν*(d-T))) := by fun_prop (disch := intros; positivity)
    have hm := L.continuous.continuousAt.tendsto.comp
      ((hc₁.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.smul hlim)
    rw [zero_sub,mul_neg,neg_mul,smul_smul,div_mul_cancel₀ _ (exp_ne_zero _),one_smul] at hm
    apply ge_of_tendsto hm
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.1)] with d hd hdt
    obtain ⟨hi,h⟩ := R.scaled_integral hk hd (le_of_lt hdt) ht.2 hc
      (fun s hs _ hu => R.act_deriv (hr s hs) hu) he
    rw [map_smul] at h
    change L v ≤ L _
    unfold v
    rw [h,map_sub,sub_le_self_iff,← L.intervalIntegral_comp_comm hi]
    apply intervalIntegral.integral_nonneg (le_of_lt hdt)
    intro s hs
    apply R.positive _ (mul_nonneg hk.le (sub_nonneg.mpr hs.2)) _ _ x
    intro y
    simp only [ContinuousMap.smul_apply,ContinuousMap.pow_apply,smul_eq_mul]
    have := V.growth
    positivity
  · intro x
    simp only [sub_sub_cancel,v,ContinuousMap.smul_apply,smul_eq_mul]
    field_simp


theorem mild {d : ℝ} (hk : 0 < k) (hd : 0 < d) (hdt : d ≤ t) (ht : t ≤ T)
    (hc : ContinuousOn c (Ioc 0 T)) (hr : ∀ r ∈ Ioo 0 T, R.regular (c r))
    (he : ∀ r ∈ Ioo 0 T, HasDerivAt c (k • V.L (c r) + V.ν • (c r - (c r)^2)) r) :
    (1/exp (V.ν*(t-T))) • removeMean V.μ (c t) =
      V.P (k*(t-d)) ((1/exp (V.ν*(d-T))) • removeMean V.μ (c d)) -
        ∫ r in d..t, V.P (k*(t-r)) ((V.ν/exp (V.ν*(r-T))) • removeMean V.μ ((c r)^2)) := by
  obtain ⟨hi,h⟩ := R.scaled_integral hk hd hdt ht hc
    (fun s hs _ hu => R.act_deriv (hr s hs) hu) he
  have hh := congrArg (fluctuating V.μ) h
  rw [map_sub,← (fluctuating V.μ).intervalIntegral_comp_comm hi,map_smul] at hh
  rw [R.projection (mul_nonneg hk.le (sub_nonneg.mpr hdt))]
  refine hh.trans ?_
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hdt] at hs
  exact (R.projection (mul_nonneg hk.le (sub_nonneg.mpr hs.2)) _ _).symm

end HeatFlow
end PlacementProofs
