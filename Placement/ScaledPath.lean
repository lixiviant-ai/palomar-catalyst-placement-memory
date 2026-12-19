module
public import Placement.Evolution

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

theorem scaled_path (hk : 0 < k) (hr : r < t)
    (hg : ∀ u > 0, HasDerivAt (fun v => R.act v (c r)) (R.act u (V.L (c r))) u)
    (hd : HasDerivAt c (k • V.L (c r) + V.ν • (c r - (c r)^2)) r) :
    HasDerivAt (fun s => (1/exp (V.ν*(s-T))) • R.act (k*(t-s)) (c s))
      (-(R.act (k*(t-r)) ((V.ν/exp (V.ν*(r-T))) • (c r)^2))) r := by
  have h := backward hk hr R.joint hg hd
  have he := ((((hasDerivAt_id' r).sub_const T).const_mul V.ν).exp).inv (exp_ne_zero _)
  simp only [one_div]
  convert he.smul h using 1
  simp only [map_smul,map_sub,mul_one,smul_sub,smul_smul]
  rw [show -(exp (V.ν*(r-T)) * V.ν) / exp (V.ν*(r-T)) ^ 2 =
      -(V.ν / exp (V.ν*(r-T))) by field_simp]
  simp only [Pi.inv_apply,inv_mul_eq_div,neg_smul]
  abel

theorem projection (hs : 0 ≤ t) (u : C(Ω,ℝ)) (α : ℝ) :
    V.P t (α • removeMean V.μ u) = fluctuating V.μ (R.act t (α • u)) := by
  rw [R.reduced,map_smul,map_smul,map_smul,map_smul]
  change _ = α • removeMean V.μ (R.act t u)
  rw [R.commute hs]
  have h0 : moment V.μ 1 (removeMean V.μ u) = 0 := by
    change moment V.μ 1 (u - moment V.μ 1 u • (1:C(Ω,ℝ))) = 0
    rw [map_sub,map_smul,moment_one,smul_eq_mul,mul_one,sub_self]
  have he : removeMean V.μ (removeMean V.μ u) = removeMean V.μ u := by
    change removeMean V.μ u - moment V.μ 1 (removeMean V.μ u) • (1:C(Ω,ℝ)) = _
    rw [h0,zero_smul,sub_zero]
  rw [he]


theorem scaled_integral {d : ℝ} (hk : 0 < k) (hd : 0 < d) (hdt : d ≤ t) (ht : t ≤ T)
    (hc : ContinuousOn c (Ioc 0 T))
    (hg : ∀ r ∈ Ioo 0 T, ∀ u > 0, HasDerivAt (fun v => R.act v (c r)) (R.act u (V.L (c r))) u)
    (he : ∀ r ∈ Ioo 0 T, HasDerivAt c (k • V.L (c r) + V.ν • (c r - (c r)^2)) r) :
    let F := fun r => R.act (k*(t-r)) ((V.ν/exp (V.ν*(r-T))) • (c r)^2)
    IntervalIntegrable F volume d t ∧
    (1/exp (V.ν*(t-T))) • c t =
      R.act (k*(t-d)) ((1/exp (V.ν*(d-T))) • c d) - ∫ r in d..t, F r := by
  intro F
  have hct : ContinuousOn c (Icc d t) :=
    hc.mono fun r hr => ⟨hd.trans_le hr.1,hr.2.trans ht⟩
  have hl : ∀ r ∈ Icc d t, r ≤ t := fun _ h => h.2
  have hi : IntervalIntegrable F volume d t := by
    apply ContinuousOn.intervalIntegrable_of_Icc hdt
    exact R.path_cont hk hl (by fun_prop (disch := intros; positivity))
  refine ⟨hi,?_⟩
  have hp : ContinuousOn (fun s => (1/exp (V.ν*(s-T))) • R.act (k*(t-s)) (c s)) (Icc d t) :=
    ContinuousOn.smul (show ContinuousOn (fun s => 1/exp (V.ν*(s-T))) (Icc d t) by fun_prop (disch := intros; positivity)) (R.path_cont hk hl hct)
  have hs : Ioo d t ⊆ Ioo 0 T := Ioo_subset_Ioo hd.le ht
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hdt hp
    (fun r hr => R.scaled_path (T := T) hk hr.2 (hg r (hs hr)) (he r (hs hr))) hi.neg
  change (∫ r in d..t, -F r) = _ at h
  rw [intervalIntegral.integral_neg,sub_self,mul_zero,R.zero] at h
  rw [map_smul,neg_eq_iff_eq_neg.mp h]
  abel

end HeatFlow
end PlacementProofs



