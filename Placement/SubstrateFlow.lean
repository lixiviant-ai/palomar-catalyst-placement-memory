module
public import Placement.Evolution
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

theorem substrates {δ : ℝ} {a b : ℝ → C(Ω,ℝ)}
    (ha : ContinuousOn a (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hc : ContinuousOn c (Ioc 0 T)) (hcap : ∀ r ∈ Ioc 0 T, ‖c r‖ ≤ 1)
    (ha₀ : a 0 = V.ψ) (hb₀ : b 0 = 0)
    (hra : ∀ r ∈ Ioo 0 T, R.regular (a r)) (hrb : ∀ r ∈ Ioo 0 T, R.regular (b r))
    (hd : ∀ r ∈ Ioo 0 T, Dynamics V.L V.x V.y k V.ν δ r a b c) :
    SubstrateMild V.μ V.S V.M V.x V.y δ T V.ψ a b c := by
  have hA := fun t (ht : t ∈ Icc 0 T) => R.represent V.slow ht ha hc hcap
    (G := fun r => sourceA δ (a r) (b r)) (by unfold sourceA; fun_prop)
    (fun r hr _ hu => R.act_deriv (hra r hr) hu) (fun r hr => (hd r hr).first)
  have hB := fun t (ht : t ∈ Icc 0 T) => R.represent (V.slow.trans_le V.order) ht hb hc hcap
    (G := fun r => sourceB δ (a r) (b r)) (by unfold sourceB; fun_prop)
    (fun r hr _ hu => R.act_deriv (hrb r hr) hu) (fun r hr => (hd r hr).second)
  refine ⟨?_,?_,ha,hb,fun t ht => (hA t ht).1,fun t ht => (hB t ht).1,?_,?_⟩
  · intro s hs u
    rw [R.full]
    exact R.contraction hs u
  · intro s hs u
    rw [R.full,R.commute hs]
    have hz : average V.μ (removeMean V.μ u) = 0 := by
      change moment V.μ 1 (u - moment V.μ 1 u • (1:C(Ω,ℝ))) = 0
      rw [map_sub,map_smul,moment_one,smul_eq_mul,mul_one,sub_self]
    exact (R.gap s hs _ hz).trans (by gcongr; linarith [V.gap])
  · intro t ht
    have h := (hA t ht).2
    rw [ha₀,R.full,R.first _ (mul_nonneg V.slow.le ht.1)] at h
    exact h
  · intro t ht
    have h := (hB t ht).2
    rw [hb₀,R.full,map_zero,sub_zero] at h
    exact h

end HeatFlow
end PlacementProofs
