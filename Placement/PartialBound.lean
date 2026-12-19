module
public import Placement.Continuation

@[expose] public section
noncomputable section
open Set
namespace PlacementProofs.HeatFlow
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : System Ω} (R : HeatFlow V)
  {U T k δ : ℝ} {a b c : ℝ → C(Ω,ℝ)}

/-- All shorter classical trajectories obey the same bound in physical
concentrations, irrespective of the length of their interval of existence. -/
theorem partial_bound (hU : U ≤ T) (hδ : 0 < δ) (hi : ∀ z, 0 ≤ 1+δ*V.ψ z)
    (a₀ : a 0 = V.ψ) (b₀ : b 0 = 0)
    (ca : ContinuousOn a (Icc 0 U)) (cb : ContinuousOn b (Icc 0 U))
    (ra : ∀ r ∈ Ioo 0 U, R.regular (a r)) (rb : ∀ r ∈ Ioo 0 U, R.regular (b r))
    (eqn : ∀ r ∈ Ioo 0 U, Dynamics V.L V.x V.y k V.ν δ r a b c)
    (rangeC : ∀ r ∈ Ioc 0 U, ∀ z, c r z ∈ Icc (0:ℝ) 1)
    (t : ℝ) (ht : t ∈ Icc 0 U) :
    ‖1+δ • a t‖ ≤ 1+δ*‖V.ψ‖+T ∧
    ‖1+δ • b t‖ ≤ 1+δ*‖V.ψ‖+T := by
  have hJ : 1 ≤ 1+δ*‖V.ψ‖ := le_add_of_nonneg_right (by positivity)
  have h₀ : ∀ z, 1+δ*a 0 z ≤ 1+δ*‖V.ψ‖ := by
    intro z
    rw [a₀]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ hδ.le
    exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact V.ψ.norm_coe_le_norm z)
  have ha := R.positiveA (δ := δ) (by rw [a₀]; exact hi) ca cb ra eqn rangeC
  have hb := R.positiveB b₀ ca cb rb eqn rangeC
  have ua := R.upperA (zero_le_one.trans hJ) h₀ ca ra eqn rangeC
    (fun s hs => hb s ⟨hs.1.le,hs.2.le⟩)
  have ub := R.upperB hJ b₀ cb rb eqn rangeC ua
  have hu := ht.2.trans hU
  have hv := ht.1.trans hu
  have bound (v : C(Ω,ℝ)) (hp : ∀ z, 0 ≤ 1+δ*v z)
      (hq : ∀ z, 1+δ*v z ≤ 1+δ*‖V.ψ‖+t) :
      ‖1+δ • v‖ ≤ 1+δ*‖V.ψ‖+T := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro z
    change ‖1+δ*v z‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (hp z)]
    exact (hq z).trans (by linarith)
  exact ⟨bound _ (ha t ht) (ua t ht),bound _ (hb t ht) (ub t ht)⟩

end PlacementProofs.HeatFlow
end
