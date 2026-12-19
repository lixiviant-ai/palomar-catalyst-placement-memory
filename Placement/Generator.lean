module
public import Placement.Markov

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]
namespace HeatFlow
variable {V : System Ω} (R : HeatFlow V)

private theorem joint_limit {α : Type*} {l : Filter α} {x : α → ℝ} {y : α → C(Ω,ℝ)}
    {u : ℝ} {v : C(Ω,ℝ)} (hu : 0 ≤ u) (hx : Tendsto x l (𝓝 u))
    (hy : Tendsto y l (𝓝 v)) (h : ∀ᶠ a in l, 0 ≤ x a) :
    Tendsto (fun a => R.act (x a) (y a)) l (𝓝 (R.act u v)) := by
  have ht : Tendsto (fun a => (x a,y a)) l (𝓝[Ici 0 ×ˢ univ] (u,v)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx.prodMk_nhds hy,h.mono fun _ ha => ⟨ha,trivial⟩⟩
  exact (R.joint (u,v) ⟨hu,trivial⟩).tendsto.comp ht

/-- The difference at two positive times is obtained by transporting the
difference at zero through the shorter of the two times. -/
theorem act_deriv {v : C(Ω,ℝ)} (h : R.regular v) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t => R.act t v) (R.act u (V.L v)) u := by
  have hd : Tendsto (fun t => |t-u|) (𝓝[≠] u) (𝓝[Ici 0 \ {0}] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hc : Continuous (fun t : ℝ => |t-u|) := by fun_prop
      simpa using (hc.continuousWithinAt (x := u) (s := {u}ᶜ)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ⟨abs_nonneg _,abs_ne_zero.mpr (sub_ne_zero.mpr ht)⟩
  have hx : Tendsto (fun t => min t u) (𝓝[≠] u) (𝓝 u) := by
    have hc : Continuous (fun t : ℝ => min t u) := by fun_prop
    simpa using (hc.continuousWithinAt (x := u) (s := {u}ᶜ)).tendsto
  have hp : ∀ᶠ t in 𝓝[≠] u, 0 < t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu)
  have he := R.joint_limit hu.le hx ((hasDerivWithinAt_iff_tendsto_slope.mp h).comp hd)
    (hp.mono fun t ht => le_min ht.le hu.le)
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply he.congr'
  filter_upwards [hp] with t ht
  simp only [Function.comp_def,slope_def_module,sub_zero,R.zero,map_smul,map_sub]
  rcases le_total t u with hlu | hul
  · rw [min_eq_left hlu,abs_of_nonpos (sub_nonpos.mpr hlu),neg_sub,
      ← R.evolution (u-t) (sub_nonneg.mpr hlu) t ht.le,add_sub_cancel,
      ← neg_sub t u,inv_neg,neg_smul,← smul_neg,neg_sub]
  · rw [min_eq_right hul,abs_of_nonneg (sub_nonneg.mpr hul),
      ← R.evolution (t-u) (sub_nonneg.mpr hul) u hu.le,add_sub_cancel]

end HeatFlow
end PlacementProofs
end
