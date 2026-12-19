module
public import Placement.Sharp

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

/-- The heat operator at unit rate, on continuous fields. The generator
is used only on states for which the right derivative exists. -/
structure HeatFlow (V : System Ω) where
  act : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)
  full : ∀ t v, V.S t v = act t v
  reduced : ∀ t v, V.P t v = act t (removeMean V.μ v)
  zero : ∀ v, act 0 v = v
  evolution : ∀ u ≥ 0, ∀ t ≥ 0, ∀ v, act (t+u) v = act t (act u v)
  joint : ContinuousOn (fun p : ℝ × C(Ω,ℝ) => act p.1 p.2) (Ici 0 ×ˢ univ)
  positive : ∀ t ≥ 0, ∀ v, (∀ x, 0 ≤ v x) → ∀ x, 0 ≤ act t v x
  constants : ∀ t ≥ 0, act t 1 = 1
  mass : ∀ t ≥ 0, ∀ v, average V.μ (act t v) = average V.μ v
  symmetric : ∀ t ≥ 0, ∀ u v, moment V.μ u (act t v) = moment V.μ (act t u) v
  first : ∀ t ≥ 0, act t V.ψ = exp (-t) • V.ψ
  gap : ∀ t ≥ 0, ∀ v, average V.μ v = 0 → ‖act t v‖ ≤ V.M/2 * exp (-t) * ‖v‖

namespace HeatFlow
variable {V : System Ω} (R : HeatFlow V)

theorem order {s : ℝ} (hs : 0 ≤ s) {u v : C(Ω,ℝ)} (h : ∀ z, u z ≤ v z) (z : Ω) :
    R.act s u z ≤ R.act s v z := by
  have he := R.positive s hs (v-u) (fun z => sub_nonneg.mpr (h z)) z
  rwa [map_sub,ContinuousMap.sub_apply,sub_nonneg] at he

theorem abs_bound {s : ℝ} (hs : 0 ≤ s) (v : C(Ω,ℝ)) (z : Ω) :
    |R.act s v z| ≤ R.act s (|v|) z := by
  have ht := R.order hs (u := -v) (v := |v|) (fun x => neg_le_abs _) z
  rw [map_neg,ContinuousMap.neg_apply,neg_le] at ht
  exact abs_le.mpr ⟨ht,R.order hs (fun _ => le_abs_self _) z⟩

theorem l1 {s : ℝ} (hs : 0 ≤ s) (v : C(Ω,ℝ)) :
    massNorm V.μ (R.act s v) ≤ massNorm V.μ v := by
  have h := integral_mono (field_integrable V.μ (R.act s v)).abs
    (field_integrable V.μ (R.act s |v|)) (R.abs_bound hs v)
  rw [← average_eq,R.mass s hs,average_eq] at h
  exact h

theorem contraction {s : ℝ} (hs : 0 ≤ s) (v : C(Ω,ℝ)) : ‖R.act s v‖ ≤ ‖v‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro z
  have hv : ∀ x, (|v| : C(Ω,ℝ)) x ≤ (‖v‖ • (1:C(Ω,ℝ))) x := by
    intro x
    simpa using! v.norm_coe_le_norm x
  rw [Real.norm_eq_abs]
  have he := (R.abs_bound hs v z).trans (R.order hs hv z)
  simpa only [map_smul,R.constants s hs,ContinuousMap.smul_apply,ContinuousMap.one_apply,
    smul_eq_mul,mul_one] using he

include R in
theorem dual {s : ℝ} (hs : 0 ≤ s) (v : C(Ω,ℝ)) :
    moment V.μ V.ψ (V.S s v) = exp (-s)*moment V.μ V.ψ v := by
  rw [R.full,R.symmetric s hs,R.first s hs]
  simp only [moment,LinearMap.coe_mk,AddHom.coe_mk,ContinuousMap.smul_apply,smul_eq_mul,
    mul_left_comm (v _) (exp (-s)), integral_const_mul]

theorem commute {s : ℝ} (hs : 0 ≤ s) (v : C(Ω,ℝ)) :
    removeMean V.μ (R.act s v) = R.act s (removeMean V.μ v) := by
  change R.act s v - average V.μ (R.act s v) • (1:C(Ω,ℝ)) =
    R.act s (v-average V.μ v • (1:C(Ω,ℝ)))
  rw [R.mass s hs,map_sub,map_smul,R.constants s hs]

include R in
theorem gap_full {s : ℝ} (hs : 0 ≤ s) (v : C(Ω,ℝ)) :
    ‖V.P s v‖ ≤ V.M * exp (-s) * ‖v‖ := by
  have hz : average V.μ (removeMean V.μ v) = 0 := by
    change moment V.μ 1 (v - moment V.μ 1 v • (1:C(Ω,ℝ))) = 0
    rw [map_sub,map_smul,moment_one,smul_eq_mul,mul_one,sub_self]
  rw [R.reduced]
  apply (R.gap s hs _ hz).trans
  have hg := V.gap
  exact (mul_le_mul_of_nonneg_left (removeMean_bound V.μ v) (by positivity)).trans_eq (by ring)


def regular (u : C(Ω,ℝ)) :=
  HasDerivWithinAt (fun t => R.act t u) (V.L u) (Ici 0) 0

theorem green {u : C(Ω,ℝ)} (h : R.regular u) :
    moment V.μ 1 (V.L u) = 0 ∧ moment V.μ V.ψ (V.L u) = -moment V.μ V.ψ u := by
  have hd (ζ : C(Ω,ℝ)) : HasDerivWithinAt (fun t => moment V.μ ζ (R.act t u))
      (moment V.μ ζ (V.L u)) (Ici 0) 0 :=
    (testCLM V.μ ζ).hasFDerivAt.comp_hasDerivWithinAt 0 h
  constructor
  · have hc : HasDerivWithinAt (fun t => moment V.μ 1 (R.act t u)) 0 (Ici 0) 0 :=
      (hasDerivAt_const (0:ℝ) (average V.μ u)).hasDerivWithinAt.congr
        (fun t ht => R.mass t ht u) (R.mass _ le_rfl u)
    exact ((hd 1).derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans (hc.derivWithin (uniqueDiffWithinAt_Ici _))
  · have he : HasDerivAt (fun t => exp (-t)*moment V.μ V.ψ u)
        (-moment V.μ V.ψ u) 0 := by
      simpa using! ((hasDerivAt_id' (0:ℝ)).neg.exp.mul_const (moment V.μ V.ψ u))
    have eq : ∀ t ∈ Ici (0:ℝ), moment V.μ V.ψ (R.act t u) =
        exp (-t)*moment V.μ V.ψ u := by
      intro t ht
      rw [← R.full,R.dual ht]
    exact ((hd V.ψ).derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans ((he.hasDerivWithinAt.congr eq (eq 0 le_rfl)).derivWithin (uniqueDiffWithinAt_Ici _))

theorem tangent {x T : ℝ} {f : ℝ → C(Ω,ℝ)} (hx : 0 ≤ x)
    (hf : ∀ t ∈ Ioo 0 T, R.regular (f t)) : TangentHeat V.μ V.L x T f := by
  refine ⟨⟨fun h => (R.act (x*h)).toLinearMap,?_,?_,?_,?_⟩⟩
  · intro v
    change R.act (x*0) v = v
    rw [mul_zero,R.zero]
  · exact fun h hh v => R.l1 (mul_nonneg hx hh) v
  · intro v
    have hh : Tendsto (fun h => (x*h,v)) (𝓝[>] (0:ℝ)) (𝓝[Ici 0 ×ˢ univ] (0,v)) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have hh : Continuous (fun h : ℝ => (x*h,v)) := by fun_prop
        simpa using hh.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
      · filter_upwards [self_mem_nhdsWithin] with h hp
        exact ⟨mul_nonneg hx (le_of_lt hp),trivial⟩
    have hlim := (R.joint (0,v) ⟨le_rfl,trivial⟩).tendsto.comp hh
    simpa only [Function.comp_def,R.zero] using! hlim
  · intro t ht
    have h1 : HasDerivWithinAt (fun h => R.act h (f t)) (V.L (f t))
        (Ici 0) (x*0) := by rw [mul_zero]; exact hf t ht
    have h2 : HasDerivAt (fun h : ℝ => x*h) x 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).const_mul x
    exact h1.scomp 0 h2.hasDerivWithinAt (fun _ he => mul_nonneg hx he)

end HeatFlow
end PlacementProofs


