module
public import Placement.Model
public import Placement.Activation
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem field_integrable (v : C(Ω, ℝ)) : Integrable v μ := by
  exact (integrable_const ‖v‖).mono' v.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => v.norm_coe_le_norm x)

/-- Projection on a continuous test function, including the constant test. -/
def moment (ψ : C(Ω, ℝ)) : C(Ω, ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∫ x, v x * ψ x ∂μ
  map_add' u v := by
    simp only [ContinuousMap.add_apply,add_mul]
    exact integral_add (field_integrable μ (u*ψ)) (field_integrable μ (v*ψ))
  map_smul' r v := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
      integral_const_mul]

theorem moment_one : moment μ 1 1 = 1 := by
  simp [moment]

theorem moment_bound (ψ v : C(Ω, ℝ)) : |moment μ ψ v| ≤ ‖ψ‖ * ‖v‖ := by
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have ht : ∀ x, ‖v x * ψ x‖ ≤ ‖ψ‖ * ‖v‖ := by
    intro x
    rw [mul_comm,norm_mul]
    exact mul_le_mul (ψ.norm_coe_le_norm x) (v.norm_coe_le_norm x)
      (norm_nonneg _) (norm_nonneg _)
  have h := integral_mono (μ := μ) (field_integrable μ (v*ψ)).norm
    (integrable_const (‖ψ‖ * ‖v‖)) ht
  simpa using h

def testCLM (ψ : C(Ω, ℝ)) : C(Ω, ℝ) →L[ℝ] ℝ :=
  (moment μ ψ).mkContinuous ‖ψ‖ (fun v => by
    rw [Real.norm_eq_abs]
    exact moment_bound μ ψ v)

theorem test_deriv {v : ℝ → C(Ω, ℝ)} {w : C(Ω, ℝ)} {t : ℝ}
    (ψ : C(Ω, ℝ)) (h : HasDerivAt v w t) :
    HasDerivAt (fun u => moment μ ψ (v u)) (moment μ ψ w) t :=
  (testCLM μ ψ).hasFDerivAt.comp_hasDerivAt t h

/-- Local diffusion-reaction equations before testing, with L the
Neumann Laplacian normalized by the first positive eigenvalue. -/
structure Dynamics (L : C(Ω, ℝ) → C(Ω, ℝ)) (x y k ν δ t : ℝ)
    (a b c : ℝ → C(Ω, ℝ)) : Prop where
  first : HasDerivAt a (x • L (a t) + c t * sourceA δ (a t) (b t)) t
  second : HasDerivAt b (y • L (b t) + c t * sourceB δ (a t) (b t)) t
  third : HasDerivAt c (k • L (c t) + ν • (c t - (c t)^2)) t

theorem tested_equations {L : C(Ω, ℝ) → C(Ω, ℝ)} {x y k ν δ t ev : ℝ}
    {a b c : ℝ → C(Ω, ℝ)} {ψ : C(Ω, ℝ)}
    (h : Dynamics L x y k ν δ t a b c)
    (ha : moment μ ψ (L (a t)) = -ev * moment μ ψ (a t))
    (hb : moment μ ψ (L (b t)) = -ev * moment μ ψ (b t))
    (hc : moment μ ψ (L (c t)) = -ev * moment μ ψ (c t)) :
    TestedAt (moment μ ψ) ev x y k ν δ (a t) (b t) (c t)
      (deriv a t) (deriv b t) (deriv c t) := by
  rw [h.first.deriv,h.second.deriv,h.third.deriv]
  constructor <;> simp only [map_add,map_smul,ha,hb,hc,smul_eq_mul] <;> ring

/-- The trace c(0) need not be continuous in space. Only the two scalar
moments need continuous traces. The field c is used at positive times. -/
theorem project_catalyst {L : C(Ω, ℝ) → C(Ω, ℝ)} {x y k ν δ T D P B a₀ : ℝ} {n : ℕ}
    {a b c : ℝ → C(Ω, ℝ)} {ψ : C(Ω, ℝ)} {m z : ℝ → ℝ}
    (hψ : moment μ ψ 1 = 0) (hp : ‖ψ‖ ≤ P)
    (h : ∀ r ∈ Ioo 0 T, Dynamics L x y k ν δ r a b c)
    (hgreen : ∀ r ∈ Ioo 0 T, moment μ 1 (L (c r)) = 0 ∧
      moment μ ψ (L (c r)) = -moment μ ψ (c r))
    (hc : ContinuousOn m (Icc 0 T)) (hz : ContinuousOn z (Icc 0 T))
    (hm : ∀ r ∈ Ioo 0 T, m r = moment μ 1 (c r))
    (hz' : ∀ r ∈ Ioo 0 T, z r = moment μ ψ (c r))
    (h0 : m 0 = exp (-ν*T)) (h1 : z 0 = exp (-ν*T)*a₀)
    (hn : ∀ r ∈ Ioo 0 T, ∀ u, 0 ≤ c r u)
    (hu : ∀ r ∈ Ioo 0 T, ‖c r - m r • (1 : C(Ω, ℝ))‖ ≤ D * heatDecay n B ν T k r)
    (hl : ∀ r ∈ Ioo 0 T, ∫ u, |c r u - m r| ∂μ ≤ D * exp (ν*(r-T)) * exp (-(k*r))) :
    CatalystTests μ n B ν D P T k a₀ m z (fun r u => c r u - m r) ψ := by
  refine ⟨hc,hz,?_,h0,h1,?_,?_,ψ.continuous.aestronglyMeasurable,?_,?_,?_,hl⟩
  · intro r hr
    rw [hm r hr]
    simp only [moment,LinearMap.coe_mk,AddHom.coe_mk,ContinuousMap.one_apply,mul_one]
    exact integral_nonneg (hn r hr)
  · intro r hr
    have ht := test_deriv μ 1 (h r hr).third
    have eq : (fun t => moment μ 1 (c t)) =ᶠ[𝓝 r] m := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht'
      exact (hm t ht').symm
    have hh := ht.congr_of_eventuallyEq eq.symm
    rw [map_add,map_smul,map_smul,(hgreen r hr).1,smul_eq_mul,smul_eq_mul,mul_zero,zero_add] at hh
    have he : (c r - m r • (1 : C(Ω, ℝ)))^2 =
        (c r)^2 - m r • c r - m r • c r + m r • (m r • (1:C(Ω,ℝ))) := by
      simp only [Algebra.smul_def]
      ring
    have hv : (∫ u, (c r u - m r)^2 ∂μ) =
        moment μ 1 ((c r - m r • (1:C(Ω,ℝ)))^2) := by simp [moment]
    rw [hv,he,map_add,map_sub,map_sub,map_smul,map_smul,map_smul,moment_one,← hm r hr]
    rw [map_sub,← hm r hr] at hh
    convert hh using 1
    simp only [smul_eq_mul]
    ring
  · intro r hr
    have ht := test_deriv μ ψ (h r hr).third
    have eq : (fun t => moment μ ψ (c t)) =ᶠ[𝓝 r] z := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht'
      exact (hz' t ht').symm
    have hh := ht.congr_of_eventuallyEq eq.symm
    rw [map_add,map_smul,map_smul,(hgreen r hr).2,smul_eq_mul,smul_eq_mul,map_sub,← hz' r hr] at hh
    have he : (c r - m r • (1 : C(Ω, ℝ)))^2 =
        (c r)^2 - m r • c r - m r • c r + m r • (m r • (1:C(Ω,ℝ))) := by
      simp only [Algebra.smul_def]
      ring
    have hv : (∫ u, (c r u - m r)^2 * ψ u ∂μ) =
        moment μ ψ ((c r - m r • (1:C(Ω,ℝ)))^2) := by simp [moment]
    rw [hv,he,map_add,map_sub,map_sub,map_smul,map_smul,map_smul,hψ,← hz' r hr]
    convert hh using 1
    simp only [smul_eq_mul]
    ring
  · exact Eventually.of_forall fun u => (Real.norm_eq_abs _ ▸ ψ.norm_coe_le_norm u : |ψ u| ≤ ‖ψ‖).trans hp
  · intro r _
    exact (field_integrable μ (c r)).sub (integrable_const (m r))
  · intro r hr
    apply Eventually.of_forall
    intro u
    simpa using ((c r - m r • (1:C(Ω,ℝ))).norm_coe_le_norm u).trans (hu r hr)

end PlacementProofs


