module
public import Placement.IntervalFlow
public import Placement.CosineHeat
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.IntervalBasis

structure Extension (S : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ))
    (P : ℝ → (Ω →₁[μ] ℝ) →L[ℝ] C(Ω,ℝ)) : Prop where
  spectral : Spectral S
  agrees : ∀ t > 0, ∀ v : C(Ω,ℝ), P t (ContinuousMap.toLp 1 μ ℝ v) = S t v
  representation : ∀ t > 0, ∀ f : Ω → ℝ, ∀ hf : Integrable f μ, ∀ x : Ω,
    P t (hf.toL1 f) x = ∫ y, f y * CosineHeat.kernel t x y ∂μ

theorem dense_lp : DenseRange (ContinuousMap.toLp 1 μ ℝ : C(Ω,ℝ) →L[ℝ] (Ω →₁[μ] ℝ)) :=
  ContinuousMap.toLp_denseRange ℝ μ ℝ (by simp : (1:ENNReal) ≠ ⊤)

namespace Extension
variable {S : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)} {P : ℝ → (Ω →₁[μ] ℝ) →L[ℝ] C(Ω,ℝ)}
  (h : Extension S P)
include h

theorem restart : ∀ u > 0, ∀ t ≥ 0, ∀ v, P (t+u) v = S t (P u v) := by
  intro u hu t ht v
  refine dense_lp.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro f
  rw [h.agrees _ (add_pos_of_nonneg_of_pos ht hu),h.agrees u hu,h.spectral.evolution u hu.le t ht]

theorem preserves : ∀ t > 0, ∀ f : Ω → ℝ, ∀ hf : Integrable f μ,
    (∫ z, P t (hf.toL1 f) z ∂μ) = ∫ z, f z ∂μ := by
  intro t ht f hf
  have mass (v : Ω →₁[μ] ℝ) :
      testCLM μ 1 (P t v) = L1.integralCLM v := by
    refine dense_lp.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro g
    rw [h.agrees t ht,← L1.integral_eq]
    change moment μ 1 (S t g) = L1.integral ((field_integrable μ g).toL1 g)
    rw [← MeasureTheory.integral_eq g (field_integrable μ g)]
    simpa [moment] using h.spectral.mass t ht.le g
  rw [MeasureTheory.integral_eq f hf,L1.integral_eq,← mass]
  change _ = moment μ 1 _
  simp [moment]

theorem smoothing : ∀ t > 0, ∀ f : Ω → ℝ, ∀ hf : Integrable f μ,
    (∀ᵐ z ∂μ, 0 ≤ f z) → (∫ z, f z ∂μ) = 1 →
    ∀ x : Ω, P t (hf.toL1 f) x ≤ 2*(1+t^(-(1:ℝ)/2)) := by
  intro t ht f hf hp hm x
  rw [h.representation _ ht _ hf]
  refine (integral_mono_of_nonneg ?_ (hf.mul_const (2*(1+t^(-(1:ℝ)/2)))) ?_).trans ?_
  · filter_upwards [hp] with y hy
    exact mul_nonneg hy (CosineHeat.positive ht _ _).le
  · filter_upwards [hp] with y hy
    exact mul_le_mul_of_nonneg_left (CosineHeat.upper ht _ _) hy
  rw [integral_mul_const,hm,one_mul]

end Extension
end PlacementProofs.IntervalBasis
end
