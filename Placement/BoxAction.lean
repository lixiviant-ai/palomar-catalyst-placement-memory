module
public import Placement.ProductBasis
public import Placement.KernelOperator

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
open KernelOperator ProductBasis

variable {X Y ι κ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [CompactSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]


/-- Diagonal action on a basis, at strictly positive times. -/
def Acts (A : Basis μ ι) (K : ℝ → Kernel X) : Prop :=
  ∀ t > 0, ∀ i, continuousOp μ (K t) (A.mode i) = exp (-A.rate i*t) • A.mode i

theorem Acts.product [BorelSpace (X × Y)] [T2Space X] [T2Space Y]
    {A : Basis μ ι} {B : Basis ν κ} {K : ℝ → Kernel X} {L : ℝ → Kernel Y}
    (h : Acts A K) (g : Acts B L) {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    {J : ℝ → Kernel (X × Y)} (hj : ∀ t z w, J t z w = K (α*t) z.1 w.1 * L (β*t) z.2 w.2) :
    Acts (A.prod B hα hβ) J := by
  intro t ht i
  have hk := h (α*t) (mul_pos (zero_lt_one.trans_le hα) ht) i.1
  have hl := g (β*t) (mul_pos (zero_lt_one.trans_le hβ) ht) i.2
  ext z
  rw [KernelOperator.continuous_eval]
  change (∫ w, tensor (A.mode i.1) (B.mode i.2) w * J t z w ∂μ.prod ν) =
    exp (-(α*A.rate i.1+β*B.rate i.2)*t)*tensor (A.mode i.1) (B.mode i.2) z
  calc
    _ = (continuousOp μ (K (α*t)) (A.mode i.1) z.1) *
        (continuousOp ν (L (β*t)) (B.mode i.2) z.2) := by
      rw [KernelOperator.continuous_eval,KernelOperator.continuous_eval,← integral_prod_mul]
      apply integral_congr_ae
      filter_upwards with w
      simp only [tensor_apply,hj]
      ring
    _ = _ := by
      rw [hk,hl,ContinuousMap.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,smul_eq_mul,
        tensor_apply,show -(α*A.rate i.1+β*B.rate i.2)*t =
          -A.rate i.1*(α*t) + -B.rate i.2*(β*t) by ring,exp_add]
      ring

def heatOperator (μ : Measure X) [IsProbabilityMeasure μ] (K : ℝ → Kernel X)
    (t : ℝ) : C(X,ℝ) →L[ℝ] C(X,ℝ) :=
  if 0 < t then continuousOp μ (K t) else ContinuousLinearMap.id ℝ _

theorem operator_pos {K : ℝ → Kernel X} (h : ∀ t > 0, ∀ z w, 0 < K t z w)
    (t : ℝ) (ht : 0 ≤ t) (v : C(X,ℝ)) (hv : ∀ x, 0 ≤ v x) (x : X) :
    0 ≤ heatOperator μ K t v x := by
  rcases ht.eq_or_lt with he|he
  · subst t
    simpa [heatOperator] using hv x
  rw [heatOperator,ite_eq_left he,KernelOperator.continuous_eval]
  exact integral_nonneg (fun y => mul_nonneg (hv y) (h t he x y).le)

theorem operator_contract {K : ℝ → Kernel X}
    (h : ∀ t > 0, ∀ z w, 0 < K t z w)
    (hm : ∀ t > 0, ∀ z, (∫ w, K t z w ∂μ) = 1)
    (t : ℝ) (ht : 0 ≤ t) (v : C(X,ℝ)) : ‖heatOperator μ K t v‖ ≤ ‖v‖ := by
  rcases ht.eq_or_lt with he|he
  · subst t
    simp [heatOperator]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro z
  rw [heatOperator,ite_eq_left he,KernelOperator.continuous_eval]
  apply le_trans (norm_integral_le_of_norm_le ((field_integrable μ (K t z)).const_mul ‖v‖) ?_)
  · rw [integral_const_mul,hm _ he,mul_one]
  filter_upwards with w
  rw [norm_mul,Real.norm_eq_abs (K t z w),abs_of_pos (h t he z w)]
  exact mul_le_mul_of_nonneg_right (v.norm_coe_le_norm w) (h t he z w).le

end PlacementProofs
