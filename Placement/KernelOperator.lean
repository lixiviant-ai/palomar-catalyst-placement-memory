module
public import Placement.Rough
public import Placement.Defs

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

namespace KernelOperator
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
abbrev Kernel (Ω : Type*) [TopologicalSpace Ω] := C(Ω,C(Ω,ℝ))

theorem prod_int (f : Ω →₁[μ] ℝ) (u : C(Ω,ℝ)) :
    Integrable (fun y => f y * u y) μ :=
  (L1.integrable_coeFn f).mul_bdd (field_integrable μ u).aestronglyMeasurable
    (Eventually.of_forall fun z => u.norm_coe_le_norm z)

omit [BorelSpace Ω] [IsProbabilityMeasure μ] in
theorem bound (f : Ω →₁[μ] ℝ) (u : C(Ω,ℝ)) :
    ‖∫ y, f y * u y ∂μ‖ ≤ ‖f‖ * ‖u‖ := by
  rw [L1.norm_eq_integral_norm,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((L1.integrable_coeFn f).norm.mul_const _)
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm y) (norm_nonneg _)

def weigh (f : Ω →₁[μ] ℝ) : C(Ω,ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u => ∫ y, f y * u y ∂μ
      map_add' := fun u v => by
        simp only [ContinuousMap.add_apply,mul_add]
        rw [integral_add (prod_int μ f u) (prod_int μ f v)]
      map_smul' := fun r u => by
        simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_left_comm (f _) r,
          integral_const_mul,RingHom.id_apply] } ‖f‖ (bound μ f)

def applyK (k : Kernel Ω) : (Ω →₁[μ] ℝ) →L[ℝ] C(Ω,ℝ) := by
  let A : (Ω →₁[μ] ℝ) →ₗ[ℝ] C(Ω,ℝ) :=
    { toFun := fun f => ⟨fun x => weigh μ f (k x), (weigh μ f).continuous.comp k.continuous⟩
      map_add' := by
        intro f g
        ext x
        change (∫ y, (f+g) y * k x y ∂μ) =
          (∫ y, f y*k x y ∂μ) + ∫ y, g y*k x y ∂μ
        rw [← integral_add (prod_int μ f (k x)) (prod_int μ g (k x))]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f g] with y hy
        rw [hy,Pi.add_apply,add_mul]
      map_smul' := by
        intro r f
        ext x
        change (∫ y, (r • f) y * k x y ∂μ) = r * ∫ y, f y*k x y ∂μ
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul r f] with y hy
        rw [hy,Pi.smul_apply,smul_eq_mul,mul_assoc] }
  apply A.mkContinuous ‖k‖
  intro f
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  rw [mul_comm]
  exact (bound μ f (k x)).trans (mul_le_mul_of_nonneg_left (k.norm_coe_le_norm x) (norm_nonneg _))

theorem eval (k : Kernel Ω) {f : Ω → ℝ} (hf : Integrable f μ) (x : Ω) :
    applyK μ k (hf.toL1 f) x = ∫ y, f y*k x y ∂μ := by
  change (∫ y, hf.toL1 f y * k x y ∂μ) = _
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toL1] with y hy
  rw [hy]

def op : Kernel Ω →L[ℝ] (Ω →₁[μ] ℝ) →L[ℝ] C(Ω,ℝ) := by
  let A : Kernel Ω →ₗ[ℝ] (Ω →₁[μ] ℝ) →L[ℝ] C(Ω,ℝ) :=
    { toFun := applyK μ
      map_add' := by
        intro k l
        ext f x
        exact map_add (weigh μ f) (k x) (l x)
      map_smul' := by
        intro r k
        ext f x
        exact map_smul (weigh μ f) r (k x) }
  refine ⟨A,AddMonoidHomClass.continuous_of_bound A 1 ?_⟩
  intro k
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  rw [mul_comm]
  exact (bound μ f (k x)).trans (mul_le_mul_of_nonneg_left (k.norm_coe_le_norm x) (norm_nonneg _))

def continuousOp : Kernel Ω →L[ℝ] C(Ω,ℝ) →L[ℝ] C(Ω,ℝ) :=
  (ContinuousLinearMap.compL ℝ _ _ _).flip (ContinuousMap.toLp 1 μ ℝ) |>.comp (op μ)

theorem continuous_eval (k : Kernel Ω) (v : C(Ω,ℝ)) (x : Ω) :
    continuousOp μ k v x = ∫ y, v y * k x y ∂μ := eval μ k (field_integrable μ v) x

end KernelOperator
end PlacementProofs
