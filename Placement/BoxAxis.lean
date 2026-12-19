module
public import Placement.IntervalTrial
public import Placement.ProductBasis

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.IntervalBasis

def axisFactor (i : ℕ) : ℝ := if i = 0 then 1 else √2

theorem axisFactor_pos (i : ℕ) : 0 < axisFactor i := by
  unfold axisFactor
  split <;> positivity

theorem axis_moment (i j : ℕ) :
    moment μ (axisFactor i • mode i) (axisFactor j • mode j) =
      (axisFactor i * axisFactor j) * moment μ (mode i) (mode j) := by
  simp only [moment,LinearMap.coe_mk,AddHom.coe_mk,ContinuousMap.smul_apply,
    smul_eq_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

/-- Cosine basis on one side of the box, normalized for probability volume. -/
def axis : ProductBasis.Basis μ ℕ where
  mode i := axisFactor i • mode i
  rate i := (i:ℝ)^2
  base := 0
  constant := by simp [axisFactor]
  zero := by norm_num
  gap i hi := by
    have ht : 1 ≤ (i:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
    exact one_le_pow₀ ht
  orthogonal i j hij := by rw [axis_moment,orthogonal hij,mul_zero]
  unit i := by
    rw [axis_moment]
    by_cases hi : i = 0
    · subst i
      simp [axisFactor,moment_one]
    · rw [axisFactor,ite_eq_right hi,mul_self_sqrt (by norm_num),square hi]
      norm_num
  dense := by
    apply dense.mono
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    let M := Submodule.span ℝ (range (fun j => axisFactor j • mode j))
    have hm : axisFactor i • mode i ∈ M := Submodule.subset_span ⟨i,rfl⟩
    have he := M.smul_mem (axisFactor i)⁻¹ hm
    rwa [inv_smul_smul₀ (axisFactor_pos i).ne'] at he

theorem axis_rate (i : ℕ) : axis.rate i = (i:ℝ)^2 := rfl

theorem axis_one : axis.mode 1 = ψ := rfl

theorem axis_action (t : ℝ) (ht : 0 < t) (i : ℕ) :
    KernelOperator.continuousOp μ (series t) (axis.mode i) =
      exp (-axis.rate i*t) • axis.mode i := by
  have h := modes ht.le i
  rw [S,ite_eq_left ht] at h
  change KernelOperator.continuousOp μ (series t) (axisFactor i • mode i) =
    exp (-((i:ℝ)^2)*t) • axisFactor i • mode i
  rw [map_smul,h,smul_comm]

end PlacementProofs.IntervalBasis
end
