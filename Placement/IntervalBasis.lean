module
public import Placement.Projection
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.IntervalBasis

abbrev Ω := unitInterval
abbrev μ := (volume : Measure Ω)

theorem probability : IsProbabilityMeasure μ := inferInstance
theorem regular : μ.WeaklyRegular := inferInstance

instance support : Measure.IsOpenPosMeasure μ where
  open_pos s hs hn := by
    obtain ⟨U,hU,rfl⟩ := isOpen_induced_iff.mp hs
    obtain ⟨x,hx⟩ := hn
    have he : (x : ℝ) ∈ closure (Ioo (0:ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact x.property
    have h := mem_closure_iff.mp he U hU hx
    rw [μ,unitInterval.volume_apply]
    apply ne_of_gt
    refine ((hU.inter isOpen_Ioo).measure_pos volume h).trans_le (measure_mono ?_)
    exact fun y hy => ⟨⟨y,hy.2.1.le,hy.2.2.le⟩,hy.1,rfl⟩

def mode (n : ℕ) : C(Ω,ℝ) :=
  ⟨fun x => cos ((n:ℝ)*π*x.val),by fun_prop⟩

def ψ : C(Ω,ℝ) := (√2 : ℝ) • mode 1

theorem mode_apply (n : ℕ) (x : Ω) : mode n x = cos ((n:ℝ)*π*x.val) := rfl

@[simp] theorem mode_zero : mode 0 = 1 := by
  ext x
  simp [mode_apply]

theorem mode_norm (n : ℕ) : ‖mode n‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro x
  rw [Real.norm_eq_abs]
  exact abs_cos_le_one _

theorem mode_integral {n : ℕ} (hn : n ≠ 0) : ∫ x, mode n x ∂μ = 0 := by
  have hp : (n:ℝ)*π ≠ 0 := by positivity
  change (∫ x : unitInterval, cos ((n:ℝ)*π*(x:ℝ))) = 0
  rw [integral_subtype measurableSet_Icc (fun x => cos ((n:ℝ)*π*x)),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left cos hp,integral_cos,mul_one,mul_zero,
    Real.sin_nat_mul_pi,Real.sin_zero,sub_zero,smul_zero]

theorem product_of_le {n m : ℕ} (h : n ≤ m) :
    mode m * mode n = (1/2:ℝ) • (mode (m+n)+mode (m-n)) := by
  ext x
  simp only [ContinuousMap.mul_apply,ContinuousMap.smul_apply,ContinuousMap.add_apply,
    smul_eq_mul,mode_apply,Nat.cast_add,Nat.cast_sub h,add_mul,sub_mul,cos_add,cos_sub]
  ring

theorem orthogonal {n m : ℕ} (h : n ≠ m) : moment μ (mode n) (mode m) = 0 := by
  have aux {i j : ℕ} (hij : i < j) : moment μ (mode i) (mode j) = 0 := by
    have he : moment μ (mode i) (mode j) = moment μ 1 (mode j * mode i) := by
      simp [moment]
    have hz (l : ℕ) (hl : l ≠ 0) : moment μ 1 (mode l) = 0 := by
      simpa [moment] using mode_integral hl
    rw [he,product_of_le hij.le,map_smul,map_add,hz _ (by omega),hz _ (by omega),
      add_zero,smul_zero]
  rcases h.lt_or_gt with h'|h'
  · exact aux h'
  simpa [moment,mul_comm] using aux h'

theorem square {n : ℕ} (hn : n ≠ 0) : moment μ (mode n) (mode n) = 1/2 := by
  have he : moment μ (mode n) (mode n) = moment μ 1 (mode n * mode n) := by simp [moment]
  have hz : moment μ 1 (mode (n+n)) = 0 := by
    simpa [moment] using mode_integral (n := n+n) (by omega)
  rw [he,product_of_le le_rfl,map_smul,map_add,hz,Nat.sub_self,mode_zero,moment_one,
    zero_add,smul_eq_mul,mul_one]

theorem centered : moment μ ψ 1 = 0 := by
  simpa [ψ,moment,integral_const_mul] using
    congrArg (fun t => √2*t) (mode_integral (n := 1) one_ne_zero)

theorem unit : moment μ ψ ψ = 1 := by
  have he : moment μ ψ ψ = (√2*√2) * moment μ (mode 1) (mode 1) := by
    simp only [ψ,moment,LinearMap.coe_mk,AddHom.coe_mk,ContinuousMap.smul_apply,
      smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [he,Real.mul_self_sqrt (by norm_num),square one_ne_zero]
  norm_num

def polys := Submodule.span ℝ (range mode)

theorem mode_mem (n : ℕ) : mode n ∈ polys := Submodule.subset_span ⟨n,rfl⟩

theorem product_mem {f g : C(Ω,ℝ)} (hf : f ∈ polys) (hg : g ∈ polys) :
    f*g ∈ polys := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => x*y ∈ polys)
    ?_ (by simp) (by simp) ?_ ?_ ?_ ?_ hf hg
  · rintro _ _ ⟨m,rfl⟩ ⟨n,rfl⟩
    rcases le_total n m with h|h
    · rw [product_of_le h]
      exact polys.smul_mem _ (polys.add_mem (mode_mem _) (mode_mem _))
    rw [mul_comm,product_of_le h]
    exact polys.smul_mem _ (polys.add_mem (mode_mem _) (mode_mem _))
  · exact fun x y z _ _ _ a b => by simpa [add_mul] using polys.add_mem a b
  · exact fun x y z _ _ _ a b => by simpa [mul_add] using polys.add_mem a b
  · exact fun r x y _ _ a => by simpa [smul_mul_assoc] using polys.smul_mem r a
  · exact fun r x y _ _ a => by simpa [mul_smul_comm] using polys.smul_mem r a

def cosineAlgebra : Subalgebra ℝ C(Ω,ℝ) where
  carrier := polys
  zero_mem' := polys.zero_mem
  add_mem' := polys.add_mem
  mul_mem' := product_mem
  one_mem' := by simpa using mode_mem 0
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact polys.smul_mem r (by simpa using mode_mem 0)

theorem injective : Function.Injective (mode 1) := by
  intro x y he
  have h (z : Ω) : π*z.val ∈ Icc 0 π :=
    ⟨mul_nonneg pi_pos.le z.property.1,mul_le_of_le_one_right pi_pos.le z.property.2⟩
  apply Subtype.ext
  apply mul_left_cancel₀ pi_pos.ne'
  apply strictAntiOn_cos.injOn (h x) (h y)
  simpa [mode_apply] using he

/-- The cosine polynomials form a unital subalgebra by the product-to-sum
identity. The first mode alone separates points on the closed interval. -/
theorem dense : Dense (Submodule.span ℝ (range mode) : Set C(Ω,ℝ)) := by
  have h : cosineAlgebra.SeparatesPoints := by
    intro x y hxy
    exact ⟨_,⟨mode 1,mode_mem 1,rfl⟩,fun he => hxy (injective he)⟩
  exact fun f => ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints
    cosineAlgebra h f

theorem psi_norm : ‖ψ‖ = √2 := by
  have h : ‖mode 1‖ = 1 := by
    apply le_antisymm (mode_norm _)
    simpa [mode_apply] using (mode 1).norm_coe_le_norm (0 : unitInterval)
  rw [ψ,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),h,mul_one]

theorem contrast (δ : ℝ) (hδ : 0 ≤ δ) :
    (∀ z, 0 ≤ 1+δ*ψ z) ↔ δ ≤ 1/√2 := by
  rw [le_div_iff₀ (by positivity : (0:ℝ) < √2)]
  constructor
  · intro h
    have he := h (1 : unitInterval)
    simp [ψ,mode_apply] at he
    linarith
  intro h z
  have hu : -√2 ≤ ψ z := by
    have hh := ψ.norm_coe_le_norm z
    rw [Real.norm_eq_abs,psi_norm] at hh
    exact (abs_le.mp hh).1
  linarith [mul_le_mul_of_nonneg_left hu hδ]

end PlacementProofs.IntervalBasis
end
