module
public import Placement.ProductKernel

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace PlacementProofs.GaussianBound
open KernelOperator

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : ℝ → Kernel Ω} {n : ℕ} {A b σ r₀ t : ℝ} {U : Set Ω}

/-- Local measure of the ball in the domain, for the normalized volume. -/
def vol (μ : Measure Ω) (x : Ω) (r : ℝ) := μ.real (Metric.ball x r)

/-- The external inputs. The Gaussian inequality is the small-time part
of Choulli, Kayser and Ouhabaz, Bull. Aust. Math. Soc. 92 (2015),
Corollary 1.2, doi:10.1017/S0004972715000611. Both kernel and ball volumes
are relative to the same measure. The heat time in that statement is σt.
Only the dense interior U is needed for these two inequalities. -/
structure LocalEstimate (μ : Measure Ω) (K : ℝ → Kernel Ω) (U : Set Ω)
    (n : ℕ) (A b σ r₀ : ℝ) : Prop where
  dense : Dense U
  constant : 0 < A
  lower : 0 < b
  scale : 0 < σ
  radius : 0 < r₀
  volume : ∀ x ∈ U, ∀ r ∈ Ioc 0 r₀, b*r^n ≤ vol μ x r
  gaussian : ∀ t > 0, σ*t ≤ r₀^2 → ∀ x ∈ U, ∀ y ∈ U,
    K t x y ≤ A / √(vol μ x (√(σ*t)) * vol μ y (√(σ*t))) *
      exp (-(dist x y)^2/(8*(σ*t)))

def factor (n : ℕ) (A b σ : ℝ) := A/(b*(√σ)^n)
def cost (n : ℕ) (A b σ r₀ : ℝ) :=
  max 1 (max (factor n A b σ) (factor n A b σ * (r₀^2/σ)^(-(n:ℝ)/2)))

private theorem power (n : ℕ) (ht : 0 < t) : t^(-(n:ℝ)/2) = ((√t)^n)⁻¹ := by
  rw [neg_div,Real.rpow_neg ht.le,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast ht.le]
  congr 2
  ring

omit [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure μ] in
theorem LocalEstimate.small (h : LocalEstimate μ K U n A b σ r₀)
    (ht : 0 < t) (hu : t ≤ r₀^2/σ) (x y : Ω) :
    K t x y ≤ factor n A b σ * t^(-(n:ℝ)/2) := by
  have ha := h.constant
  have hb := h.lower
  have hs := h.scale
  have hp := mul_pos hs ht
  have hr : σ*t ≤ r₀^2 := (le_div_iff₀' hs).mp hu
  have hv : √(σ*t) ∈ Ioc 0 r₀ :=
    ⟨Real.sqrt_pos.mpr hp,Real.sqrt_le_iff.mpr ⟨h.radius.le,hr⟩⟩
  induction x using h.dense.denseRange_val.induction_on with
  | hp => exact isClosed_le ((ContinuousMap.evalCLM ℝ (M := ℝ) y).continuous.comp (K t).continuous) continuous_const
  | ih x =>
    have hx := x.property
    induction y using h.dense.denseRange_val.induction_on with
    | hp => exact isClosed_le (K t x).continuous continuous_const
    | ih y =>
      have hy := y.property
      have hl := h.volume x hx _ hv
      have hm := h.volume y hy _ hv
      have h0 : 0 < b*√(σ*t)^n := by positivity
      have hd : b*√(σ*t)^n ≤ √(vol μ x (√(σ*t)) * vol μ y (√(σ*t))) := by
        have he := mul_le_mul hl hm h0.le (h0.le.trans hl)
        rw [← sq] at he
        exact (Real.sqrt_sq h0.le).symm.trans_le (Real.sqrt_le_sqrt he)
      apply (h.gaussian _ ht hr x hx y hy).trans
      apply (mul_le_of_le_one_right (div_nonneg ha.le (Real.sqrt_nonneg _))
        (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans
      apply (div_le_div_of_nonneg_left ha.le h0 hd).trans_eq
      rw [power _ ht,Real.sqrt_mul hs.le,mul_pow,factor]
      ring

/-- Row mass and nonnegativity transfer the upper bound at a fixed
positive time to every later time. -/
theorem large (hp : ∀ s > 0, ∀ x y, 0 ≤ K s x y)
    (hm : ∀ s > 0, ∀ x, (∫ y, K s x y ∂μ) = 1)
    (hr : ∀ s > 0, ∀ u > 0, ∀ x y,
      K (s+u) x y = ∫ z, K s x z * K u z y ∂μ)
    {u B : ℝ} (hu : 0 < u) (hb : ∀ x y, K u x y ≤ B)
    (ht : u < t) (x y : Ω) : K t x y ≤ B := by
  have hs := sub_pos.mpr ht
  let col : C(Ω,ℝ) := ⟨fun z => K u z y, (ContinuousMap.evalCLM ℝ (M := ℝ) y).continuous.comp (K u).continuous⟩
  have he := hr (t-u) hs u hu x y
  rw [sub_add_cancel] at he
  rw [he]
  have hi : Integrable (fun z => K (t-u) x z * K u z y) μ :=
    field_integrable μ (K (t-u) x * col)
  apply (integral_mono hi ((field_integrable μ (K (t-u) x)).mul_const B)
    (fun z => mul_le_mul_of_nonneg_left (hb z y) (hp _ hs x z))).trans_eq
  rw [integral_mul_const,hm _ hs,one_mul]

theorem smooth (h : LocalEstimate μ K U n A b σ r₀)
    (hp : ∀ s > 0, ∀ x y, 0 ≤ K s x y)
    (hm : ∀ s > 0, ∀ x, (∫ y, K s x y ∂μ) = 1)
    (hr : ∀ s > 0, ∀ u > 0, ∀ x y,
      K (s+u) x y = ∫ z, K s x z * K u z y ∂μ)
    (t : ℝ) (ht : 0 < t) (x y : Ω) :
    K t x y ≤ cost n A b σ r₀ * (1+t^(-(n:ℝ)/2)) := by
  let B := cost n A b σ r₀
  have hB : 1 ≤ B := le_max_left _ _
  have hz : 0 ≤ B := zero_le_one.trans hB
  rcases le_or_gt t (r₀^2/σ) with he | he
  · have hf : factor n A b σ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    exact (h.small ht he x y).trans (mul_le_mul hf (le_add_of_nonneg_left zero_le_one)
      (by positivity) hz)
  · have hu := div_pos (pow_pos h.radius 2) h.scale
    have hf : factor n A b σ * (r₀^2/σ)^(-(n:ℝ)/2) ≤ B :=
      (le_max_right _ _).trans (le_max_right _ _)
    exact (large hp hm hr hu (h.small hu le_rfl) he x y).trans (hf.trans
      (le_mul_of_one_le_right hz (le_add_of_nonneg_right (by positivity))))

theorem profile (h : LocalEstimate μ K U n A b σ r₀)
    (hp : ∀ s > 0, ∀ x y, 0 ≤ K s x y)
    (hm : ∀ s > 0, ∀ x, (∫ y, K s x y ∂μ) = 1)
    (hr : ∀ s > 0, ∀ u > 0, ∀ x y,
      K (s+u) x y = ∫ z, K s x z * K u z y ∂μ)
    (t : ℝ) (ht : 0 < t) (f : Ω → ℝ) (hi : Integrable f μ) (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hmass : (∫ x, f x ∂μ) = 1) (x : Ω) :
    KernelOperator.op μ (K t) (hi.toL1 f) x ≤ cost n A b σ r₀ * (1+t^(-(n:ℝ)/2)) := by
  let B := cost n A b σ r₀ * (1+t^(-(n:ℝ)/2))
  change KernelOperator.applyK μ (K t) (hi.toL1 f) x ≤ B
  rw [KernelOperator.eval]
  have hh := hi.mul_bdd (field_integrable μ (K t x)).aestronglyMeasurable
    (ae_of_all _ (K t x).norm_coe_le_norm)
  apply (integral_mono_ae hh (hi.mul_const B) (hf.mono fun y hy =>
    mul_le_mul_of_nonneg_left (smooth h hp hm hr _ ht x y) hy)).trans_eq
  rw [integral_mul_const,hmass,one_mul]

end PlacementProofs.GaussianBound
end
