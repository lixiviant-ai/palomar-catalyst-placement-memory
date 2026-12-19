module
public import Placement.CosineHeat
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace PlacementProofs.CosineHeat

variable {t s a h : ℝ}

/-- The derivative estimate is first made on a single Gaussian image.
For t ≤ s ≤ 3t/2, the spare quarter of the exponent at s absorbs the
polynomial factor produced by differentiation. -/
private theorem gaussian_comparison (ht : 0 < t) (ha : 0 ≤ a)
    (hs : t ≤ s) (hu : s ≤ t+t/2) :
    |(a/s-1/2)/s * (√π/√s*exp (-a/s))| ≤
      (8/t)*(√π/√(2*t)*exp (-a/(2*t))) := by
  have hsp := ht.trans_le hs
  have h1 : |a/s-1/2| ≤ 4*exp (a/s/4) := by
    have he := add_one_le_exp (a/s/4)
    have hx := div_nonneg ha hsp.le
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h2 : exp (a/s/4)*exp (-a/s) ≤ exp (-a/(2*t)) := by
    rw [← exp_add,exp_le_exp]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hu ha]
  have h3 : √π/√s ≤ 2*(√π/√(2*t)) := by
    have hh : √(2*t) ≤ 2*√s := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt hsp.le]
      linarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg π)]
  have h4 : 1/s ≤ 1/t := one_div_le_one_div_of_le ht hs
  rw [abs_mul,abs_div,abs_of_pos hsp,abs_of_pos (by positivity : 0 < √π/√s*exp (-a/s))]
  calc
    _ = |a/s-1/2| * (1/s) * (√π/√s) * exp (-a/s) := by ring
    _ ≤ 4*exp (a/s/4)*(1/t)*(2*(√π/√(2*t)))*exp (-a/s) := by gcongr
    _ = (8/t)*(√π/√(2*t)*(exp (a/s/4)*exp (-a/s))) := by ring
    _ ≤ _ := by gcongr

private theorem gaussian_deriv (hs : 0 < s) (a : ℝ) :
    HasDerivAt (fun r => √π/√r*exp (-a/r))
      ((a/s-1/2)/s * (√π/√s*exp (-a/s))) s := by
  have hid := hasDerivAt_id' s
  have hd := ((hasDerivAt_const s (√π)).div (hid.sqrt hs.ne') (Real.sqrt_pos.mpr hs).ne').mul
    (((hasDerivAt_const s (-a)).div hid hs.ne').exp)
  convert hd using 1
  simp only [Pi.div_apply]
  field_simp
  rw [Real.sq_sqrt hs.le]
  ring

private theorem image_diff (ht : 0 < t) (z : ℝ) (n : ℤ) (hh : 0 ≤ h) (hsmall : h ≤ t/2) :
    ‖image (t+h) z n - image t z n‖ ≤ 8/t * image (2*t) z n * h := by
  let a := (π*((n:ℝ)-z/2))^2
  have hd (s : ℝ) (hs : s ∈ Icc t (t+h)) :
      HasDerivWithinAt (fun r => image r z n) ((a/s-1/2)/s * image s z n) (Icc t (t+h)) s :=
    (gaussian_deriv (ht.trans_le hs.1) a).hasDerivWithinAt
  have hb (s : ℝ) (hs : s ∈ Icc t (t+h)) :
      ‖(a/s-1/2)/s * image s z n‖ ≤ 8/t * image (2*t) z n := by
    rw [Real.norm_eq_abs]
    exact gaussian_comparison ht (sq_nonneg _) hs.1 (hs.2.trans (by linarith))
  have hl := le_add_of_nonneg_right (a := t) hh
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc t (t+h))
    (left_mem_Icc.mpr hl) (right_mem_Icc.mpr hl)
  simpa only [add_sub_cancel_left,Real.norm_eq_abs h,abs_of_nonneg hh] using hm

private theorem series_diff (ht : 0 < t) (z : ℝ) (hh : 0 ≤ h) (hsmall : h ≤ t/2) :
    |series (t+h) z - series t z| ≤ 8/t * series (2*t) z * h := by
  have htt := add_pos_of_pos_of_nonneg ht hh
  have h2 : 0 < 2*t := by positivity
  have h₁ := summable_image htt z
  have h₀ := summable_image ht z
  have hd := (h₁.sub h₀).norm
  rw [series_image htt,series_image ht,series_image h2,← h₁.tsum_sub h₀,← Real.norm_eq_abs,
    ← tsum_mul_left,← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hd).trans (hd.tsum_le_tsum
    (fun n => image_diff ht z n hh hsmall) (((summable_image h2 z).mul_left _).mul_right _))

theorem kernel_diff (ht : 0 < t) (x y : ℝ) (hh : 0 ≤ h) (hsmall : h ≤ t/2) :
    |kernel (t+h) x y - kernel t x y| ≤ 8/t * kernel (2*t) x y * h := by
  rw [reflected (add_pos_of_pos_of_nonneg ht hh),reflected ht,reflected (by positivity : 0 < 2*t)]
  apply abs_le.mpr
  have h₁ := abs_le.mp (series_diff ht (x-y) hh hsmall)
  have h₂ := abs_le.mp (series_diff ht (x+y) hh hsmall)
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

theorem kernel_slope (ht : 0 < t) (x y : ℝ) {d : ℝ}
    (hd : HasDerivAt (fun s => kernel s x y) d t) :
    |d| ≤ 8/t * kernel (2*t) x y := by
  have hs := hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (a := (0:ℝ)))
  apply le_of_tendsto hs.abs
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (half_pos ht))] with h hp hu
  have hh : 0 < h := hp
  rw [smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hh),inv_mul_le_iff₀ hh,mul_comm h]
  exact kernel_diff ht x y hh.le (le_of_lt hu)

end PlacementProofs.CosineHeat
end
