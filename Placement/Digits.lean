module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

@[expose] public section
open Real
namespace PlacementProofs

/-- The number quoted for the transition at the longest plotted time. -/
theorem lambert_rounding {w : ℝ} (hw : 0 < w) (he : w * exp w = 128) :
    |w - 3.58| < 0.005 := by
  have hl : (3.575 * exp 3.575)^40 < (128:ℝ)^40 := by
    rw [mul_pow,← Real.exp_nat_mul,show (40:ℕ)* (3.575:ℝ) = (143:ℕ)* (1:ℝ) by norm_num,
      Real.exp_nat_mul]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 143) (by positivity))
    norm_num
  have hu : (128:ℝ)^50 < (3.58 * exp 3.58)^50 := by
    rw [mul_pow,← Real.exp_nat_mul,show (50:ℕ)* (3.58:ℝ) = (179:ℕ)* (1:ℝ) by norm_num,
      Real.exp_nat_mul]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 179) (by positivity))
    norm_num
  rw [← he] at hl hu
  rw [abs_lt]
  constructor
  · by_contra! h
    have hb : w ≤ 3.575 := by linarith
    exact hl.not_ge (pow_le_pow_left₀ (by positivity)
      (mul_le_mul hb (exp_le_exp.mpr hb) (exp_pos _).le (by norm_num)) _)
  · by_contra! h
    have hb : 3.58 ≤ w := by linarith
    exact hu.not_ge (pow_le_pow_left₀ (by positivity)
      (mul_le_mul hb (exp_le_exp.mpr hb) (exp_pos _).le hw.le) _)

/-- A direct enclosure of the analytic value in Appendix A. -/
theorem logarithm_rounding :
    |log 2*(log 2-1/2) - 0.133879423638| < 0.0000000000005 := by
  have z := Real.abs_log_sub_add_sum_range_le (show |(2⁻¹ : ℝ)| < 1 by norm_num) 50
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)] at z
  norm_num1 at z
  rw [one_div (2 : ℝ), log_inv, ← sub_eq_add_neg, _root_.abs_sub_comm] at z
  have b : |log 2 - 0.693147180559945| < 0.00000000000001 := by
    apply lt_of_le_of_lt (_root_.abs_sub_le _ _ _) (lt_of_le_of_lt (add_le_add_left z _) _)
    norm_num
  have ⟨l,u⟩ := abs_lt.mp b
  rw [abs_lt]
  constructor
  · nlinarith only [l,log_two_gt_d9]
  · nlinarith only [u,log_two_gt_d9]

/-- Convert the dimensionless readings in Figure 1. Only the final
catalyst harmonic uses a numerical input from the simulation. -/
theorem figure_scales :
    |0.4*exp (-16)*(1-exp (-32))/2 - 2.25e-8| < 5e-11 ∧
    |0.4*exp (-32) - 5.1e-15| < 5e-17 ∧
    |0.1250000175836055161*exp (-16) - 1.4e-8| < 5e-10 ∧
    |(1+2*log 2)/8 - 0.298287| < 5e-7 := by
  have lo : 1.1253e-7 < exp (-16) := by
    rw [exp_neg,← one_div,lt_div_iff₀ (exp_pos _),
      show (16:ℝ) = (16:ℕ)* (1:ℝ) by norm_num,Real.exp_nat_mul]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 16) (by positivity))
    norm_num
  have hi : exp (-16) < 1.1254e-7 := by
    rw [exp_neg,← one_div,div_lt_iff₀ (exp_pos _),
      show (16:ℝ) = (16:ℕ)* (1:ℝ) by norm_num,Real.exp_nat_mul]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 16) (by positivity))
    norm_num
  have h2 : exp (-32) = exp (-16)^2 := by
    rw [sq,← exp_add]; norm_num
  have a := pow_le_pow_left₀ (by norm_num) lo.le 2
  have b := pow_le_pow_left₀ (exp_pos _).le hi.le 2
  rw [h2]
  refine ⟨abs_lt.mpr ⟨?_,?_⟩,abs_lt.mpr ⟨?_,?_⟩,abs_lt.mpr ⟨?_,?_⟩,abs_lt.mpr ⟨?_,?_⟩⟩
  · have c := mul_le_mul lo.le (sub_le_sub_left b 1) (by norm_num) (exp_pos _).le
    linarith only [c]
  · linarith only [hi,mul_nonneg (exp_pos (-16)).le (sq_nonneg (exp (-16)))]
  · linarith only [a]
  · linarith only [b]
  · linarith only [lo]
  · linarith only [hi]
  · linarith only [log_two_gt_d9]
  · linarith only [log_two_lt_d9]

/-- Table 1. Compute the observation times from the nominal seeds,
independently of the time column exported by the numerical solver. -/
theorem nominal_times :
    |100 * log (1 / (0.1 : ℝ)) - 230.26| < 0.005 ∧
    |100 * log (1 / (0.01 : ℝ)) - 460.52| < 0.005 ∧
    |100 * log (1 / (0.001 : ℝ)) - 690.78| < 0.005 := by
  rw [show 1 / (0.1 : ℝ) = 10 by norm_num,
    show 1 / (0.01 : ℝ) = 10 ^ 2 by norm_num,
    show 1 / (0.001 : ℝ) = 10 ^ 3 by norm_num,
    log_pow, log_pow, log_ten_eq]
  norm_num only [Nat.cast_ofNat]
  refine ⟨abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩ <;>
    linarith only [log_two_gt_d9, log_two_lt_d9, log_five_gt_d9, log_five_lt_d9]

/-- Section 9. Verify the physical-to-dimensionless conversion and the
critical equality for the middle catalyst diffusivity. -/
theorem physical_example :
    let μ := (π / (π * √5000)) ^ 2
    let rate := fun D : ℝ => μ * D / 0.01
    μ = 1 / 5000 ∧ rate 100 = 2 ∧ rate 200 = 4 ∧ (0.01 : ℝ) / 0.01 = 1 ∧
    rate 25 = 0.5 ∧ rate 50 = 1 ∧ rate 75 = 1.5 ∧ μ * (100 - 50) = 0.01 := by
  have h : (π / (π * √5000)) ^ 2 = 1 / 5000 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    have hp := Real.pi_pos.ne'
    field_simp
  dsimp only
  rw [h]
  norm_num

end PlacementProofs
