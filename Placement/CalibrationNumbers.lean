module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

@[expose] public section
open Real
namespace PlacementProofs.Certificate

private theorem log_two :
    |log 2 - 0.693147180559945| < 0.00000000000001 := by
  have z := Real.abs_log_sub_add_sum_range_le (show |(2⁻¹ : ℝ)| < 1 by norm_num) 50
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)] at z
  norm_num1 at z
  rw [one_div (2 : ℝ), log_inv, ← sub_eq_add_neg, _root_.abs_sub_comm] at z
  apply lt_of_le_of_lt (_root_.abs_sub_le _ _ _) (lt_of_le_of_lt (add_le_add_left z _) _)
  norm_num

/-- At zero shift the limiting return scale is 1/2 and each overlap is 1/2. -/
theorem zero_shift (P K : ℝ) : P + K/8 = K*0.5^2*(1/2)+P := by ring

/-- Rounding consequences of the two scalar enclosures, with no use of
the numerical trajectories in the figures. -/
theorem combine {P K : ℝ}
    (hp : |P*10000000000000000000 - 4712412165431199204| ≤ 707701)
    (hk : |K*10000000000000000000 - ((-370295620945433564:ℝ) + log 2 * 2220640086756998709)| ≤ 4510447) :
    |K - 0.1168934794| < 5e-11 ∧ |P - 0.471241216543| < 5e-13 ∧
    |P + K/8 - 0.485853| < 5e-7 := by
  obtain ⟨hl,hu⟩ := abs_lt.mp log_two
  rw [abs_le] at hp hk
  simp only [abs_lt]
  constructor
  · constructor <;> linarith
  constructor <;> constructor <;> linarith

/-- The analytic limit rounded to twelve decimal places differs
from the finite-time reading rounded to the same precision. -/
theorem fine_rounding {P K : ℝ}
    (hp : |P*10000000000000000000 - 4712412165431199204| ≤ 707701)
    (hk : |K*10000000000000000000 - ((-370295620945433564:ℝ) + log 2 * 2220640086756998709)| ≤ 4510447) :
    |P + K/8 - 0.485852901471| < 5e-13 ∧
    9e-12 < 0.485852901481 - (P + K/8) ∧
    0.485852901481 - (P + K/8) < 11e-12 := by
  obtain ⟨hl,hu⟩ := abs_lt.mp log_two
  rw [abs_le] at hp hk
  rw [abs_lt]
  constructor <;> constructor <;> linarith

end PlacementProofs.Certificate
end
