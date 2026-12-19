module
public import Placement.CalibrationNumbers
public import Placement.CalibrationData

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter CatalystPlacement
open scoped Topology
namespace PlacementProofs.Certificate
variable {p q : ℝ → ℝ}

private theorem restore {F P A B : ℝ} (hF : F * M = A)
    (h : |F-P| ≤ 2*(B/(2*(M:ℝ)))) : |P*M-A| ≤ B := by
  rw [← hF,← sub_mul,abs_mul,abs_sub_comm,abs_of_pos (by norm_num [M] : (0:ℝ) < M)]
  apply (mul_le_mul_of_nonneg_right h (by norm_num [M] : (0:ℝ) ≤ M)).trans
  norm_num [M]
  linarith

theorem kernel_enclosure (b : Backward 1 2 p q) :
    |kernel 1 2 1 p q * 10000000000000000000 -
      ((-370295620945433564:ℝ) + log 2 * 2220640086756998709)| ≤ 4510447 := by
  obtain ⟨hl,he,ha,hc⟩ := returnData_checked
  let F := trial 0 returnData p q
  have hf : F 0 * M = (-370295620945433564:ℝ) + log 2 * 2220640086756998709 := by
    unfold F
    rw [trial_initial b,ha,hc]
    norm_num
  apply restore hf
  apply integral_error b (by norm_num [M])
  · apply (trial_limit b returnData).congr
    intro t
    simp [F,trial]
  intro t ht
  obtain ⟨d,hd,hh⟩ := trial_derivative b 0 5000000000000000000 returnData hl t ht
  refine ⟨d,hd,?_⟩
  rw [he] at hh
  norm_num [M] at hh ⊢
  exact hh

theorem reference_enclosure (b : Backward 1 2 p q) {f : ℝ → ℝ × ℝ} (hf : Reference 1 2 f) :
    |(f 0).1 * 10000000000000000000 - 4712412165431199204| ≤ 707701 := by
  obtain ⟨hl,he,ha,hc⟩ := flatData_checked
  let F := trial 10000000000000000000 flatData p q
  have hF : F 0 * M = (4712412165431199204:ℝ) := by
    unfold F
    rw [trial_initial b,ha,hc]
    norm_num
  apply restore hF
  apply reference_error b hf (by norm_num [M])
  · apply (trial_limit b flatData).congr
    intro t
    unfold F trial
    norm_num [M]
    ring
  intro t ht
  obtain ⟨d,hd,hh⟩ := trial_derivative b 10000000000000000000 0 flatData hl t ht
  refine ⟨d,hd,?_⟩
  rw [he] at hh
  norm_num [M] at hh ⊢
  exact hh

/-- The calibration values follow from the differential equations and
the remote-past condition alone. -/
theorem calibration {f : ℝ → ℝ × ℝ} (hf : Reference 1 2 f)
    {p q : ℝ → ℝ} (b : Backward 1 2 p q) :
    |kernel 1 2 1 p q - 0.1168934794| < 5e-11 ∧
    |(f 0).1 - 0.471241216543| < 5e-13 ∧
    |(f 0).1 + kernel 1 2 1 p q / 8 - 0.485853| < 5e-7 ∧
    |(f 0).1 + kernel 1 2 1 p q / 8 - 0.485852901471| < 5e-13 := by
  have hp := reference_enclosure b hf
  have hk := kernel_enclosure b
  obtain ⟨ha,hb,hc⟩ := combine hp hk
  exact ⟨ha,hb,hc,(fine_rounding hp hk).1⟩

end PlacementProofs.Certificate
