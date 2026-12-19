module
public import Placement.CosineHeat
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace PlacementProofs.HeatSum
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (w : ℕ → X) (hw : ∀ n, ‖w n‖ ≤ 1) {t : ℝ}

def eig (n : ℕ) := ((n:ℝ)+1)^2
def part (n : ℕ) (t : ℝ) := (2*exp (-eig n*t)) • w n
def sp (n : ℕ) (t : ℝ) := (2*(exp (-eig n*t)*(-eig n))) • w n

include hw
omit [CompleteSpace X] in
theorem nr (a : ℝ) (n : ℕ) : ‖a • w n‖ ≤ |a| :=
  (norm_smul_le a (w n)).trans (by
    rw [Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hw _))

theorem sum (ht : 0 < t) : Summable (fun n => part w n t) := by
  apply Summable.of_norm_bounded (CosineHeat.summable_weight ht)
  intro n
  unfold part
  exact (nr w hw _ n).trans_eq (abs_of_pos (by positivity))


theorem diff (ht : 0 < t) :
    HasDerivAt (fun s => ∑' n, part w n s) (∑' n, sp w n t) t := by
  have hbound (n : ℕ) (r : ℝ) (hr : r ∈ Ioi (t/2)) :
      ‖sp w n r‖ ≤ (4/t)*(2*exp (-eig n*(t/4))) := by
    have he : 0 ≤ eig n := by unfold eig; positivity
    apply (nr w hw _ n).trans
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg he,abs_of_pos (exp_pos _),abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hn : eig n ≤ (4/t)*exp (eig n*(t/4)) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ ht]
      linarith [add_one_le_exp (eig n*(t/4))]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (exp_pos (-eig n*r)).le)
      (zero_le_two : (0:ℝ) ≤ 2)).trans
    rw [← mul_assoc (4/t) 2,show 2*(exp (-eig n*r)*(4/t*exp (eig n*(t/4)))) =
      (4/t*2)*(exp (-eig n*r)*exp (eig n*(t/4))) by ring,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    nlinarith [show t/2 < r from hr]
  have hs := (CosineHeat.summable_weight (show 0 < t/4 by positivity)).mul_left (4/t)
  have hd (n : ℕ) (s : ℝ) : HasDerivAt (part w n) (sp w n s) s := by
    simpa only [part,sp,mul_one] using!
      (((hasDerivAt_id' s).const_mul (-eig n)).exp.const_mul 2).smul_const (w n)
  have hp : t ∈ Ioi (t/2) := half_lt_self ht
  exact (hasDerivAt_tsum_of_isPreconnected (g := part w) (g' := sp w)
    hs isOpen_Ioi isPreconnected_Ioi (fun n y _ => hd n y) hbound hp (sum w hw ht) hp)

end PlacementProofs.HeatSum
