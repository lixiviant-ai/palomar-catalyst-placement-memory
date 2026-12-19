module
public import Placement.IntervalBasis
public import Placement.HeatSum
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.IntervalBasis

abbrev Space := C(Ω,C(Ω,ℝ))

def rank (n : ℕ) : Space :=
  ⟨fun x => mode n x • mode n, (mode n).continuous.smul continuous_const⟩

theorem norm_rank (n : ℕ) : ‖rank n‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro x
  change ‖mode n x • mode n‖ ≤ 1
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (mode_norm _)).trans
    (((mode n).norm_coe_le_norm x).trans (mode_norm _))

def basisTerm (n : ℕ) := rank (n+1)
abbrev eig := HeatSum.eig
abbrev piece := HeatSum.part basisTerm
abbrev speed := HeatSum.sp basisTerm
def series (t : ℝ) : Space := 1 + ∑' n, piece n t
variable {t : ℝ}

theorem summable (ht : 0 < t) : Summable (fun n => piece n t) :=
  HeatSum.sum basisTerm (fun n => norm_rank (n+1)) ht

theorem series_apply (ht : 0 < t) (x y : Ω) :
    series t x y = CosineHeat.kernel t x y := by
  let ev := (ContinuousMap.evalCLM ℝ y : C(Ω,ℝ) →L[ℝ] ℝ).comp
    (ContinuousMap.evalCLM ℝ x : Space →L[ℝ] C(Ω,ℝ))
  change ev (1 + ∑' n, piece n t) = _
  rw [map_add,ev.map_tsum (summable ht)]
  change 1 + _ = 1 + ∑' n, CosineHeat.term n t x y
  congr 1
  apply tsum_congr
  intro n
  change (2*exp (-eig n*t))*(mode (n+1) x * mode (n+1) y) = _
  rw [← mul_assoc]
  rfl


theorem series_hasDeriv (ht : 0 < t) :
    HasDerivAt series (∑' n, speed n t) t :=
  (HeatSum.diff basisTerm (fun n => norm_rank (n+1)) ht).const_add 1

end PlacementProofs.IntervalBasis
