module
public import Placement.CosineSeries
public import Placement.KernelOperator

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.IntervalBasis
open KernelOperator

def S (t : ℝ) : C(Ω,ℝ) →L[ℝ] C(Ω,ℝ) :=
  if 0 < t then continuousOp μ (series t) else ContinuousLinearMap.id ℝ _

def P (t : ℝ) := applyK μ (series t)

theorem rank_action (n : ℕ) (v : C(Ω,ℝ)) :
    continuousOp μ (rank n) v = moment μ (mode n) v • mode n := by
  ext x
  rw [KernelOperator.continuous_eval]
  simp only [rank,ContinuousMap.coe_mk,ContinuousMap.smul_apply,smul_eq_mul,
    mul_left_comm (v _) (mode n x),integral_const_mul]
  change mode n x * moment μ (mode n) v = _
  exact mul_comm _ _

variable {t : ℝ}

theorem modes (ht : 0 ≤ t) (m : ℕ) :
    S t (mode m) = exp (-((m:ℝ)^2)*t) • mode m := by
  rcases ht.eq_or_lt with hz|hp
  · subst t
    simp [S]
  let L : Space →L[ℝ] C(Ω,ℝ) :=
    (ContinuousLinearMap.apply ℝ C(Ω,ℝ) (mode m)).comp (continuousOp μ)
  rw [S,ite_eq_left hp]
  change L (1 + ∑' n, piece n t) = _
  rw [map_add,L.map_tsum (summable hp)]
  have aux (i : ℕ) : L (rank i) = moment μ (mode i) (mode m) • mode i :=
    rank_action i (mode m)
  have hz : (1:Space) = rank 0 := by ext; simp [rank]
  rw [hz,aux]
  by_cases hm : m = 0
  · subst m
    have hs : ∀ n, L (piece n t) = 0 := by
      intro n
      rw [piece,HeatSum.part,basisTerm,map_smul,aux,orthogonal (Nat.succ_ne_zero n),zero_smul,smul_zero]
    simp [hs,moment_one]
  rw [orthogonal (Ne.symm hm),zero_smul,zero_add]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [tsum_eq_single l]
  · rw [piece,HeatSum.part,basisTerm,map_smul,aux,square (Nat.succ_ne_zero l),smul_smul]
    simp only [HeatSum.eig,Nat.cast_succ]
    congr 1
    ring
  · intro n hn
    rw [piece,HeatSum.part,basisTerm,map_smul,aux,orthogonal (Nat.succ_ne_succ_iff.mpr hn),zero_smul,smul_zero]

theorem positive (ht : 0 ≤ t) (v : C(Ω,ℝ)) (hv : ∀ z, 0 ≤ v z) (z : Ω) :
    0 ≤ S t v z := by
  rcases ht.eq_or_lt with he|he
  · subst t
    simpa [S] using hv z
  rw [S,ite_eq_left he,KernelOperator.continuous_eval]
  apply integral_nonneg
  intro y
  change 0 ≤ v y * series t z y
  rw [series_apply he]
  exact mul_nonneg (hv y) (CosineHeat.positive he _ _).le

theorem contract (ht : 0 ≤ t) (v : C(Ω,ℝ)) : ‖S t v‖ ≤ ‖v‖ := by
  have h1 : S t 1 = 1 := by simpa using modes ht 0
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  have hl := positive ht (‖v‖ • 1 + v) (fun z => by
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.one_apply,mul_one]
    exact neg_le_iff_add_nonneg'.mp ((abs_le.mp (by simpa using v.norm_coe_le_norm z : |v z| ≤ ‖v‖)).1)) x
  have hu := positive ht (‖v‖ • 1 - v) (fun z => by
    simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.one_apply,mul_one]
    exact sub_nonneg.mpr ((le_abs_self _).trans (by simpa using v.norm_coe_le_norm z))) x
  simp only [map_add,map_sub,map_smul,h1,ContinuousMap.add_apply,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.one_apply,mul_one] at hl hu
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith

end PlacementProofs.IntervalBasis
