module
public import Placement.CalibrationCheck

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter CatalystPlacement
open scoped Topology
namespace PlacementProofs.Certificate

def M : ℤ := 10000000000000000000

def base (b : ℤ) : Row := ⟨b,0,0,0⟩

def trial (b : ℤ) (rs : List Row) (p q : ℝ → ℝ) (t : ℝ) :=
  (b*p t + weight t * poly p q t rs) / (M:ℝ)

def total (f : Row → ℤ) : List Row → ℤ
  | [] => 0
  | x :: xs => f x + total f xs

variable {p q : ℝ → ℝ}

theorem trial_initial (h : Backward 1 2 p q) (b : ℤ) (rs : List Row) :
    trial b rs p q 0 * (M:ℝ) = ((b+total Row.a rs:ℤ):ℝ)+log 2 * total Row.c rs := by
  have hp : poly p q 0 rs = (total Row.a rs : ℝ) + log 2 * total Row.c rs := by
    induction rs with
    | nil => simp [poly,total]
    | cons r rs ih =>
      rw [poly,ih]
      norm_num [Row.val,h.1,h.2.1,total,weight,logistic]
      ring
  rw [trial,hp,h.1,div_mul_cancel₀ _ (by norm_num [M])]
  norm_num [weight,logistic]
  ring

theorem trial_limit (h : Backward 1 2 p q) (rs : List Row) :
    Tendsto (fun t => weight t * poly p q t rs / (M:ℝ)) atTop (𝓝 0) := by
  have hw : Tendsto weight atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => 1 + exp t) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_exp_atTop
    have he : Tendsto (fun t : ℝ => 1 / (1 + exp t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h0
    unfold weight
    simpa [logistic] using he.const_mul 2
  have he : ∀ᶠ t in atTop, |poly p q t rs| ≤ (total Row.size rs : ℝ) := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    obtain ⟨hp,hq,hv⟩ := bounds h t ht
    obtain ⟨ha,hb⟩ := weight_bounds t ht
    induction rs with
    | nil => simp [poly,total]
    | cons r rs ih =>
      rw [poly,total,Int.cast_add]
      apply (abs_add_le _ _).trans
      apply add_le_add (r.size_bound hp hq hv)
      rw [abs_mul,abs_of_nonneg ha]
      exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans ih
  have ht : Tendsto (fun t => weight t * poly p q t rs) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun t => weight t * (total Row.size rs:ℝ))
      atTop (𝓝 0) by simpa using hw.mul_const (total Row.size rs:ℝ))
    filter_upwards [eventually_ge_atTop 0,he] with t ht hs
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_bounds t ht).1]
    exact mul_le_mul_of_nonneg_left hs (weight_bounds t ht).1
  simpa using ht.div_const (M:ℝ)

theorem trial_derivative (h : Backward 1 2 p q) (b m : ℤ) (rs : List Row)
    (hlen : 4 ≤ rs.length) (t : ℝ) (ht : 0 ≤ t) :
    ∃ D, HasDerivAt (trial b rs p q) D t ∧
      |D + (2*(m:ℝ)/(M:ℝ))*density p q t| ≤
      ((loss m ((base b).up 0) 1 rs : ℝ)/(2*(M:ℝ))) * weight t := by
  obtain ⟨d,hd,he⟩ := check h m t ht rs ((base b).up 0) 1 le_rfl (by omega)
  refine ⟨_,(((h.2.2.1 t ht).const_mul (b:ℝ)).add
    ((weight_deriv t).mul hd)).div_const (M:ℝ),?_⟩
  have hw := (weight_bounds t ht).1
  have hz : (0:ℝ) < M := by norm_num [M]
  have hh := mul_le_mul_of_nonneg_left he (div_nonneg hw (by positivity : 0 ≤ 2*(M:ℝ)))
  convert hh using 1
  · conv_rhs =>
      lhs
      rw [← abs_of_nonneg (div_nonneg hw (by positivity : 0 ≤ 2*(M:ℝ)))]
    rw [← abs_mul]
    congr 1
    simp [base,Row.up,Row.val,rest,form,density,weight]
    ring
  · ring

end PlacementProofs.Certificate
