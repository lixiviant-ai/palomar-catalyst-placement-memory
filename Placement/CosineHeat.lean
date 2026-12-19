module
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.CosineHeat

def mode (n : ℕ) (x : ℝ) := cos ((n:ℝ)*π*x)
def term (n : ℕ) (t x y : ℝ) := 2 * exp (-((n+1:ℝ)^2)*t) * mode (n+1) x * mode (n+1) y
def kernel (t x y : ℝ) := 1 + ∑' n : ℕ, term n t x y

variable {t : ℝ}

private theorem gaussian_anti (ht : 0 < t) :
    AntitoneOn (fun x : ℝ => exp (-t*x^2)) (Ici 0) := by
  intro x hx y _ hxy
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ hx hxy 2) (neg_nonpos.mpr ht.le))

private theorem gaussian_sum (ht : 0 < t) : Summable (fun n : ℕ => exp (-t*(n:ℝ)^2)) :=
  (gaussian_anti ht).summable_of_integrableOn_Ioi_zero
    (integrable_exp_neg_mul_sq ht).integrableOn (fun _ _ => (exp_pos _).le)

theorem summable_weight (ht : 0 < t) :
    Summable (fun n : ℕ => 2 * exp (-((n+1:ℝ)^2)*t)) := by
  simpa only [Nat.cast_add,Nat.cast_one,neg_mul,mul_comm t] using
    ((summable_nat_add_iff 1).mpr (gaussian_sum ht)).mul_left 2

theorem term_bound (n : ℕ) (t x y : ℝ) : ‖term n t x y‖ ≤ 2 * exp (-((n+1:ℝ)^2)*t) := by
  rw [term,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (show 0 < 2*exp (-((n+1:ℝ)^2)*t) by positivity)]
  apply (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
  exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)

theorem summable_term (ht : 0 < t) (x y : ℝ) : Summable (fun n => term n t x y) :=
  .of_norm_bounded (summable_weight ht) (fun n => term_bound n t x y)

theorem continuousAt_kernel (ht : 0 < t) (x y : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ => kernel p.1 p.2.1 p.2.2) (t,x,y) := by
  let S := {p : ℝ × ℝ × ℝ | t/2 < p.1}
  have hs : S ∈ 𝓝 (t,x,y) :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds (half_lt_self ht)
  apply ContinuousWithinAt.continuousAt _ hs
  apply ContinuousOn.add (continuousOn_const (c := (1:ℝ))) _ _ (mem_of_mem_nhds hs)
  apply continuousOn_tsum (f := fun n (p : ℝ × ℝ × ℝ) => term n p.1 p.2.1 p.2.2)
    (fun n => by unfold term mode; fun_prop) (summable_weight (half_pos ht))
  intro n p hp
  exact (term_bound _ _ _ _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (le_of_lt hp) (neg_nonpos.mpr (sq_nonneg _)))) (by norm_num))

theorem upper_exact (ht : 0 < t) (x y : ℝ) : kernel t x y ≤ 1 + √(π/t) := by
  have hh := (gaussian_anti ht).tsum_add_one_le_integral
    (integrable_exp_neg_mul_sq ht).integrableOn (fun _ _ => (exp_pos _).le)
  rw [integral_gaussian_Ioi] at hh
  simp only [Nat.cast_add,Nat.cast_one,neg_mul,mul_comm t] at hh
  apply add_le_add le_rfl
  apply ((summable_term ht x y).tsum_le_tsum
    (fun n => (le_trans (le_abs_self _) (term_bound n t x y))) (summable_weight ht)).trans
  rw [tsum_mul_left]
  simp only [neg_mul]
  linarith

theorem upper (ht : 0 < t) (x y : ℝ) : kernel t x y ≤ 2*(1+t^(-(1:ℝ)/2)) := by
  apply (upper_exact ht x y).trans
  rw [Real.sqrt_div pi_pos.le,neg_div,Real.rpow_neg ht.le,← Real.sqrt_eq_rpow,div_eq_mul_inv]
  have hp : √π ≤ 2 := by rw [Real.sqrt_le_iff]; exact ⟨by norm_num,by linarith [Real.pi_lt_four]⟩
  linarith [mul_le_mul_of_nonneg_right hp (inv_nonneg.mpr (Real.sqrt_nonneg t))]

private theorem int_weight (ht : 0 < t) :
    Summable (fun n : ℤ => exp (-t*(n:ℝ)^2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa using gaussian_sum ht

private def fourier (t z : ℝ) (n : ℤ) :=
  Complex.exp ((-t*(n:ℝ)^2 : ℝ) + ((n:ℝ)*π*z:ℝ)*Complex.I)

private theorem complex_weight (ht : 0 < t) (z : ℝ) : Summable (fourier t z) := by
  apply Summable.of_norm_bounded (int_weight ht)
  intro n
  simp only [fourier,Complex.norm_exp,Complex.add_re,Complex.mul_I_re,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero,le_refl]

private theorem real_part (t z : ℝ) (n : ℤ) :
    (fourier t z n).re = exp (-t*(n:ℝ)^2)*cos ((n:ℝ)*π*z) := by
  simp only [fourier,Complex.exp_re,Complex.add_re,Complex.add_im,Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero,zero_add]

def series (t z : ℝ) :=
  1 + 2 * ∑' n : ℕ, exp (-((n+1:ℝ)^2)*t) * mode (n+1) z

private theorem series_eq (ht : 0 < t) (z : ℝ) :
    (∑' n : ℤ, fourier t z n).re = series t z := by
  rw [Complex.re_tsum (complex_weight ht z)]
  have he : Function.Even (fun n => (fourier t z n).re) := by
    intro n
    simp [real_part]
  have hs : Summable (fun n => (fourier t z n).re) := by
    apply Summable.of_norm_bounded (complex_weight ht z).norm
    intro n
    exact Complex.abs_re_le_norm _
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat he hs,
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (fourier t z n).re)]
  simp [series,mode,real_part,nsmul_eq_mul,mul_comm t]

/-- A periodic Gaussian image in normalized coordinates. -/
def image (t z : ℝ) (n : ℤ) :=
  √π / √t * exp (-((π*((n:ℝ)-z/2))^2)/t)

theorem summable_image (ht : 0 < t) (z : ℝ) : Summable (image t z) := by
  unfold image
  apply Summable.mul_left
  have hs := (int_weight (show 0 < π^2/(2*t) by positivity)).mul_left
    (exp (π^2*(z/2)^2/t))
  apply Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) _ hs
  intro n
  rw [← exp_add,exp_le_exp]
  field_simp
  nlinarith [sq_nonneg ((n:ℝ)-2*(z/2))]

private theorem transform (ht : 0 < t) (z : ℝ) :
    (∑' n : ℤ, fourier t z n) = ((∑' n : ℤ, image t z n) : ℝ) := by
  let a := t/π
  let b := (z/2 : ℝ)*Complex.I
  have ha : 0 < a := by unfold a; positivity
  have h1 (n : ℤ) : fourier t z n =
      Complex.exp (-π * (a:ℂ) * (n:ℂ)^2 + 2*π*b*n) := by
    unfold fourier a b
    push_cast
    congr 1
    have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    field_simp
  have h2 (n : ℤ) : (-(π:ℂ) / a * ((n:ℂ) + Complex.I * b)^2) =
      (((-((π*((n:ℝ)-z/2))^2)/t) : ℝ) : ℂ) := by
    unfold b a
    rw [show Complex.I * ((z/2:ℝ)*Complex.I) = -((z/2:ℝ):ℂ) by
      rw [mul_left_comm,Complex.I_mul_I,mul_neg_one]]
    push_cast
    have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
    ring
  have h3 : (1:ℂ)/(a:ℂ)^(1/2:ℂ) = ((√π/√t : ℝ) : ℂ) := by
    rw [← show ((1/2:ℝ):ℂ) = (1/2:ℂ) by norm_num,← Complex.ofReal_cpow ha.le,
      ← Real.sqrt_eq_rpow,show a = t/π from rfl,Real.sqrt_div ht.le]
    push_cast
    rw [one_div,inv_div]
  simp_rw [h1]
  rw [Complex.tsum_exp_neg_quadratic (by simpa using ha : 0 < (a : ℂ).re) b,h3]
  simp_rw [h2,← Complex.ofReal_exp]
  rw [← Complex.ofReal_tsum,← Complex.ofReal_mul,← tsum_mul_left]
  rfl

theorem series_image (ht : 0 < t) (z : ℝ) :
    series t z = ∑' n : ℤ, image t z n := by
  rw [← series_eq ht,transform ht,Complex.ofReal_re]

private theorem series_summable (ht : 0 < t) (z : ℝ) :
    Summable (fun n : ℕ => exp (-((n+1:ℝ)^2)*t) * mode (n+1) z) := by
  apply Summable.of_norm_bounded (summable_weight ht)
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ((abs_cos_le_one _).trans (by norm_num)) (exp_pos _).le

theorem reflected (ht : 0 < t) (x y : ℝ) :
    kernel t x y = (series t (x-y) + series t (x+y))/2 := by
  unfold kernel series
  rw [show ∀ a b : ℝ, (1 + 2*a + (1 + 2*b))/2 = 1+(a+b) by intros; ring,
    ← (series_summable ht (x-y)).tsum_add (series_summable ht (x+y))]
  congr 1
  apply tsum_congr
  intro n
  simp only [term,mode,mul_sub,mul_add,Real.cos_sub,Real.cos_add]
  ring

theorem positive (ht : 0 < t) (x y : ℝ) : 0 < kernel t x y := by
  have h (z : ℝ) : 0 < series t z := by
    rw [series_image ht]
    exact (summable_image ht z).tsum_pos (fun n => by unfold image; positivity)
      0 (by unfold image; positivity)
  rw [reflected ht]
  exact half_pos (add_pos (h _) (h _))

end PlacementProofs.CosineHeat
end
