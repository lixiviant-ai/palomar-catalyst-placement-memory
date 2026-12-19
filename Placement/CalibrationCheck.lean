module
public import Placement.CalibrationRow
public import Placement.CertifiedIntegral

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter CatalystPlacement
open scoped Topology
namespace PlacementProofs.Certificate

def feed (m : ℤ) : ℕ → ℤ
  | 2 => 4*m
  | 3 => -4*m
  | 4 => m
  | _ => 0

def rest (m : ℤ) (n : ℕ) (x : ℝ) : ℝ :=
  if n = 1 then x*(4*m+x*(-4*m+x*m))
  else if n = 2 then 4*m+x*(-4*m+x*m)
  else if n = 3 then -4*m+x*m
  else if n = 4 then m else 0

theorem rest_step (m : ℤ) (n : ℕ) (x : ℝ) (hn : 1 ≤ n) :
    rest m n x = feed m n + x*rest m (n+1) x := by
  by_cases h : n ≤ 4
  · interval_cases n <;> norm_num [rest,feed]
  · obtain ⟨k,rfl⟩ : ∃ k, n = k + 5 := ⟨n-5,by omega⟩
    simp [rest,feed]

/-- Each new row cancels the defect coming from the previous power.
The final carry counts the first omitted coefficient. -/
def loss (m : ℤ) (prev : Row) (n : ℕ) : List Row → ℤ
  | [] => prev.size
  | r :: rs => r.err prev n (feed m n) + loss m (r.up n) (n+1) rs

def poly (p q : ℝ → ℝ) (t : ℝ) : List Row → ℝ
  | [] => 0
  | r :: rs => r.val (p t) (q t) (log (1+exp (-t))) + weight t * poly p q t rs

def form (p q : ℝ → ℝ) (t : ℝ) := q t + log (1+exp (-t))*(p t-q t)

theorem weight_deriv (t : ℝ) :
    HasDerivAt weight (-weight t*(1-logistic 1 (0-t))) t := by
  have he : weight = fun r => 2 * (1 + exp r)⁻¹ := by
    ext r
    simp [weight,logistic]
  rw [he]
  have hd := (((hasDerivAt_id' t).exp.const_add 1).inv (by positivity)).const_mul 2
  convert hd using 1
  simp [logistic]
  field_simp
  ring

theorem weight_bounds (t : ℝ) (ht : 0 ≤ t) : weight t ∈ Icc (0:ℝ) 1 := by
  simp only [weight,logistic,zero_sub,neg_one_mul,neg_neg,mem_Icc]
  constructor
  · positivity
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [one_le_exp ht]

variable {p q : ℝ → ℝ}

theorem check (h : Backward 1 2 p q) (m : ℤ) (t : ℝ) (ht : 0 ≤ t)
    (rs : List Row) (prev : Row) (n : ℕ) (hn : 1 ≤ n) (hlen : 5 ≤ n + rs.length) :
    ∃ D, HasDerivAt (fun s => poly p q s rs) D t ∧
      |prev.val (p t) (q t) (log (1+exp (-t))) +
        2*(D-(n:ℝ)*(1-logistic 1 (0-t))*poly p q t rs) +
        rest m n (weight t)*form p q t| ≤ (loss m prev n rs : ℝ) := by
  induction rs generalizing prev n with
  | nil =>
    have hh : rest m n (weight t) = 0 := by
      simp only [List.length_nil] at hlen
      unfold rest
      split_ifs <;> first | rfl | omega
    refine ⟨0,hasDerivAt_const _ _,?_⟩
    obtain ⟨hp,hq,hv⟩ := bounds h t ht
    simpa only [poly,loss,mul_zero,sub_zero,zero_mul,add_zero,hh] using
      prev.size_bound hp hq hv
  | cons r rs ih =>
    simp only [List.length_cons] at hlen
    obtain ⟨d,hd,he⟩ := ih (r.up n) (n+1) (by omega) (by omega)
    obtain ⟨D,hD,hE⟩ := r.step prev n (feed m n) h t ht
    refine ⟨_,hD.add ((weight_deriv t).mul hd),?_⟩
    obtain ⟨hw,hw'⟩ := weight_bounds t ht
    have hx := (abs_add_le _ _).trans (add_le_add hE
      ((abs_mul (weight t) _).le.trans ((mul_le_of_le_one_left (abs_nonneg _)
        ((abs_of_nonneg hw).le.trans hw')).trans he)))
    rw [loss,Int.cast_add]
    apply le_trans _ hx
    apply le_of_eq
    congr 1
    rw [poly,rest_step m n _ hn]
    unfold form weight
    push_cast
    ring

end PlacementProofs.Certificate
