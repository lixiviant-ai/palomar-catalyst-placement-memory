module
public import Placement.Values
public import Placement.Kernel

@[expose] public section
noncomputable section
open Real Set
namespace PlacementProofs.Certificate

structure Row where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Row.val (r : Row) (p q v : ℝ) :=
  p*((r.a:ℝ)+v*r.c)+q*((r.b:ℝ)+v*r.d)

def Row.up (r : Row) (n : ℕ) : Row :=
  ⟨((n:ℤ)-1)*r.a+r.b-r.c,-r.a+((n:ℤ)-3)*r.b-r.d,
    ((n:ℤ)-1)*r.c+r.d,-r.c+((n:ℤ)-3)*r.d⟩

def Row.size (r : Row) : ℤ := |r.a|+|r.b|+|r.c|+|r.d|

def Row.err (r prev : Row) (n : ℕ) (j : ℤ) : ℤ :=
  (⟨prev.a-2*(n:ℤ)*r.a,prev.b+j-2*((n:ℤ)+2)*r.b,
    prev.c+j-2*(n:ℤ)*r.c,prev.d-j-2*((n:ℤ)+2)*r.d⟩ : Row).size

theorem bounds {p q : ℝ → ℝ} (h : CatalystPlacement.Backward 1 2 p q)
    (t : ℝ) (ht : 0 ≤ t) :
    p t ∈ Icc 0 1 ∧ q t ∈ Icc 0 1 ∧ log (1+exp (-t)) ∈ Icc 0 1 := by
  have hh : Adjoint (fun s => gate 1 (0-s)) p q 2 := h
  obtain ⟨hq,hqp,hp⟩ := adjoint_cone (by norm_num : (0:ℝ) ≤ 2)
    (fun s _ => ⟨(gate_bounds 1 (0-s)).1,(gate_bounds 1 (0-s)).2.le⟩) hh ht
  refine ⟨⟨hq.trans hqp.le,hp⟩,⟨hq,hqp.le.trans hp⟩,
    log_nonneg (le_add_of_nonneg_right (exp_pos _).le),?_⟩
  exact (log_le_sub_one_of_pos (by positivity : 0 < 1+exp (-t))).trans
    (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)])

theorem Row.size_bound (r : Row) {p q v : ℝ} (hp : p ∈ Icc 0 1)
    (hq : q ∈ Icc 0 1) (hv : v ∈ Icc 0 1) : |r.val p q v| ≤ (r.size:ℝ) := by
  have aux (x a b : ℝ) (hx : x ∈ Icc 0 1) :
      |x*(a+v*b)| ≤ |a|+|b| := by
    rw [abs_mul,abs_of_nonneg hx.1]
    apply (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hv.1]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hv.2)
  unfold val size
  push_cast
  apply (abs_add_le _ _).trans
  exact (add_le_add (aux p _ _ hp) (aux q _ _ hq)).trans_eq (by ring)

private lemma log_deriv (t : ℝ) :
    HasDerivAt (fun s => log (1+exp (-s))) (-CatalystPlacement.logistic 1 (0-t)) t := by
  convert (((hasDerivAt_id' t).neg.exp).const_add 1).log (by positivity) using 1
  simp only [CatalystPlacement.logistic,zero_sub,neg_mul,one_mul,neg_neg,Pi.neg_apply]
  rw [exp_neg]
  field_simp
  ring

theorem Row.step (r prev : Row) (n : ℕ) (j : ℤ) {p q : ℝ → ℝ}
    (h : CatalystPlacement.Backward 1 2 p q) (t : ℝ) (ht : 0 ≤ t) :
    let z := CatalystPlacement.logistic 1 (0-t)
    let v := log (1+exp (-t))
    ∃ D, HasDerivAt (fun s => r.val (p s) (q s) (log (1+exp (-s)))) D t ∧
      |prev.val (p t) (q t) v + 2*(D-(n:ℝ)*(1-z)*r.val (p t) (q t) v) +
        (j:ℝ)*(q t + v*(p t-q t)) - 2*z*(r.up n).val (p t) (q t) v| ≤ (r.err prev n j : ℝ) := by
  intro z v
  have hv := log_deriv t
  have hp := (h.2.2.1 t ht).mul ((hv.mul_const (r.c:ℝ)).const_add (r.a:ℝ))
  have hq := (h.2.2.2 t ht).mul ((hv.mul_const (r.d:ℝ)).const_add (r.b:ℝ))
  refine ⟨_,hp.add hq,?_⟩
  obtain ⟨hp',hq',hv'⟩ := bounds h t ht
  let e : Row := ⟨prev.a-2*(n:ℤ)*r.a,prev.b+j-2*((n:ℤ)+2)*r.b,
    prev.c+j-2*(n:ℤ)*r.c,prev.d-j-2*((n:ℤ)+2)*r.d⟩
  apply le_trans _ (e.size_bound hp' hq' hv')
  apply le_of_eq
  congr 1
  simp only [val,up,e,z,v]
  push_cast
  ring

end PlacementProofs.Certificate
end
