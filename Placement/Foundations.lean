module
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Linarith

@[expose] public section


namespace ShapeTangent
noncomputable section

def F (c p q : ℝ → ℝ) (t : ℝ) := -c t * (p t + q t)
def G (d : ℝ) (c p q : ℝ → ℝ) (t : ℝ) :=
  c t * (p t - 3 * q t) - d * q t

/-- Differentiate the two homogeneous scaled amplitudes. -/
theorem forced {c p q : ℝ → ℝ} {d ν t : ℝ}
    (hc : HasDerivAt c (ν * c t * (1 - c t)) t)
    (hp : HasDerivAt p (F c p q t) t)
    (hq : HasDerivAt q (G d c p q t) t) :
    HasDerivAt (F c p q)
      (-c t * (F c p q t + G d c p q t) -
        ν * c t * (1 - c t) * (p t + q t)) t ∧
    HasDerivAt (G d c p q)
      (c t * (F c p q t - 3 * G d c p q t) - d * G d c p q t +
        ν * c t * (1 - c t) * (p t - 3 * q t)) t := by
  constructor
  · convert hc.neg.mul (hp.add hq) using 1 <;> try rfl
    · simp only [Pi.add_apply, Pi.neg_apply]
      ring
  · convert (hc.mul (hp.sub (hq.const_mul 3))).sub (hq.const_mul d) using 1 <;> try rfl
    · simp only [Pi.sub_apply]
      ring

end
end ShapeTangent


namespace ShapeTangent
noncomputable section

/-- A negative tangent with controlled quadratic error separates two profiles. -/
theorem separated {L ν p q B η R0 Rη : ℝ} (hL : 0 < L) (hν : 0 < ν)
    (hp : 0 < p) (hq : 0 ≤ q) (he : 0 < η)
    (hs : B * η ≤ L * (p + q) / (4 * ν) / 2)
    (ha : |Rη - R0 + η * (L * (p + q) / (4 * ν))| ≤ B * η^2) :
    Rη < R0 := by
  have hD := div_pos (mul_pos hL (add_pos_of_pos_of_nonneg hp hq))
    (mul_pos (by norm_num : (0:ℝ) < 4) hν)
  linarith only [(abs_le.mp ha).2, mul_le_mul_of_nonneg_left hs he.le, mul_pos he hD]

end
end ShapeTangent


namespace PlacementScale

theorem fixed {μ A C γ k : ℝ} (hk : 0 < k) :
    μ*A/k < γ/k + μ*C/k ↔ μ*(A-C) < γ := by
  rw [← add_div, div_lt_div_iff_of_pos_right hk, mul_sub]
  constructor <;> intro h <;> linarith

theorem lengthSquared {L π A C γ : ℝ} (hL : 0 < L) (hg : 0 < γ) :
    π^2/L^2*(A-C) < γ ↔ π^2*(A-C)/γ < L^2 := by
  rw [div_mul_eq_mul_div, div_lt_iff₀ (pow_pos hL 2), div_lt_iff₀ hg, mul_comm γ]
end PlacementScale

namespace ReturnKernel

def J (w : ℝ × ℝ) : ℝ × ℝ := (-w.1-w.2, w.1-3*w.2)
def shift (w : ℝ × ℝ) : ℝ × ℝ := ((J w).1 + 2*w.1, (J w).2 + 2*w.2)

theorem nilpotent (w : ℝ × ℝ) : shift (shift w) = (0,0) := by
  apply Prod.ext <;> simp [shift,J] <;> ring

theorem kernel (v : ℝ) :
    J (J (1,0) + v • shift (J (1,0))) = (4*v,4*(v-1)) := by
  apply Prod.ext <;> simp [shift,J] <;> ring

theorem positive {v p q : ℝ} (hv : 0 < v) (hp : q < p) (hq : 0 ≤ q) :
    0 < v*(p-q)+q :=
  add_pos_of_pos_of_nonneg (mul_pos hv (sub_pos.mpr hp)) hq

end ReturnKernel

