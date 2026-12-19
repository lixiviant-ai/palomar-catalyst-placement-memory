module
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace PlacementProofs

/- Positive-time fields can be taken in the algebra of continuous functions
on the closed vessel. The multiplication is pointwise. -/
variable {A : Type*} [CommRing A] [Algebra ℝ A]

def sourceA (δ : ℝ) (a b : A) : A := -(a + b) - δ • (a*b)
def sourceB (δ : ℝ) (a b : A) : A := a - 3*b + δ • (a*b - 2*b^2)

/-- The two net mass-action rates before subtracting equilibrium. -/
theorem mass_action (a b c δ : ℝ) :
    c * (1 - (1+δ*a)*(1+δ*b)) = δ*c*sourceA δ a b ∧
    c * ((1+δ*a)*(1+δ*b) + 1 - 2*(1+δ*b)^2) =
      δ*c*sourceB δ a b := by
  constructor <;> simp only [sourceA, sourceB, smul_eq_mul] <;> ring

theorem free_source (δ : ℝ) (a : A) :
    sourceA δ a 0 = -a ∧ sourceB δ a 0 = a := by
  simp [sourceA, sourceB]

/-- The three identities for a weak Neumann test of eigenvalue λ.
Use λ = 0 for the constant test and λ = 1 for any first harmonic.
The dotted fields are the time derivatives at the time being tested. -/
structure TestedAt (P : A →ₗ[ℝ] ℝ) (ev x y k ν δ : ℝ)
    (a b c da db dc : A) : Prop where
  first : P da = -x * ev * P a + P (c * sourceA δ a b)
  second : P db = -y * ev * P b + P (c * sourceB δ a b)
  third : P dc = -k * ev * P c + ν * P (c - c^2)

variable (P : A →ₗ[ℝ] ℝ)
variable {x y k ν δ : ℝ} {a b c da db dc : A}

theorem catalyst_mean (h : TestedAt P 0 x y k ν δ a b c da db dc)
    (h1 : P 1 = 1) :
    P dc = ν * (P c * (1 - P c) - P ((c - P c • (1:A))^2)) := by
  have hv : (c - P c • (1:A))^2 =
      c^2 - P c • c - P c • c + P c • (P c • (1:A)) := by
    simp only [Algebra.smul_def]
    ring
  rw [h.third, hv]
  simp only [map_add, map_sub, map_smul, h1, smul_eq_mul]
  ring

theorem catalyst_mode (h : TestedAt P 1 x y k ν δ a b c da db dc)
    (h1 : P 1 = 0) (m : ℝ) :
    P dc = (ν-k-2*ν*m)*P c - ν*P ((c - m • (1:A))^2) := by
  have hv : (c - m • (1:A))^2 = c^2 - m • c - m • c + m • (m • (1:A)) := by
    simp only [Algebra.smul_def]
    ring
  rw [h.third, hv]
  simp only [map_add, map_sub, map_smul, h1, smul_eq_mul]
  ring

/-- The injected mean has opposite signs in the two species. The remainders
are written in terms of the difference from free diffusion. -/
theorem mean_equations (h : TestedAt P 0 x y k ν δ a b c da db dc)
    (ψ : A) (r : ℝ) :
    let u := a - P a • (1:A) - r • ψ
    let v := b - P b • (1:A)
    P da = -P c * (P a + P b) - r * P (c*ψ) +
        P (c * (-(u+v) - δ • (a*b))) ∧
    P db = P c * (P a - 3*P b) + r * P (c*ψ) +
        P (c * (u-3*v + δ • (a*b-2*b^2))) := by
  intro u v
  have ha : c * sourceA δ a b =
      -(P a + P b) • c - r • (c*ψ) + c * (-(u+v) - δ • (a*b)) := by
    simp only [u,v,sourceA,Algebra.smul_def,map_neg,map_add]
    ring
  have hb : c * sourceB δ a b =
      (P a - 3*P b) • c + r • (c*ψ) + c * (u-3*v + δ • (a*b-2*b^2)) := by
    simp only [u,v,sourceB,Algebra.smul_def,map_sub,map_mul,map_ofNat]
    ring
  rw [h.first,h.second,ha,hb]
  simp only [map_add,map_sub,map_smul,smul_eq_mul]
  constructor <;> ring


/-- At the readout, split c = m + χ. The fluctuation χ acts on the
mean (u,v) through the linear reaction. The last two terms retain the
full nonlinear response, including the part independent of position. -/
def restA (m u v δ : ℝ) (a b c : A) : A :=
  (c - m • (1:A)) * (-(a-u • (1:A)) - (b-v • (1:A))) - δ • (c*(a*b))

def restB (m u v δ : ℝ) (a b c : A) : A :=
  (c - m • (1:A)) * ((a-u • (1:A)) - 3*(b-v • (1:A))) +
    δ • (c*(a*b-2*b^2))

theorem readout_equations (h : TestedAt P 1 x y k ν δ a b c da db dc)
    (h1 : P 1 = 0) (m u v : ℝ) :
    x * P a + P da = -m * (P a + P b) - (u+v)*P c + P (restA m u v δ a b c) ∧
    x * P b + P db = (x-y)*P b + m*(P a - 3*P b) +
        (u-3*v)*P c + P (restB m u v δ a b c) := by
  have ha : c * sourceA δ a b =
      -m • (a+b) - (u+v) • (c - m • (1:A)) + restA m u v δ a b c := by
    simp only [restA,sourceA,Algebra.smul_def,map_neg,map_add]
    ring
  have hb : c * sourceB δ a b =
      m • (a-3*b) + (u-3*v) • (c - m • (1:A)) + restB m u v δ a b c := by
    simp only [restB,sourceB,Algebra.smul_def,map_sub,map_mul,map_ofNat]
    ring
  have h3 : P (3*b) = 3 * P b := by
    rw [show (3:A)*b = b+b+b by ring, map_add, map_add]
    ring
  rw [h.first, h.second, ha, hb]
  simp only [map_add,map_sub,map_smul,h1,h3,smul_eq_mul]
  constructor <;> ring

theorem initial_slope (h : TestedAt P 0 x y k ν δ a 0 c da db dc)
    {ε : ℝ} {f : A} (hc : c = ε • f) :
    P da = -ε * P (f*a) ∧ P db = ε * P (f*a) := by
  rw [h.first,h.second,(free_source δ a).1,(free_source δ a).2,hc,
    mul_neg,smul_mul_assoc,map_neg,map_smul]
  simp only [smul_eq_mul]
  constructor <;> ring

end PlacementProofs




