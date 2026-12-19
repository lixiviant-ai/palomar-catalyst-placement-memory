module
public import Placement.Window
public import Placement.Geometry

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

abbrev Initial (Ω : Type*) := (Ω → ℝ) × ℝ

def admissible (V : System Ω) (T : ℝ) : Set (Initial Ω) :=
  {w | CappedSeed V.μ (exp (-(V.ν*T))) w.1 ∧ w.2 ∈ Ioc 0 V.δ₀}

def overlap (V : System Ω) (w : Initial Ω) := ∫ x, w.1 x * V.ψ x ∂V.μ

theorem overlap_bound {V : System Ω} {T : ℝ} {w : Initial Ω}
    (hw : w ∈ admissible V T) : |overlap V w| ≤ ‖V.ψ‖ := by
  obtain ⟨⟨hi,hp,hm⟩,_⟩ := hw
  unfold overlap
  rw [← Real.norm_eq_abs]
  have h := hi.mul_const ‖V.ψ‖
  have hb : ∀ᵐ x ∂V.μ, ‖w.1 x * V.ψ x‖ ≤ w.1 x * ‖V.ψ‖ := by
    filter_upwards [hp] with x hx
    rw [norm_mul,Real.norm_eq_abs (w.1 x),abs_of_nonneg hx.1]
    exact mul_le_mul_of_nonneg_left (V.ψ.norm_coe_le_norm x) hx.1
  have hs := norm_integral_le_of_norm_le h hb
  simpa only [integral_mul_const,hm,one_mul] using hs

/-- Coordinates and traces of a solution; all observations are computed
from these fields, not supplied as independent numbers. -/
structure Fields (Ω : Type*) [TopologicalSpace Ω] where
  a : ℝ → C(Ω,ℝ)
  b : ℝ → C(Ω,ℝ)
  c : ℝ → C(Ω,ℝ)
  H : ℝ → Ω → ℝ
  m : ℝ → ℝ
  z : ℝ → ℝ

structure Family (V : System Ω) where
  T : ℕ → ℝ
  k : ℕ → ℝ
  time : ∀ i, 0 < T i
  rate : ∀ i, 0 < k i
  grows : Tendsto T atTop atTop
  fields : ℕ → Initial Ω → Fields Ω
  experiment : ∀ i w, w ∈ admissible V (T i) →
    let u := fields i w
    Experiment V.μ V.n V.C V.M V.ν V.x V.y (T i) (k i) w.2 (overlap V w)
      V.L V.P V.ψ u.a u.b u.c u.H u.m u.z
  mild : ∀ i w, w ∈ admissible V (T i) →
    let u := fields i w
    SubstrateMild V.μ V.S V.M V.x V.y w.2 (T i) V.ψ u.a u.b u.c
  regular : ∀ i w, w ∈ admissible V (T i) → ContinuousOn (fields i w).c (Ioc 0 (T i))

namespace Family
variable {V : System Ω} (b : Family V)

def seeds (i : ℕ) := admissible V (b.T i)
def fixed (δ : ℝ) (i : ℕ) := {w ∈ b.seeds i | w.2 = δ}
def output (i : ℕ) (w : Initial Ω) := reading V.μ V.ψ V.x (b.fields i w).a (b.T i)

def trace (h : Mixing b.T b.k) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {w : ℕ → Initial Ω} (hw : ∀ i, w i ∈ b.seeds (φ i)) : Series V where
  T := b.T ∘ φ
  k := b.k ∘ φ
  δ i := (w i).2
  f i := overlap V (w i)
  a i := (b.fields (φ i) (w i)).a
  b i := (b.fields (φ i) (w i)).b
  c i := (b.fields (φ i) (w i)).c
  H i := (b.fields (φ i) (w i)).H
  m i := (b.fields (φ i) (w i)).m
  z i := (b.fields (φ i) (w i)).z
  time i := b.time _
  rate i := b.rate _
  size i := by rw [abs_of_pos (hw i).2.1]; exact (hw i).2.2
  overlap i := overlap_bound (hw i)
  grows := b.grows.comp hφ.tendsto_atTop
  mixing := Tendsto.comp h hφ.tendsto_atTop
  experiment i := b.experiment _ _ (hw i)
  mild i := b.mild _ _ (hw i)
  regular i := b.regular _ _ (hw i)

/-- Both regimes, uniformly over the capped profiles and all allowed
contrasts. The mixing rate can cross the cutoff infinitely often. -/
theorem uniform_expansion :
    WindowExpansion V.ν (V.x-V.ν) (sub_nonneg.mpr V.order) b.T b.k b.seeds
      b.output (Series.baseline V) (overlap V) := by
  apply windowExpansion_of_sequences b.time b.rate
  · intro h φ hφ w hw hreg
    exact (b.trace h hφ hw).collapse (fun i => (hreg i).imp_left sub_neg.mp)
  · intro h hΔ φ hφ w hw hcut
    rw [sub_add_cancel]
    exact (b.trace h hφ hw).expansion (sub_nonneg.mp hΔ) hcut

theorem uniform_overlap :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop, ∀ w ∈ b.seeds i, overlap V w ^ 2 ≤ B := by
  refine ⟨1+‖V.ψ‖^2,by positivity,Eventually.of_forall fun i w hw => ?_⟩
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (overlap_bound hw) 2).trans
    (le_add_of_nonneg_left zero_le_one)

end Family
end PlacementProofs
