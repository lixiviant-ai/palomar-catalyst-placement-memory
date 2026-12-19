module
public import Placement.LocalMild
public import Placement.MildGenerator

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace PlacementProofs.LocalMild

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  {A B C : ℝ → C(Ω,ℝ)} {δ k t T : ℝ}

def rescale (δ : ℝ) (A : ℝ → C(Ω,ℝ)) (t : ℝ) := δ⁻¹ • (A t - 1)

omit [CompactSpace Ω] in
theorem recover (hδ : 0 < δ) (A : ℝ → C(Ω,ℝ)) (t : ℝ) :
    1 + δ • rescale δ A t = A t := by
  rw [rescale,smul_inv_smul₀ hδ.ne',add_sub_cancel]

omit [CompactSpace Ω] in
theorem recover_point (hδ : 0 < δ) (A : ℝ → C(Ω,ℝ)) (t : ℝ) (z : Ω) :
    1 + δ * rescale δ A t z = A t z := by
  simpa using congrArg (fun v : C(Ω,ℝ) => v z) (recover hδ A t)

omit [CompactSpace Ω] in
theorem rescale_positive (hδ : 0 < δ) (hb : ∀ z, 0 ≤ B t z) (z : Ω) :
    0 ≤ 1 + δ * rescale δ B t z := by
  rw [recover_point hδ]
  exact hb z

omit [CompactSpace Ω] in
theorem rescale_continuous (δ : ℝ) (ha : ContinuousOn A (Icc 0 T)) :
    ContinuousOn (rescale δ A) (Icc 0 T) :=
  (continuousOn_const (c := δ⁻¹)).smul (ha.sub (continuousOn_const (c := (1:C(Ω,ℝ)))))

omit [CompactSpace Ω] in
private theorem rescale_force (hδ : 0 < δ) (ν : ℝ) (A B C : ℝ → C(Ω,ℝ)) (t : ℝ) :
    δ⁻¹ • (force ν (A t,B t,C t)).1 = C t * sourceA δ (rescale δ A t) (rescale δ B t) ∧
    δ⁻¹ • (force ν (A t,B t,C t)).2.1 = C t * sourceB δ (rescale δ A t) (rescale δ B t) := by
  have h (a b c : C(Ω,ℝ)) :
      (force ν (1+δ • a,1+δ • b,c)).1 = δ • (c*sourceA δ a b) ∧
      (force ν (1+δ • a,1+δ • b,c)).2.1 = δ • (c*sourceB δ a b) := by
    constructor <;> simp only [force,sourceA,sourceB,Algebra.smul_def] <;> ring
  obtain ⟨ha,hb⟩ := h (rescale δ A t) (rescale δ B t) (C t)
  rw [recover hδ,recover hδ] at ha hb
  rw [ha,hb,inv_smul_smul₀ hδ.ne',inv_smul_smul₀ hδ.ne']
  exact ⟨rfl,rfl⟩

variable [MeasurableSpace Ω] [BorelSpace Ω] {V : System Ω} {R : HeatFlow V}

theorem rescale_initial (hδ : 0 < δ) (ha : A 0 = 1 + δ • V.ψ) (hb : B 0 = 1) :
    rescale δ A 0 = V.ψ ∧ rescale δ B 0 = 0 := by
  simp [rescale,ha,hb,inv_smul_smul₀ hδ.ne']

theorem rescale_regular (hL : R.GeneratorLaw) (ha : R.regular (A t)) (δ : ℝ) :
    R.regular (rescale δ A t) ∧ V.L (rescale δ A t) = δ⁻¹ • V.L (A t) := by
  simpa only [one_smul,rescale] using hL.affine ha δ⁻¹ 1

theorem rescale_dynamics (hL : R.GeneratorLaw) (hδ : 0 < δ)
    (ha : R.regular (A t)) (hb : R.regular (B t)) (hc : R.regular (C t))
    (hdA : HasDerivAt A (V.x • V.L (A t) + (force V.ν (A t,B t,C t)).1) t)
    (hdB : HasDerivAt B (V.y • V.L (B t) + (force V.ν (A t,B t,C t)).2.1) t)
    (hdC : HasDerivAt C (k • V.L (C t) + (force V.ν (A t,B t,C t)).2.2) t) :
    R.regular (rescale δ A t) ∧ R.regular (rescale δ B t) ∧ R.regular (C t) ∧
    Dynamics V.L V.x V.y k V.ν δ t (rescale δ A) (rescale δ B) C := by
  obtain ⟨hra,hLa⟩ := rescale_regular hL ha δ
  obtain ⟨hrb,hLb⟩ := rescale_regular hL hb δ
  obtain ⟨hF,hG⟩ := rescale_force hδ V.ν A B C t
  refine ⟨hra,hrb,hc,?_,?_,?_⟩
  · rw [hLa,← hF,smul_comm V.x,← smul_add]
    exact (hdA.sub_const 1).const_smul δ⁻¹
  · rw [hLb,← hG,smul_comm V.y,← smul_add]
    exact (hdB.sub_const 1).const_smul δ⁻¹
  · simpa only [force,sq] using hdC

/-- Express the normalized output entirely in terms of the physical
concentration. Centering of the harmonic eliminates the equilibrium term. -/
theorem rescale_reading (V : System Ω) (hδ : 0 < δ) (A : ℝ → C(Ω,ℝ)) (t : ℝ) :
    reading V.μ V.ψ V.x (rescale δ A) t =
      exp (V.x*t)*(∫ z, A t z * V.ψ z ∂V.μ)/δ := by
  rw [reading,rescale,map_smul,map_sub,V.centered,sub_zero,smul_eq_mul]
  change exp (V.x*t)*(δ⁻¹*(∫ z, A t z * V.ψ z ∂V.μ)) = _
  field_simp

theorem rescale_reading_shift (V : System Ω) (δ : ℝ) (A : ℝ → C(Ω,ℝ)) (t : ℝ) :
    reading V.μ V.ψ V.x (rescale δ A) t =
      exp (V.x*t)/δ * (∫ z, (A t z - 1) * V.ψ z ∂V.μ) := by
  rw [reading,rescale,map_smul,smul_eq_mul]
  change exp (V.x*t)*(δ⁻¹*(∫ z, (A t z - 1) * V.ψ z ∂V.μ)) = _
  ring

end PlacementProofs.LocalMild
end
