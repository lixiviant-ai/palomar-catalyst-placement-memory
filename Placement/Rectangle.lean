module
public import Placement.BoxResults

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.IntervalBasis
open CatalystPlacement ProductBasis

abbrev Square := Ω × Ω
abbrev area := μ.prod μ

def rect {r : ℝ} (hr : 1 ≤ r) := BoxFlow.interval.product BoxFlow.interval le_rfl hr

theorem rect_action {r : ℝ} (hr : 1 ≤ r) (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    (rect hr).S t (tensor (axis.mode n) (axis.mode m)) =
      exp (-((n:ℝ)^2+r*(m:ℝ)^2)*t) • tensor (axis.mode n) (axis.mode m) := by
  have h := (rect hr).spectral.modes t ht (n,m)
  change _ = exp (-(1*(n:ℝ)^2+r*(m:ℝ)^2)*t) • _ at h
  rw [one_mul] at h
  exact h

theorem axis_right (n : ℕ) : axis.mode n = (if n = 0 then 1 else √2 : ℝ) • mode n := rfl

theorem rectangle_model {x y ν δ r : ℝ} (hx : 0 < x) (hy : x ≤ y) (hν : 0 < ν)
    (hδ : 0 < δ) (hcap : δ ≤ 1/√2) (hr : 1 ≤ r) :
    ∃ V : Vessel (unitInterval × unitInterval), V.μ = volume.prod volume ∧
      (∀ z, V.ψ z = √2 * cos (π*z.1.val)) ∧ V.x = x ∧ V.y = y ∧ V.ν = ν ∧ V.δ₀ = δ ∧
      ∃ H : Heat V, (∀ t ≥ 0, ∀ n m : ℕ, ∀ v : C(unitInterval × unitInterval,ℝ),
        (∀ z, v z = cos ((n:ℝ)*π*z.1.val)*cos ((m:ℝ)*π*z.2.val)) →
        H.S t v = exp (-((n:ℝ)^2+r*(m:ℝ)^2)*t) • v) ∧
        ∀ T k : ℕ → ℝ, (∀ i, 0 < T i) → (∀ i, 0 < k i) → Tendsto T atTop atTop →
          ∃ b : Trials H, b.T = T ∧ b.k = k := by
  let A := rect hr
  have h0 : axis.mode 0 = 1 := axis.constant
  have one : tensor (1:C(Ω,ℝ)) (1:C(Ω,ℝ)) = 1 := by ext; simp [tensor_apply]
  have hv : moment area (tensor ψ (1:C(Ω,ℝ))) 1 = 0 := by
    have h := tensor_moment (μ := μ) (ν := μ) ψ 1 1 1
    rw [one,centered,zero_mul] at h
    exact h
  have hz : (∫ z, tensor ψ (1:C(Ω,ℝ)) z ∂area) = 0 := by simpa [moment] using hv
  have hu : moment area (tensor ψ (1:C(Ω,ℝ))) (tensor ψ 1) = 1 := by
    rw [tensor_moment,unit,moment_one,one_mul]
  have hp (t : ℝ) (ht : 0 ≤ t) :
      A.S t (tensor ψ (1:C(Ω,ℝ))) = exp (-t) • tensor ψ 1 := by
    simpa [h0,axis_one] using rect_action hr t ht 1 0
  have hi (z : Square) : 0 ≤ 1+δ*tensor ψ (1:C(Ω,ℝ)) z := by
    simpa [tensor_apply] using (contrast δ hδ.le).2 hcap z.1
  obtain ⟨V,hμ,hψ,hx',hy',hν',hδ',H,hS,hT⟩ :=
    A.trials hx hy hν hδ _ hi hz hu hp
  refine ⟨V,hμ,?_,hx',hy',hν',hδ',H,?_,hT⟩
  · intro z
    rw [hψ]
    simp [tensor_apply,ψ,mode_apply]
  intro t ht n m v hv
  let a := fun i : ℕ => if i = 0 then 1 else √2
  have hne (i : ℕ) : a i ≠ 0 := by unfold a; split <;> positivity
  have he : tensor (axis.mode n) (axis.mode m) = (a n * a m) • v := by
    ext z
    rw [tensor_apply,axis_right,axis_right,ContinuousMap.smul_apply,ContinuousMap.smul_apply,
      ContinuousMap.smul_apply,hv]
    simp only [smul_eq_mul,mode_apply,a]
    ring
  have ha := rect_action hr t ht n m
  rw [he,map_smul,smul_comm] at ha
  rw [hS]
  exact (smul_right_injective _ (mul_ne_zero (hne n) (hne m))) ha

end PlacementProofs.IntervalBasis
