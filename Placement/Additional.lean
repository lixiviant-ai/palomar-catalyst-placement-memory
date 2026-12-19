module
public import Placement.SquareTrial
public import Placement.SeriesReference
public import Placement.EqualRates
public import Placement.Detection

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter CatalystPlacement
open scoped Topology
namespace PlacementProofs

theorem unequal_reference {ν d ρ : ℝ} {f : ℝ → ℝ × ℝ}
    (hν : 0 < ν) (hd : 0 < d) (hr : (1-ρ)^2 = d*ρ) (hf : Reference ν d f) :
    (f 0).1 = (2:ℝ)^(-((1+ρ)/ν)) *
      ordinaryHypergeometric (-((1-ρ)/ν)) (-((1-ρ)/ν)) (d/ν) ((1:ℝ)/2) := by
  rw [reference_unique hν hd.le hf.2 hf.1,gauss_baseline hν hd hr]

theorem equal_reference_value {ν : ℝ} {f : ℝ → ℝ × ℝ}
    (hν : 0 < ν) (hf : Reference ν 0 f) :
    (f 0).1 = exp (-2*(log 2/ν))*(1+log 2/ν) := by
  rw [reference_unique hν le_rfl hf.2 hf.1,equal_baseline hν]

theorem equal_return {ν : ℝ} {p q : ℝ → ℝ}
    (hν : 0 < ν) (h : Backward ν 0 p q) (x : ℝ) :
    kernel ν x (x-ν) p q =
      4*(log 2/ν)*exp (-2*(log 2/ν))*((log 2-1/2)/ν) := by
  rw [kernel_eq le_rfl h,equal_kernel hν]
  norm_num [exposure]

theorem interval_layers {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    let allowed := fun f : ℝ → ℝ => IntervalIntegrable f volume 0 1 ∧
      (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x ∧ f x ≤ ε⁻¹) ∧ (∫ x in (0:ℝ)..1, f x) = 1
    let coef := fun f : ℝ → ℝ => ∫ x in (0:ℝ)..1, f x * (√2*cos (π*x))
    let layer := {x : ℝ | x ≤ ε}.indicator (fun _ => ε⁻¹)
    let bound := √2*sin (π*ε)/(π*ε)
    (∀ f, allowed f → |coef f| ≤ bound) ∧ (allowed layer ∧ coef layer = bound) ∧
      (allowed (fun x => layer (1-x)) ∧ coef (fun x => layer (1-x)) = -bound) := by
  exact interval_extremizers he he'

theorem midpoint_rule {N i j k l : ℕ}
    (hi : i ≤ N) (hj : j ≤ N) (hk : k ≤ N) (hl : l ≤ N) :
    let m := 3*N+1
    let u := fun (a : ℕ) (x : ℝ) => cos ((a:ℝ)*π*x)
    let g := fun x => u i x*(u j x*(u k x*u l x))
    (∑ r ∈ Finset.range m, g ((2*(r:ℝ)+1)/(2*m))) = m * ∫ x in (0:ℝ)..1, g x := by
  exact Quadrature.midpoint_cubic hi hj hk hl

open IntervalBasis in
theorem square_reading {x y ν δ a : ℝ}
    (hx : 0 < x) (hy : x ≤ y) (hν : 0 < ν) (hfast : ν ≤ x)
    (hδ : 0 < δ) (hcap : δ ≤ 1/√2)
    (ha : 0 < a) (ha' : a < 1/(2*√2))
    {T k : ℕ → ℝ} (ht : ∀ i, 0 < T i) (hk : ∀ i, 0 < k i)
    (hg : Tendsto T atTop atTop) (hm : Tendsto (fun i => k i*T i) atTop atTop)
    (hcut : ∀ᶠ i in atTop, k i ≤ x-ν+ν/2) :
    ∃ u v : C(unitInterval × unitInterval,ℝ),
      (∀ z, u z = √2*cos (π*z.1.val)) ∧ (∀ z, v z = √2*cos (π*z.2.val)) ∧
      ∃ (V : Vessel (unitInterval × unitInterval)) (H : Heat V) (b : Trials H) (p q : ℝ → ℝ),
      V.μ = volume.prod volume ∧ V.ψ = u ∧ V.x = x ∧ V.y = y ∧ V.ν = ν ∧ V.δ₀ = δ ∧
      b.T = T ∧ b.k = k ∧ Backward ν (y-x) p q ∧
      (∀ᶠ i in atTop, 0 < kernel ν x (k i) p q) ∧
      (∀ᶠ i in atTop, (⇑(1+a • (u+v)),δ) ∈ seeds V (T i)) ∧
      Tendsto (fun i => (exp (x*T i) *
        (∫ z, (b.u i (⇑(1+a • (u+v)),δ)).a (T i) z * v z ∂(volume.prod volume)) -
        a^2 * kernel ν x (k i) p q * scale (x-ν) (T i) (k i)) /
        (1+scale (x-ν) (T i) (k i))) atTop (𝓝 0) := by
  exact ⟨horizontal,vertical,horizontal_apply,vertical_apply,
    square_trial hx hy hν hfast hδ hcap ha ha' ht hk hg hm hcut⟩

end PlacementProofs
