module
public import Placement.PublicTied
public import Placement.Rectangle

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter CatalystPlacement
open scoped Topology
namespace PlacementProofs.IntervalBasis
open ProductBasis

def horizontal := tensor ψ (1 : C(Ω,ℝ))
def vertical := tensor (1 : C(Ω,ℝ)) ψ
def bias (a : ℝ) : C(Square,ℝ) := 1 + a • (horizontal + vertical)

theorem horizontal_apply (z : Square) : horizontal z = √2*cos (π*z.1.val) := by
  simp [horizontal,tensor_apply,ψ,mode_apply]

theorem vertical_apply (z : Square) : vertical z = √2*cos (π*z.2.val) := by
  simp [vertical,tensor_apply,ψ,mode_apply]

theorem square_axes :
    moment area horizontal 1 = 0 ∧ moment area vertical 1 = 0 ∧
    moment area horizontal horizontal = 1 ∧ moment area vertical vertical = 1 ∧
    moment area horizontal vertical = 0 ∧ moment area vertical horizontal = 0 := by
  have h1 : tensor (1:C(Ω,ℝ)) (1:C(Ω,ℝ)) = 1 := by ext; simp [tensor_apply]
  have hs : moment μ 1 ψ = 0 := by simpa [moment] using centered
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [← h1,horizontal,tensor_moment,centered,zero_mul]
  · rw [← h1,vertical,tensor_moment,centered,mul_zero]
  · rw [horizontal,tensor_moment,unit,moment_one,one_mul]
  · rw [vertical,tensor_moment,unit,moment_one,one_mul]
  · rw [horizontal,vertical,tensor_moment,centered,zero_mul]
  · rw [horizontal,vertical,tensor_moment,centered,mul_zero]

theorem bias_seed {a ε : ℝ} (ha : 0 < a) (ha' : a < 1/(2*√2))
    (he : 0 < ε) (he' : ε ≤ 1/2) :
    CappedSeed area ε (bias a) ∧
    (∫ z, bias a z * horizontal z ∂area) = a ∧
    (∫ z, bias a z * vertical z ∂area) = a := by
  obtain ⟨hx,hy,hxx,hyy,hxy,hyx⟩ := square_axes
  have hx' : moment area 1 horizontal = 0 := by simpa [moment] using hx
  have hy' : moment area 1 vertical = 0 := by simpa [moment] using hy
  have hnorm : ‖a • (horizontal + vertical)‖ ≤ 1 := by
    have h₁ : ‖horizontal‖ ≤ √2 := by
      rw [← psi_norm]
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro z
      simpa [horizontal,tensor_apply] using ψ.norm_coe_le_norm z.1
    have h₂ : ‖vertical‖ ≤ √2 := by
      rw [← psi_norm]
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro z
      simpa [vertical,tensor_apply] using ψ.norm_coe_le_norm z.2
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) ha.le).trans
    exact (mul_le_mul_of_nonneg_left
      (by linarith : ‖horizontal‖ + ‖vertical‖ ≤ 2*√2) ha.le).trans
      ((lt_div_iff₀ (by positivity : 0 < 2*√2)).mp ha').le
  refine ⟨⟨field_integrable area _, Eventually.of_forall fun x => ?_, ?_⟩,?_,?_⟩
  · have h := ((a • (horizontal + vertical)).norm_coe_le_norm x).trans hnorm
    rw [Real.norm_eq_abs,abs_le] at h
    have hε : 2 ≤ ε⁻¹ := by rw [← one_div,le_div_iff₀ he]; linarith
    simp only [bias,ContinuousMap.add_apply,ContinuousMap.one_apply] at *
    constructor <;> linarith
  · have h : moment area 1 (bias a) = 1 := by simp [bias,moment_one,hx',hy']
    simpa [moment] using h
  · change moment area horizontal (bias a) = a
    simp [bias,hx,hxx,hxy]
  · change moment area vertical (bias a) = a
    simp [bias,hy,hyy,hyx]

theorem cross_axis {V : Vessel Square} {H : Heat V} (b : Trials H)
    (hμ : V.μ = area) (hψ : V.ψ = horizontal)
    (heig : ∀ t ≥ 0, H.S t vertical = exp (-t) • vertical)
    {a δ : ℝ} (ha : 0 < a) (ha' : a < 1/(2*√2)) (hδ : δ ∈ Ioc 0 V.δ₀)
    {p q : ℝ → ℝ} (h : Backward V.ν (V.y-V.x) p q) (hν : V.ν ≤ V.x)
    (hm : Tendsto (fun i => b.k i*b.T i) atTop atTop)
    (hcut : ∀ᶠ i in atTop, b.k i ≤ V.x-V.ν+V.ν/2) :
    (∀ᶠ i in atTop, (⇑(bias a),δ) ∈ seeds V (b.T i)) ∧
    Tendsto (fun i => (exp (V.x*b.T i) *
      (∫ z, (b.u i (⇑(bias a),δ)).a (b.T i) z * vertical z ∂area) -
      a^2 * kernel V.ν V.x (b.k i) p q * scale (V.x-V.ν) (b.T i) (b.k i)) /
      (1+scale (V.x-V.ν) (b.T i) (b.k i))) atTop (𝓝 0) := by
  have hz : (∫ z, V.ψ z * vertical z ∂V.μ) = 0 := by
    rw [hμ,hψ]
    exact square_axes.2.2.2.2.2
  have hε : Tendsto (fun i => exp (-(V.ν*b.T i))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (b.grows.const_mul_atTop V.growth)
  have hw : ∀ᶠ i in atTop, (⇑(bias a),δ) ∈ seeds V (b.T i) := by
    filter_upwards [hε.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi
    refine ⟨?_,hδ⟩
    rw [hμ]
    exact (bias_seed ha ha' (exp_pos _) (le_of_lt hi)).1
  refine ⟨hw,(tied_off_diagonal b heig hz h hν hm (fun _ => (⇑(bias a),δ)) hw hcut).congr
    (fun i => ?_)⟩
  obtain ⟨_,h₁,h₂⟩ := bias_seed ha ha' (by norm_num : (0:ℝ) < 1/2) le_rfl
  dsimp only
  rw [hμ,hψ,h₁,h₂]
  ring

/-- A concrete square with horizontal initial contrast and vertical
readout. For the single seed displayed here, the direct term is zero
and the two measured overlaps both equal a. -/
theorem square_trial {x y ν δ a : ℝ}
    (hx : 0 < x) (hy : x ≤ y) (hν : 0 < ν) (hfast : ν ≤ x)
    (hδ : 0 < δ) (hcap : δ ≤ 1/√2)
    (ha : 0 < a) (ha' : a < 1/(2*√2))
    {T k : ℕ → ℝ} (ht : ∀ i, 0 < T i) (hk : ∀ i, 0 < k i)
    (hg : Tendsto T atTop atTop) (hm : Tendsto (fun i => k i*T i) atTop atTop)
    (hcut : ∀ᶠ i in atTop, k i ≤ x-ν+ν/2) :
    ∃ (V : Vessel Square) (H : Heat V) (b : Trials H) (p q : ℝ → ℝ),
      V.μ = area ∧ V.ψ = horizontal ∧ V.x = x ∧ V.y = y ∧ V.ν = ν ∧ V.δ₀ = δ ∧
      b.T = T ∧ b.k = k ∧ Backward ν (y-x) p q ∧
      (∀ᶠ i in atTop, 0 < kernel ν x (k i) p q) ∧
      (∀ᶠ i in atTop, (⇑(bias a),δ) ∈ seeds V (T i)) ∧
      Tendsto (fun i => (exp (x*T i) *
        (∫ z, (b.u i (⇑(bias a),δ)).a (T i) z * vertical z ∂area) -
        a^2 * kernel ν x (k i) p q * scale (x-ν) (T i) (k i)) /
        (1+scale (x-ν) (T i) (k i))) atTop (𝓝 0) := by
  obtain ⟨V,hμ,hψ,h₁,h₂,h₃,h₄,H,hS,hb⟩ := rectangle_model hx hy hν hδ hcap
    (le_rfl : (1:ℝ) ≤ 1)
  have he : V.ψ = horizontal := by ext z; rw [hψ,horizontal_apply]
  have hv (t : ℝ) (ht : 0 ≤ t) : H.S t vertical = exp (-t) • vertical := by
    let g := tensor (1:C(Ω,ℝ)) (mode 1)
    have hg := hS t ht 0 1 g (by intro z; simp [g,tensor_apply,mode_apply])
    have e : vertical = (√2 : ℝ) • g := by
      ext z
      simp [g,vertical,tensor_apply,ψ]
    rw [e,map_smul,hg,smul_comm]
    simp
  obtain ⟨b,hT,hk'⟩ := hb T k ht hk hg
  obtain ⟨p,q,hpq⟩ := adjoint_exists ν 0 (sub_nonneg.mpr hy)
  refine ⟨V,H,b,p,q,hμ,he,h₁,h₂,h₃,h₄,hT,hk',hpq,?_,?_⟩
  · filter_upwards [hcut] with i hi
    exact (kernel_positive hν (sub_nonneg.mpr hy) (p := p) (q := q) hpq (by linarith : k i < x)).1
  have hs := cross_axis b hμ he hv ha ha' (δ := δ) (by rw [h₄]; exact ⟨hδ,le_rfl⟩)
    (p := p) (q := q) (by rw [h₃,h₂,h₁]; exact hpq)
    (by rw [h₃,h₁]; exact hfast) (by rw [hk',hT]; exact hm)
    (by rw [hk',h₁,h₃]; exact hcut)
  rwa [hT,hk',h₁,h₃] at hs

end PlacementProofs.IntervalBasis
end
