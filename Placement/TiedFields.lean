module
public import Placement.Claims
public import Placement.Tied

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter CatalystPlacement
open scoped Topology
namespace PlacementProofs.TiedFields
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : Vessel Ω} {H : Heat V} {ζ : C(Ω,ℝ)}

theorem centered (eig : ∀ t ≥ 0, H.S t ζ = exp (-t) • ζ) :
    moment V.μ ζ 1 = 0 := by
  have he := H.mass 1 zero_le_one ζ
  rw [eig 1 zero_le_one] at he
  simp only [ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul] at he
  have hn : exp (-1) ≠ 1 := (exp_lt_one_iff.mpr (by norm_num : (-1:ℝ) < 0)).ne
  have hz := (mul_eq_zero.mp (show (exp (-1) - 1)*(∫ z, ζ z ∂V.μ) = 0 by
    rw [sub_mul,he,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hn)
  simpa [moment] using hz

theorem green (eig : ∀ t ≥ 0, H.S t ζ = exp (-t) • ζ)
    {u : C(Ω,ℝ)} (hu : CatalystPlacement.regular H u) :
    moment V.μ ζ (H.L u) = -moment V.μ ζ u := by
  have hd : HasDerivWithinAt (fun t => moment V.μ ζ (H.S t u))
      (moment V.μ ζ (H.L u)) (Ici 0) 0 :=
    (testCLM V.μ ζ).hasFDerivAt.comp_hasDerivWithinAt 0 hu
  have he : HasDerivAt (fun t => exp (-t)*moment V.μ ζ u) (-moment V.μ ζ u) 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).neg.exp.mul_const (moment V.μ ζ u))
  have eq : ∀ t ∈ Ici (0:ℝ), moment V.μ ζ (H.S t u) = exp (-t)*moment V.μ ζ u := by
    intro t ht
    change (∫ x, H.S t u x * ζ x ∂V.μ) = exp (-t)*(∫ x, u x * ζ x ∂V.μ)
    rw [H.symmetric t ht ζ u,eig t ht,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _)
  exact (hd.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    ((he.hasDerivWithinAt.congr eq (eq 0 le_rfl)).derivWithin (uniqueDiffWithinAt_Ici _))

variable (b : CatalystPlacement.Trials H)

def observed (ζ : C(Ω,ℝ)) (i : ℕ) (w : Initial Ω) :=
  exp (V.x*b.T i) * ∫ z, (b.u i w).a (b.T i) z * ζ z ∂V.μ

def coefficient (i : ℕ) := forwardKernel V.ν 0 V.x (b.k i) (sub_nonneg.mpr V.order)

def feedback (ζ : C(Ω,ℝ)) (i : ℕ) (w : Initial Ω) :=
  coefficient b i * ((∫ z, w.1 z * ζ z ∂V.μ) * (∫ z, w.1 z * V.ψ z ∂V.μ)) *
    scale (V.x-V.ν) (b.T i) (b.k i)

variable {φ : ℕ → ℕ} {w : ℕ → Initial Ω}

def direction (eig : ∀ t ≥ 0, H.S t ζ = exp (-t) • ζ)
    (hm : Mixing b.T b.k) (hφ : StrictMono φ) (hw : ∀ i, w i ∈ seeds V (b.T (φ i))) :
    (((protocol b).family (extensionOp H)).trace hm hφ (w := w) hw).Direction where
  test := ζ
  g i := ∫ z, (w i).1 z * ζ z ∂V.μ
  z i := seedMoment (system H) (b.T (φ i)) (w i).1 (b.u (φ i) (w i)).c ζ
  centered := centered eig
  bound i := by
    obtain ⟨⟨hi,hp,hmass⟩,_⟩ := hw i
    rw [← Real.norm_eq_abs]
    have hb : ∀ᵐ x ∂V.μ, ‖(w i).1 x * ζ x‖ ≤ (w i).1 x * ‖ζ‖ := by
      filter_upwards [hp] with x hx
      rw [norm_mul,Real.norm_eq_abs ((w i).1 x),abs_of_nonneg hx.1]
      exact mul_le_mul_of_nonneg_left (ζ.norm_coe_le_norm x) hx.1
    simpa only [integral_mul_const,hmass,one_mul] using
      norm_integral_le_of_norm_le (hi.mul_const ‖ζ‖) hb
  green i t ht v hv := by
    have h := b.solves (φ i) (w i) (hw i)
    apply green eig
    rcases hv with e|e|e
    · exact e.symm ▸ h.ra t ht
    · exact e.symm ▸ h.rb t ht
    · have e' : v = (b.u (φ i) (w i)).c t := e
      subst v
      exact h.rc t ht
  cont i := ((protocol b).solves (φ i) (w i) (hw i)).trace.continuous
    (hw i).1.1 (b.solves _ _ (hw i)).cc ζ
  mode i t ht := by
    have hp : 0 < t := ht.1
    simp only [seedMoment,ite_eq_right hp.ne']
    rfl
  trace i := by simp only [seedMoment,ite_true]; rfl

/-- The two overlaps refer to the same initial seed. The tested mode can
be any heat eigenfunction at unit decay rate. -/
theorem expansion (eig : ∀ t ≥ 0, H.S t ζ = exp (-t) • ζ)
    (hm : Mixing b.T b.k) (hν : V.ν ≤ V.x) (hφ : StrictMono φ)
    (hcut : ∀ i, b.k (φ i) ≤ V.x-V.ν+V.ν/2)
    (hw : ∀ i, w i ∈ seeds V (b.T (φ i))) :
    Tendsto (fun i => (observed b ζ (φ i) (w i) -
      Series.baseline (system H) * (∫ z, V.ψ z * ζ z ∂V.μ) - feedback b ζ (φ i) (w i)) /
      (1+scale (V.x-V.ν) (b.T (φ i)) (b.k (φ i)))) atTop (𝓝 0) :=
  (direction b eig hm hφ hw).expansion hν hcut

theorem off_diagonal (eig : ∀ t ≥ 0, H.S t ζ = exp (-t) • ζ)
    (ho : (∫ z, V.ψ z * ζ z ∂V.μ) = 0)
    (hm : Mixing b.T b.k) (hν : V.ν ≤ V.x) (hcut : ∀ i, b.k i ≤ V.x-V.ν+V.ν/2)
    (w : ℕ → Initial Ω) (hw : ∀ i, w i ∈ seeds V (b.T i)) :
    Tendsto (fun i => (observed b ζ i (w i) - feedback b ζ i (w i)) /
      (1+scale (V.x-V.ν) (b.T i) (b.k i))) atTop (𝓝 0) := by
  simpa only [ho,mul_zero,sub_zero,id_eq] using
    expansion b eig hm hν strictMono_id hcut hw

/-- Uniformly over all capped placements and contrasts, allowing the
mixing rate to cross the cutoff arbitrarily often. -/
theorem uniform (eig : ∀ t ≥ 0, H.S t ζ = exp (-t) • ζ)
    (hm : Mixing b.T b.k) (hν : V.ν ≤ V.x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ w ∈ seeds V (b.T i), b.k i ≤ V.x-V.ν+V.ν/2 →
      |observed b ζ i w - Series.baseline (system H) * (∫ z, V.ψ z * ζ z ∂V.μ) -
        feedback b ζ i w| ≤ ε * (1 + scale (V.x-V.ν) (b.T i) (b.k i)) := by
  by_contra hn
  obtain ⟨φ,hφ,hh⟩ := extraction_forall_of_frequently
    (P := fun _ i => ¬ ∀ w ∈ seeds V (b.T i), b.k i ≤ V.x-V.ν+V.ν/2 →
      |observed b ζ i w - Series.baseline (system H) * (∫ z, V.ψ z * ζ z ∂V.μ) -
        feedback b ζ i w| ≤ ε * (1 + scale (V.x-V.ν) (b.T i) (b.k i)))
    (fun _ => not_eventually.mp hn)
  push Not at hh
  choose y hy hcut hbad using hh
  have h := expansion b eig hm hν hφ hcut hy
  obtain ⟨n,h₁⟩ := (Metric.tendsto_nhds.mp h ε he).exists
  have hp : 0 < 1 + scale (V.x-V.ν) (b.T (φ n)) (b.k (φ n)) :=
    add_pos zero_lt_one (returnScale_pos (sub_nonneg.mpr hν) (b.time _) (b.rate _))
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hp,div_lt_iff₀ hp] at h₁
  exact (hbad n).not_ge h₁.le

end PlacementProofs.TiedFields
end
