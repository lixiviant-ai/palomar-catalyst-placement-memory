module
public import Placement.Family

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

/-- The first-order reaction update is nonexpansive in the sum norm
when the true concentration B is nonnegative. -/
theorem reaction_step {a b δ h : ℝ}
    (hb : 0 ≤ 1+δ*b) (hh : 0 ≤ h) (hs : h*(1+2*(1+δ*b)) ≤ 1) :
    |a+h*sourceA δ a b| + |b+h*sourceB δ a b| ≤ |a|+|b| := by
  let B := 1+δ*b
  have hp : 0 ≤ h*B := mul_nonneg hh hb
  have h₁ : 0 ≤ 1-h*B := by change h*(1+2*B) ≤ 1 at hs; linarith
  have h₂ : 0 ≤ 1-h*(1+2*B) := sub_nonneg.mpr hs
  have he : a+h*sourceA δ a b = (1-h*B)*a-h*b := by
    simp only [B,sourceA,smul_eq_mul]; ring
  have hf : b+h*sourceB δ a b = h*B*a+(1-h*(1+2*B))*b := by
    simp only [B,sourceB,smul_eq_mul]; ring
  rw [he,hf]
  apply (add_le_add (abs_sub _ _) (abs_add_le _ _)).trans
  rw [abs_mul,abs_mul h b,abs_mul (h*B) a,abs_mul _ b,abs_of_nonneg h₁,
    abs_of_nonneg hh,abs_of_nonneg hp,abs_of_nonneg h₂]
  linarith only [mul_nonneg hp (abs_nonneg b)]

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem mass_lipschitz (a b : C(Ω,ℝ)) : |massNorm μ a - massNorm μ b| ≤ ‖a-b‖ := by
  have h (u v : C(Ω,ℝ)) : massNorm μ u ≤ ‖u-v‖ + massNorm μ v := by
    have he := massNorm_sub μ (u-v) (-v)
    rw [sub_neg_eq_add,sub_add_cancel,show massNorm μ (-v) = massNorm μ v by simp [massNorm]] at he
    exact he.trans (add_le_add (massNorm_bound μ _) le_rfl)
  have hv := h b a
  rw [norm_sub_rev] at hv
  exact abs_le.mpr ⟨by linarith,by linarith [h a b]⟩

theorem mass_cont (μ : Measure Ω) [IsProbabilityMeasure μ] : Continuous (massNorm μ) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  refine Metric.continuousAt_iff.mpr fun ε he => ⟨ε,he,fun b hb => ?_⟩
  rw [Real.dist_eq]
  exact (mass_lipschitz _ _).trans_lt (by rwa [← dist_eq_norm])

theorem reaction_mass (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a b c : C(Ω,ℝ)) (δ : ℝ) (hb : ∀ z, 0 ≤ 1+δ*b z)
    (hc : ∀ z, c z ∈ Icc 0 1) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      massNorm μ (a + h • (c*sourceA δ a b)) + massNorm μ (b + h • (c*sourceB δ a b)) ≤
        massNorm μ a + massNorm μ b := by
  let K := 1 + 2*(1+|δ| * ‖b‖)
  have hK : 0 < K := by unfold K; positivity
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (one_div_pos.mpr hK))] with h hh hsmall
  have hpos : 0 ≤ h := le_of_lt hh
  have hadd (u v : C(Ω,ℝ)) : massNorm μ u + massNorm μ v = ∫ z, |u z|+|v z| ∂μ :=
    (integral_add (field_integrable μ u).abs (field_integrable μ v).abs).symm
  rw [hadd,hadd]
  apply integral_mono ((field_integrable μ _).abs.add (field_integrable μ _).abs)
    ((field_integrable μ _).abs.add (field_integrable μ _).abs)
  intro z
  have hB := hb z
  have hu : δ*b z ≤ |δ| * ‖b‖ := by
    apply (le_abs_self _).trans
    rw [abs_mul,← Real.norm_eq_abs (b z)]
    exact mul_le_mul_of_nonneg_left (b.norm_coe_le_norm z) (abs_nonneg _)
  have hs : h*c z*(1+2*(1+δ*b z)) ≤ 1 := by
    have ht := mul_le_of_le_one_right hpos (hc z).2
    exact (mul_le_mul ht (show 1+2*(1+δ*b z) ≤ K by unfold K; linarith)
      (by linarith) hpos).trans ((le_div_iff₀ hK).mp (le_of_lt hsmall))
  have hz := reaction_step (a := a z) hB (mul_nonneg hpos (hc z).1) hs
  have h3 : (3:C(Ω,ℝ)) z = 3 := by rfl
  have h2 : (2:C(Ω,ℝ)) z = 2 := by rfl
  simpa [sourceA,sourceB,mul_assoc,h3,h2] using! hz

omit [MeasurableSpace Ω] [BorelSpace Ω] in
/-- A right generator derivative suffices for an Euler comparison. The
field is updated by reaction first and diffused for the same time step. -/
theorem split_step {f : ℝ → C(Ω,ℝ)} {g v : C(Ω,ℝ)} {t ε : ℝ}
    {S : ℝ → C(Ω,ℝ) →ₗ[ℝ] C(Ω,ℝ)}
    (h0 : ∀ w, S 0 w = w)
    (hcont : Tendsto (fun h => S h v) (𝓝[>] 0) (𝓝 v))
    (hgen : HasDerivWithinAt (fun h => S h (f t)) g (Ici 0) 0)
    (hd : HasDerivAt f (g+v) t) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ‖f (t+h) - S h (f t + h • v)‖ ≤ ε*h := by
  have d : HasDerivAt (fun h => f (t+h)) (g+v) 0 := by
    have hd' : HasDerivAt f (g+v) (t+0) := by simpa
    have h := hd'.scomp 0 (show HasDerivAt (fun h : ℝ => t+h) 1 0 from
      (hasDerivAt_id' (0:ℝ)).const_add t)
    simpa only [Function.comp_def,one_smul] using! h
  have hv : HasDerivAt (fun h : ℝ => h • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have herr := ((d.hasDerivWithinAt.sub hgen).sub hv.hasDerivWithinAt).Ioi_of_Ici
  rw [add_sub_cancel_left,sub_self] at herr
  have hu := herr.limsup_norm_slope_le (show ‖(0:C(Ω,ℝ))‖ < ε/2 by
    rw [norm_zero]; exact half_pos he)
  filter_upwards [hu,Metric.tendsto_nhds.mp hcont _ (half_pos he),self_mem_nhdsWithin]
    with h hx hy hh
  have hp : 0 < h := hh
  simp only [Pi.sub_apply,sub_zero,add_zero,h0,zero_smul,sub_self,Real.norm_eq_abs,
    abs_of_pos hp] at hx
  rw [inv_mul_lt_iff₀ hp] at hx
  rw [dist_eq_norm,norm_sub_rev] at hy
  rw [map_add,map_smul,show f (t+h) - (S h (f t) + h • S h v) =
    (f (t+h)-S h (f t)-h • v) + h • (v-S h v) by rw [smul_sub]; abel]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
  linarith only [hx,mul_lt_mul_of_pos_left hy hp]

theorem mass_step {f : ℝ → C(Ω,ℝ)} {g v : C(Ω,ℝ)} {t ε : ℝ}
    {S : ℝ → C(Ω,ℝ) →ₗ[ℝ] C(Ω,ℝ)}
    (h0 : ∀ w, S 0 w = w) (hS : ∀ h ≥ 0, ∀ w, massNorm μ (S h w) ≤ massNorm μ w)
    (hcont : Tendsto (fun h => S h v) (𝓝[>] 0) (𝓝 v))
    (hgen : HasDerivWithinAt (fun h => S h (f t)) g (Ici 0) 0)
    (hd : HasDerivAt f (g+v) t) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), massNorm μ (f (t+h)) ≤ massNorm μ (f t+h • v) + ε*h := by
  filter_upwards [split_step h0 hcont hgen hd he,self_mem_nhdsWithin] with h hh hp
  have hz := (abs_le.mp ((mass_lipschitz (μ := μ) _ _).trans hh)).2
  linarith only [hz,hS h (le_of_lt hp) (f t+h • v)]


theorem right_decrease {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hc : ContinuousOn f (Icc 0 T))
    (h : ∀ t ∈ Ioo 0 T, ∀ ε > 0, ∀ᶠ u in 𝓝[>] (0:ℝ), f (t+u) ≤ f t + ε*u) :
    f T ≤ f 0 := by
  by_contra! hlt
  let ε := (f T-f 0)/(2*T)
  have hp : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  let g := fun t => f t - ε*t
  have hg : ContinuousOn g (Icc 0 T) := hc.sub (continuousOn_const.mul continuousOn_id)
  have h0 : g 0 < g T := by
    have he := (div_mul_cancel₀ (f T-f 0) (show 2*T ≠ 0 by positivity))
    change ε*(2*T) = _ at he
    unfold g
    linarith
  obtain ⟨a,ha,hga⟩ : ∃ a ∈ Ioo 0 T, g a < g T := by
    by_contra! hn
    have hcl := isClosed_Icc.isClosed_le (continuousOn_const (c := g T)) hg
    have hs : Ioo 0 T ⊆ {x ∈ Icc 0 T | g T ≤ g x} :=
      fun x hx => ⟨Ioo_subset_Icc_self hx,hn x hx⟩
    have he := closure_minimal hs hcl
    rw [closure_Ioo hT.ne] at he
    exact h0.not_ge (he (left_mem_Icc.mpr hT.le)).2
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha.2.le)
    (hg.mono (Icc_subset_Icc ha.1.le (le_refl T)))
  have ht' : t < T := lt_of_le_of_ne ht.2 (by
    intro he
    subst t
    exact hga.not_ge (hm (left_mem_Icc.mpr ha.2.le)))
  have hv : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u ∧ u < T-t ∧ f (t+u) ≤ f t + ε/2*u := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (sub_pos.mpr ht')),h t ⟨ha.1.trans_le ht.1,ht'⟩ (ε/2) (half_pos hp)]
      with u hu ht'' hf using ⟨hu,ht'',hf⟩
  obtain ⟨u,hu,hu',hf⟩ := hv.exists
  have he := hm (show t+u ∈ Icc a T from ⟨ht.1.trans (le_add_of_nonneg_right hu.le),by linarith⟩)
  change f t-ε*t ≤ f (t+u)-ε*(t+u) at he
  linarith [mul_pos hp hu]


/-- The local first-order update uses a different heat evolution for each
species. No common diffusion coefficient is required. -/
structure TangentHeat (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : C(Ω,ℝ) → C(Ω,ℝ)) (x T : ℝ) (f : ℝ → C(Ω,ℝ)) : Prop where
  action : ∃ S : ℝ → C(Ω,ℝ) →ₗ[ℝ] C(Ω,ℝ),
    (∀ v, S 0 v = v) ∧
    (∀ h ≥ 0, ∀ v, massNorm μ (S h v) ≤ massNorm μ v) ∧
    (∀ v, Tendsto (fun h => S h v) (𝓝[>] 0) (𝓝 v)) ∧
    (∀ t ∈ Ioo 0 T, HasDerivWithinAt (fun h => S h (f t)) (x • L (f t)) (Ici 0) 0)

theorem total_mass_bound {x y T k ν δ : ℝ} {a b c : ℝ → C(Ω,ℝ)} {L : C(Ω,ℝ) → C(Ω,ℝ)}
    (hT : 0 < T) (ha : ContinuousOn a (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hA : TangentHeat μ L x T a) (hB : TangentHeat μ L y T b)
    (hc : ∀ t ∈ Ioo 0 T, ∀ z, c t z ∈ Icc 0 1)
    (hp : ∀ t ∈ Ioo 0 T, ∀ z, 0 ≤ 1 + δ * b t z)
    (hd : ∀ t ∈ Ioo 0 T, Dynamics L x y k ν δ t a b c) :
    massNorm μ (a T) + massNorm μ (b T) ≤ massNorm μ (a 0) + massNorm μ (b 0) := by
  obtain ⟨S,hs,hs',hs'',hsd⟩ := hA.action
  obtain ⟨P,hp₀,hp',hp'',hpd⟩ := hB.action
  apply right_decrease (f := fun t => massNorm μ (a t)+massNorm μ (b t)) hT
    (((mass_cont μ).comp_continuousOn ha).add ((mass_cont μ).comp_continuousOn hb))
  intro t ht ε he
  filter_upwards [mass_step hs hs' (hs'' _) (hsd t ht) (hd t ht).first (half_pos he),
    mass_step hp₀ hp' (hp'' _) (hpd t ht) (hd t ht).second (half_pos he),
    reaction_mass μ (a t) (b t) (c t) δ (hp t ht) (hc t ht)] with u h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

end PlacementProofs






