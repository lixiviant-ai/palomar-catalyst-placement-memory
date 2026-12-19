module
public import Placement.Generator

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.HeatFlow

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {V : System Ω} {R : HeatFlow V}
  {v : C(Ω,ℝ)} {u g : ℝ → C(Ω,ℝ)} {x t T : ℝ}

/-- The designated operator agrees with the heat generator on its domain. -/
def GeneratorLaw (R : HeatFlow V) : Prop :=
  ∀ v w, HasDerivWithinAt (fun t => R.act t v) w (Ici 0) 0 → V.L v = w

private lemma known_derivative (hL : R.GeneratorLaw) {w : C(Ω,ℝ)}
    (hd : HasDerivWithinAt (fun t => R.act t v) w (Ici 0) 0) :
    R.regular v ∧ V.L v = w := by
  have he := hL v w hd
  exact ⟨by unfold regular; rwa [he],he⟩

theorem GeneratorLaw.affine (hL : R.GeneratorLaw) (hv : R.regular v) (a b : ℝ) :
    R.regular (a • (v - b • (1:C(Ω,ℝ)))) ∧
    V.L (a • (v - b • (1:C(Ω,ℝ)))) = a • V.L v := by
  apply known_derivative hL
  have hd : HasDerivWithinAt (fun t => R.act t v) (V.L v) (Ici 0) 0 := hv
  have hh := (hd.sub_const (b • (1:C(Ω,ℝ)))).const_smul a
  apply hh.congr_of_eventuallyEq_of_mem _ le_rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [map_smul,map_sub,R.constants t ht,Pi.smul_apply]

theorem GeneratorLaw.smul (hL : R.GeneratorLaw) (hv : R.regular v) (a : ℝ) :
    R.regular (a • v) ∧ V.L (a • v) = a • V.L v := by
  simpa using hL.affine hv a 0

theorem GeneratorLaw.shift (hL : R.GeneratorLaw) (hv : R.regular v) (b : ℝ) :
    R.regular (v - b • (1:C(Ω,ℝ))) ∧ V.L (v - b • (1:C(Ω,ℝ))) = V.L v := by
  simpa using hL.affine hv 1 b

/-- Even without differentiating the source, the short heat integral has
right derivative equal to the source at the restart time. -/
theorem restart_derivative (R : HeatFlow V) (hx : 0 ≤ x) (ht : t < T)
    (hg : ContinuousOn g (Icc t T)) :
    HasDerivWithinAt
      (fun h => ∫ r in (0:ℝ)..h, R.act (x*(h-r)) (g (t+r))) (g t) (Ici 0) 0 := by
  let D := {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T-t}
  let F := fun p : ℝ × ℝ => R.act (x*(p.1-p.2)) (g (t+p.2))
  have hc : ContinuousOn F D := by
    have h₁ : ContinuousOn (fun p : ℝ × ℝ => x*(p.1-p.2)) D := by fun_prop
    have h₂ : ContinuousOn (fun p : ℝ × ℝ => g (t+p.2)) D := by
      apply hg.comp (f := fun p : ℝ × ℝ => t+p.2) (by fun_prop)
      rintro p ⟨h1,h2,h3⟩
      exact ⟨by dsimp; linarith,by dsimp; linarith⟩
    apply R.joint.comp (h₁.prodMk h₂)
    rintro p ⟨_,h2,_⟩
    exact ⟨mul_nonneg hx (sub_nonneg.mpr h2),trivial⟩
  have h0 : ((0,0) : ℝ × ℝ) ∈ D := ⟨le_rfl,le_rfl,sub_nonneg.mpr ht.le⟩
  apply HasDerivWithinAt.Ici_of_Ioi
  rw [hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 from lt_irrefl _)]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousWithinAt_iff.mp (hc (0,0) h0) (ε/2) (half_pos he)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr ht))] with h hp hd hu
  have hpos : 0 < h := hp
  have hm : MapsTo (fun r => (h,r)) (Icc 0 h) D := fun _ hr => ⟨hr.1,hr.2,le_of_lt hu⟩
  have hi : IntervalIntegrable (fun r => F (h,r)) volume 0 h :=
    (hc.comp (by fun_prop : ContinuousOn (fun r => (h,r)) (Icc 0 h)) hm).intervalIntegrable_of_Icc (μ := volume) hpos.le
  have hb : ‖∫ r in (0:ℝ)..h, F (h,r) - g t‖ ≤ ε/2 * h := by
    rw [show ε/2*h = ε/2*|h-0| by rw [sub_zero,abs_of_pos hpos]]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    rw [uIoc_of_le hpos.le] at hr
    have hr' : r ∈ Icc 0 h := ⟨hr.1.le,hr.2⟩
    have heq : F (0,0) = g t := by simp [F,R.zero]
    have hdist : dist (h,r) ((0,0) : ℝ × ℝ) < δ := by
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_of_pos hpos,
        abs_of_pos hr.1,max_eq_left hr.2]
      exact hd
    simpa only [heq,dist_eq_norm] using (hh (hm hr') hdist).le
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,intervalIntegral.integral_const,
    sub_zero] at hb
  rw [slope_def_module,sub_zero,intervalIntegral.integral_same,sub_zero,dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self he)
  rw [show h⁻¹ • (∫ r in (0:ℝ)..h, R.act (x*(h-r)) (g (t+r))) - g t =
      h⁻¹ • ((∫ r in (0:ℝ)..h, F (h,r)) - h • g t) by
        rw [smul_sub,inv_smul_smul₀ hpos.ne'],
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),inv_mul_le_iff₀ hpos,mul_comm h]
  exact hb

/-- Subtracting the source integral isolates the heat quotient. Rescaling
the time step identifies the generator at the current state. -/
theorem GeneratorLaw.from_restart (hL : R.GeneratorLaw) (hx : 0 < x) (ht : t < T)
    (hu : DifferentiableAt ℝ u t) (hg : ContinuousOn g (Icc t T))
    (he : ∀ᶠ h in 𝓝[>] (0:ℝ), u (t+h) = R.act (x*h) (u t) +
      ∫ r in (0:ℝ)..h, R.act (x*(h-r)) (g (t+r))) :
    R.regular (u t) ∧ HasDerivAt u (x • V.L (u t) + g t) t := by
  have hd : HasDerivAt (fun h => u (t+h)) (deriv u t) 0 := by
    have h : HasDerivAt u (deriv u t) (t+0) := by rw [add_zero]; exact hu.hasDerivAt
    simpa only [Function.comp_def,one_smul] using!
      h.scomp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add t)
  have hs : HasDerivWithinAt (fun h => R.act (x*h) (u t)) (deriv u t - g t) (Ici 0) 0 := by
    apply HasDerivWithinAt.Ici_of_Ioi
    have hh := (hd.hasDerivWithinAt.sub (R.restart_derivative hx.le ht hg)).Ioi_of_Ici
    apply hh.congr_of_eventuallyEq
    · filter_upwards [he] with h hh'
      simp only [Pi.sub_apply,hh',add_sub_cancel_right]
    · simp [R.zero]
  have hi : HasDerivAt (fun h => x⁻¹*h) x⁻¹ 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul (x⁻¹)
  have hq : HasDerivWithinAt (fun h => R.act h (u t))
      (x⁻¹ • (deriv u t - g t)) (Ici 0) 0 := by
    have hh := hs.scomp_of_eq 0 hi.hasDerivWithinAt (s := Ici 0)
      (fun _ h => mul_nonneg (inv_pos.mpr hx).le h) (mul_zero _).symm
    simpa only [Function.comp_def,mul_inv_cancel_left₀ hx.ne'] using! hh
  obtain ⟨hr,hl⟩ := known_derivative hL hq
  rw [hl,smul_inv_smul₀ hx.ne',sub_add_cancel]
  exact ⟨hr,hu.hasDerivAt⟩

end PlacementProofs.HeatFlow
end
