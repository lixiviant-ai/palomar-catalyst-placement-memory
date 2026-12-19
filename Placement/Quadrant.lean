module
public import Placement.CatalystFlow

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.HeatFlow
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : System Ω} (R : HeatFlow V)

/-- The heat generator points inward at every spatial minimum, even when
the affine rescaling reverses order. -/
theorem affine_min {v : C(Ω,ℝ)} {z : Ω} {δ : ℝ} (hv : R.regular v)
    (hm : ∀ x, δ * v z ≤ δ * v x) : 0 ≤ δ * V.L v z := by
  have hd : HasDerivWithinAt (fun s => R.act s v z) (V.L v z) (Ici 0) 0 :=
    (ContinuousMap.evalCLM ℝ z : C(Ω,ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 hv
  have hl := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0:ℝ)) (x := 0) (by simp)).mp ((hd.const_mul δ).mono Ioi_subset_Ici_self)
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 ≤ s := (show 0 < s from hs).le
  have h := R.order hs' (u := (δ*v z) • (1:C(Ω,ℝ))) (v := δ • v)
    (by simpa using hm) z
  simp only [map_smul,R.constants s hs',ContinuousMap.smul_apply,ContinuousMap.one_apply,
    smul_eq_mul,mul_one] at h
  rw [slope_def_field,R.zero,sub_zero]
  exact div_nonneg (sub_nonneg.mpr h) hs'

variable {a b c g : ℝ → C(Ω,ℝ)} {T k δ D : ℝ}

theorem inward (ha : ∀ z, 0 ≤ 1 + δ*a 0 z) (ca : ContinuousOn a (Icc 0 T))
    (ra : ∀ r ∈ Ioo 0 T, R.regular (a r))
    (cg : ContinuousOn g (Icc 0 T)) (hD : 0 ≤ D)
    (eqn : ∀ r ∈ Ioo 0 T, ∀ z, HasDerivAt (fun s => 1 + δ*a s z)
      (D*(δ*V.L (a r) z) + c r z * (1 + g r z * (1 + δ*a r z))) r)
    (rangeC : ∀ t ∈ Ioc 0 T, ∀ z, c t z ∈ Icc (0:ℝ) 1) :
    ∀ t ∈ Icc 0 T, ∀ z, 0 ≤ 1 + δ*a t z := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn cg
  let M := K+1
  let F (p : ℝ × Ω) := exp (-M*p.1) * (1 + δ*a p.1 p.2)
  have hi : ∀ t ∈ Ico 0 T, ∀ z, 0 ≤ 1 + δ*a t z := by
    intro t ht z
    by_contra! hn
    have hc : ContinuousOn F (Icc 0 t ×ˢ univ) := by
      have hu : ContinuousOn (fun p : ℝ × Ω => a p.1) (Icc 0 t ×ˢ univ) :=
        ca.comp continuous_fst.continuousOn (fun _ h => ⟨h.1.1,h.1.2.trans ht.2.le⟩)
      exact (show ContinuousOn (fun p : ℝ × Ω => exp (-M*p.1)) (Icc 0 t ×ˢ univ) by
        fun_prop).mul (continuousOn_const.add (continuousOn_const.mul
        (continuous_eval.comp_continuousOn (hu.prodMk continuous_snd.continuousOn))))
    have hz : (t,z) ∈ Icc 0 t ×ˢ (univ : Set Ω) := ⟨⟨ht.1,le_rfl⟩,trivial⟩
    obtain ⟨⟨s,x⟩,⟨hs,_⟩,hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMinOn ⟨_,hz⟩ hc
    change s ∈ Icc 0 t at hs
    have hneg : 1 + δ*a s x < 0 := by
      have h : F (s,x) < 0 := (hm hz).trans_lt (mul_neg_of_pos_of_neg (exp_pos _) hn)
      exact neg_of_mul_neg_right h (exp_pos _).le
    have hst : s ∈ Ioo 0 T :=
      ⟨hs.1.lt_of_ne (by intro e; rw [← e] at hneg; exact hneg.not_ge (ha _)),hs.2.trans_lt ht.2⟩
    have hl := R.affine_min (δ := δ) (z := x) (ra s hst) (by
      intro y
      exact le_of_add_le_add_left (le_of_mul_le_mul_left
        (hm (show (s,y) ∈ Icc 0 t ×ˢ (univ : Set Ω) from ⟨hs,trivial⟩)) (exp_pos _)))
    have hb := rangeC s ⟨hst.1,hst.2.le⟩ x
    have hu : c s x * g s x < M := by
      have he : |g s x| ≤ K := (show ‖g s x‖ ≤ ‖g s‖ from (g s).norm_coe_le_norm x).trans
        (hK s ⟨hst.1.le,hst.2.le⟩)
      have hh := (mul_le_mul_of_nonneg_left (le_abs_self (g s x)) hb.1).trans
        (mul_le_of_le_one_left (abs_nonneg _) hb.2)
      exact (hh.trans he).trans_lt (lt_add_one K)
    have hd := (((hasDerivAt_id' s).const_mul (-M)).exp.mul (eqn s hst x))
    have hpos : 0 < exp (-M*s) * (-M*1) * (1+δ*a s x) +
        exp (-M*s) * (D*(δ*V.L (a s) x) + c s x * (1 + g s x * (1 + δ*a s x))) := by
      have hp := mul_pos (exp_pos (-M*s)) (add_pos_of_nonneg_of_pos
        (add_nonneg (mul_nonneg hD hl) hb.1)
        (mul_pos_of_neg_of_neg (sub_neg.mpr hu) hneg))
      linarith only [hp]
    apply hpos.not_ge
    apply le_of_tendsto hd.tendsto_slope_zero_left
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (neg_neg_of_pos hst.1))] with u h₁ h₂
    change u < 0 at h₁
    change -s < u at h₂
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr h₁.le) (sub_nonneg.mpr
      (hm (show (s+u,x) ∈ Icc 0 t ×ˢ (univ : Set Ω) from
        ⟨⟨by linarith,by linarith [hs.2]⟩,trivial⟩)))
  intro t ht z
  by_cases h : T = 0
  · rw [show t = 0 by linarith [ht.1,ht.2]]
    exact ha z
  have hm : t ∈ closure (Ico 0 T) := by rwa [closure_Ico (Ne.symm h)]
  have := mem_closure_iff_nhdsWithin_neBot.mp hm
  have hu : ContinuousOn (fun s => 1 + δ*a s z) (Icc 0 T) :=
    continuousOn_const.add (continuousOn_const.mul ((ContinuousMap.evalCLM ℝ z : C(Ω,ℝ) →L[ℝ] ℝ).continuous.comp_continuousOn ca))
  exact isClosed_Ici.mem_of_tendsto ((hu t ht).mono Ico_subset_Icc_self).tendsto
    (eventually_mem_nhdsWithin.mono fun s hs => hi s hs z)

theorem positiveA (ha : ∀ z, 0 ≤ 1 + δ*a 0 z)
    (ca : ContinuousOn a (Icc 0 T)) (cb : ContinuousOn b (Icc 0 T))
    (ra : ∀ r ∈ Ioo 0 T, R.regular (a r))
    (eqn : ∀ r ∈ Ioo 0 T, Dynamics V.L V.x V.y k V.ν δ r a b c)
    (rangeC : ∀ t ∈ Ioc 0 T, ∀ z, c t z ∈ Icc (0:ℝ) 1) :
    ∀ t ∈ Icc 0 T, ∀ z, 0 ≤ 1 + δ*a t z := by
  refine R.inward (g := fun t => -(1 + δ • b t))
    ha ca ra (by fun_prop) V.slow.le ?_ rangeC
  intro r hr z
  have hd := ((ContinuousMap.evalCLM ℝ z : C(Ω,ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt r (eqn r hr).first)
  convert (hd.const_mul δ).const_add (1:ℝ) using 1
  · rfl
  change _ = δ * ((V.x • V.L (a r) + c r * sourceA δ (a r) (b r)) z)
  simp only [sourceA,ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.mul_apply,
    ContinuousMap.sub_apply,ContinuousMap.one_apply,smul_eq_mul,ContinuousMap.neg_apply]
  ring

theorem positiveB (hb : b 0 = 0)
    (ca : ContinuousOn a (Icc 0 T)) (cb : ContinuousOn b (Icc 0 T))
    (rb : ∀ r ∈ Ioo 0 T, R.regular (b r))
    (eqn : ∀ r ∈ Ioo 0 T, Dynamics V.L V.x V.y k V.ν δ r a b c)
    (rangeC : ∀ t ∈ Ioc 0 T, ∀ z, c t z ∈ Icc (0:ℝ) 1) :
    ∀ t ∈ Icc 0 T, ∀ z, 0 ≤ 1 + δ*b t z := by
  refine R.inward (g := fun t => 1 + δ • a t - (2:ℝ) • (1 + δ • b t))
    (δ := δ) (by simp [hb]) cb rb (by fun_prop) (V.slow.le.trans V.order) ?_ rangeC
  intro r hr z
  have hd := ((ContinuousMap.evalCLM ℝ z : C(Ω,ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt r (eqn r hr).second)
  convert (hd.const_mul δ).const_add (1:ℝ) using 1
  · rfl
  change _ = δ * ((V.y • V.L (b r) + c r * sourceB δ (a r) (b r)) z)
  have h3 : (3:C(Ω,ℝ)) z = 3 := by rfl
  have h2 : (2:C(Ω,ℝ)) z = 2 := by rfl
  simp only [sourceB,ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.mul_apply,
    ContinuousMap.sub_apply,ContinuousMap.one_apply,smul_eq_mul,ContinuousMap.pow_apply,h3,h2]
  ring

end PlacementProofs.HeatFlow
end
