module
public import Placement.ClassicalPath
public import Placement.Quadrant

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : System Ω} {T k δ J : ℝ}

namespace HeatFlow
variable (R : HeatFlow V) {a b c : ℝ → C(Ω,ℝ)}

/-- A moving upper bound for a diffusing field. Only the time derivative
at spatial maxima above the proposed bound needs to be controlled. -/
theorem upper (hi : ∀ z, 1 + δ*a 0 z ≤ J) (ca : ContinuousOn a (Icc 0 T))
    (ra : ∀ r ∈ Ioo 0 T, R.regular (a r))
    (hd : ∀ s ∈ Ioo 0 T, ∀ x, J+s < 1+δ*a s x → δ*V.L (a s) x ≤ 0 →
      ∃ d ≤ (1:ℝ), HasDerivAt (fun r => 1+δ*a r x) d s) :
    ∀ t ∈ Icc 0 T, ∀ z, 1+δ*a t z ≤ J+t := by
  let F (p : ℝ × Ω) := exp (-p.1) * ((1 + δ*a p.1 p.2) - (J+p.1))
  have hi' : ∀ t ∈ Ico 0 T, ∀ z, 1+δ*a t z ≤ J+t := by
    intro t ht z
    by_contra! hn
    have hc : ContinuousOn F (Icc 0 t ×ˢ univ) := by
      have hu : ContinuousOn (fun p : ℝ × Ω => a p.1) (Icc 0 t ×ˢ univ) :=
        ca.comp continuous_fst.continuousOn (fun _ h => ⟨h.1.1,h.1.2.trans ht.2.le⟩)
      exact continuous_fst.neg.rexp.continuousOn.mul
        ((continuousOn_const.add (continuousOn_const.mul
          (continuous_eval.comp_continuousOn (hu.prodMk continuous_snd.continuousOn)))).sub
          (continuousOn_const.add continuous_fst.continuousOn))
    have hz : (t,z) ∈ Icc 0 t ×ˢ (univ : Set Ω) := ⟨⟨ht.1,le_rfl⟩,trivial⟩
    obtain ⟨⟨s,x⟩,⟨hs,_⟩,hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn ⟨_,hz⟩ hc
    change s ∈ Icc 0 t at hs
    have hpos : J+s < 1 + δ*a s x := by
      have h : 0 < F (s,x) := (mul_pos (exp_pos _) (sub_pos.mpr hn)).trans_le (hm hz)
      exact sub_pos.mp (pos_of_mul_pos_right h (exp_pos _).le)
    have hst : s ∈ Ioo 0 T := ⟨hs.1.lt_of_ne (by
      intro e; rw [← e,add_zero] at hpos; exact hpos.not_ge (hi _)),hs.2.trans_lt ht.2⟩
    have hl := R.affine_min (δ := -δ) (z := x) (ra s hst) (by
      intro y
      have h : 1+δ*a s y - (J+s) ≤ 1+δ*a s x - (J+s) := le_of_mul_le_mul_left
        (hm (show (s,y) ∈ Icc 0 t ×ˢ (univ : Set Ω) from ⟨hs,trivial⟩)) (exp_pos _)
      linarith)
    rw [neg_mul,neg_nonneg] at hl
    obtain ⟨d,h₁,h₂⟩ := hd s hst x hpos hl
    have hf := ((hasDerivAt_id' s).neg.exp.mul (h₂.sub ((hasDerivAt_id' s).const_add J)))
    have hneg : exp (-s) * (-1) * (1+δ*a s x - (J+s)) + exp (-s)*(d-1) < 0 :=
      add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (exp_pos _) (by norm_num)) (sub_pos.mpr hpos))
        (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr h₁))
    apply hneg.not_ge
    apply ge_of_tendsto hf.tendsto_slope_zero_left
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (neg_neg_of_pos hst.1))] with u hu hv
    change u < 0 at hu
    change -s < u at hv
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hu.le) (sub_nonpos.mpr
      (hm (show (s+u,x) ∈ Icc 0 t ×ˢ (univ : Set Ω) from
        ⟨⟨by linarith,by linarith [hs.2]⟩,trivial⟩)))
  intro t ht z
  by_cases h : T = 0
  · rw [show t = 0 by linarith [ht.1,ht.2],add_zero]
    exact hi z
  have hm : t ∈ closure (Ico 0 T) := by rwa [closure_Ico (Ne.symm h)]
  have := mem_closure_iff_nhdsWithin_neBot.mp hm
  have hu : ContinuousOn (fun s => 1 + δ*a s z) (Icc 0 T) :=
    continuousOn_const.add (continuousOn_const.mul
      ((ContinuousMap.evalCLM ℝ z : C(Ω,ℝ) →L[ℝ] ℝ).continuous.comp_continuousOn ca))
  exact le_of_tendsto_of_tendsto ((hu t ht).mono Ico_subset_Icc_self).tendsto
    (continuousWithinAt_const.add continuousWithinAt_id).tendsto
    (eventually_mem_nhdsWithin.mono fun s hs => hi' s hs z)

theorem upperA (hJ : 0 ≤ J) (hi : ∀ z, 1+δ*a 0 z ≤ J)
    (ca : ContinuousOn a (Icc 0 T)) (ra : ∀ r ∈ Ioo 0 T, R.regular (a r))
    (eqn : ∀ r ∈ Ioo 0 T, Dynamics V.L V.x V.y k V.ν δ r a b c)
    (rangeC : ∀ t ∈ Ioc 0 T, ∀ z, c t z ∈ Icc (0:ℝ) 1)
    (hb : ∀ t ∈ Ioo 0 T, ∀ z, 0 ≤ 1+δ*b t z) :
    ∀ t ∈ Icc 0 T, ∀ z, 1+δ*a t z ≤ J+t := by
  refine R.upper hi ca ra ?_
  intro s hs x he hl
  refine ⟨V.x*(δ*V.L (a s) x) + c s x * (1 - (1+δ*a s x)*(1+δ*b s x)),?_,?_⟩
  · have hc := rangeC s ⟨hs.1,hs.2.le⟩ x
    have hp := mul_nonneg ((add_nonneg hJ hs.1.le).trans he.le) (hb s hs x)
    exact (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos V.slow.le hl)).trans
      ((mul_le_of_le_one_right hc.1 (sub_le_self _ hp)).trans hc.2)
  · have hd := (ContinuousMap.evalCLM ℝ x : C(Ω,ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (eqn s hs).first
    convert (hd.const_mul δ).const_add (1:ℝ) using 1
    · rfl
    change _ = δ * ((V.x • V.L (a s) + c s * sourceA δ (a s) (b s)) x)
    simp only [sourceA,ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.mul_apply,
      ContinuousMap.sub_apply,smul_eq_mul,ContinuousMap.neg_apply]
    ring

theorem upperB (hJ : 1 ≤ J) (hi : b 0 = 0)
    (cb : ContinuousOn b (Icc 0 T)) (rb : ∀ r ∈ Ioo 0 T, R.regular (b r))
    (eqn : ∀ r ∈ Ioo 0 T, Dynamics V.L V.x V.y k V.ν δ r a b c)
    (rangeC : ∀ t ∈ Ioc 0 T, ∀ z, c t z ∈ Icc (0:ℝ) 1)
    (ha : ∀ t ∈ Icc 0 T, ∀ z, 1+δ*a t z ≤ J+t) :
    ∀ t ∈ Icc 0 T, ∀ z, 1+δ*b t z ≤ J+t := by
  refine R.upper (by simpa [hi] using fun _ : Ω => hJ) cb rb ?_
  intro s hs x he hl
  refine ⟨V.y*(δ*V.L (b s) x) + c s x * ((1+δ*a s x)*(1+δ*b s x)+1-2*(1+δ*b s x)^2),?_,?_⟩
  · have hc := rangeC s ⟨hs.1,hs.2.le⟩ x
    have h₁ := (ha s ⟨hs.1.le,hs.2.le⟩ x).trans he.le
    have h₂ : 1 ≤ 1+δ*b s x := by linarith [hs.1]
    have hp : (1+δ*a s x)*(1+δ*b s x)+1-2*(1+δ*b s x)^2 ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans h₂)]
    exact (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (V.slow.le.trans V.order) hl)
      (mul_nonpos_of_nonneg_of_nonpos hc.1 hp)).trans zero_le_one
  · have hd := (ContinuousMap.evalCLM ℝ x : C(Ω,ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (eqn s hs).second
    convert (hd.const_mul δ).const_add (1:ℝ) using 1
    · rfl
    change _ = δ * ((V.y • V.L (b s) + c s * sourceB δ (a s) (b s)) x)
    have h3 : (3:C(Ω,ℝ)) x = 3 := by rfl
    have h2 : (2:C(Ω,ℝ)) x = 2 := by rfl
    simp only [sourceB,ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.mul_apply,
      ContinuousMap.sub_apply,smul_eq_mul,ContinuousMap.pow_apply,h3,h2]
    ring

end HeatFlow

namespace ClassicalPath
variable {R : HeatFlow V} {w : Initial Ω} {u : Trajectory Ω}

theorem concentrations (h : ClassicalPath R T k w u)
    (hi : ∀ z, 0 ≤ 1+w.2*V.ψ z) :
    ∀ t ∈ Icc 0 T, ∀ z,
      1+w.2*u.a t z ∈ Icc 0 (1+|w.2| * ‖V.ψ‖+t) ∧
      1+w.2*u.b t z ∈ Icc 0 (1+|w.2| * ‖V.ψ‖+t) := by
  have hJ : 1 ≤ 1+|w.2| * ‖V.ψ‖ := le_add_of_nonneg_right (by positivity)
  have h₀ : ∀ z, 1+w.2*u.a 0 z ≤ 1+|w.2| * ‖V.ψ‖ := by
    intro z
    rw [h.a₀]
    apply add_le_add_right
    apply (le_abs_self _).trans
    rw [abs_mul]
    rw [← Real.norm_eq_abs (V.ψ z)]
    exact mul_le_mul_of_nonneg_left (V.ψ.norm_coe_le_norm z) (abs_nonneg _)
  have ha := R.positiveA (δ := w.2) (by rw [h.a₀]; exact hi) h.ca h.cb h.ra h.eqn h.rangeC
  have hb := R.positiveB h.b₀ h.ca h.cb h.rb h.eqn h.rangeC
  have ua := R.upperA (zero_le_one.trans hJ) h₀ h.ca h.ra h.eqn h.rangeC
    (fun s hs => hb s ⟨hs.1.le,hs.2.le⟩)
  have ub := R.upperB hJ h.b₀ h.cb h.rb h.eqn h.rangeC ua
  exact fun t ht z => ⟨⟨ha t ht z,ua t ht z⟩,⟨hb t ht z,ub t ht z⟩⟩

theorem finite_bound (h : ClassicalPath R T k w u) (hi : ∀ z, 0 ≤ 1+w.2*V.ψ z)
    {S : ℝ} (ht : T ≤ S) (t : ℝ) (hs : t ∈ Icc 0 T) :
    ‖1+w.2 • u.a t‖ ≤ 1+|w.2| * ‖V.ψ‖+S ∧
    ‖1+w.2 • u.b t‖ ≤ 1+|w.2| * ‖V.ψ‖+S := by
  have hu := hs.2.trans ht
  have hv := hs.1.trans hu
  have bound (v : C(Ω,ℝ)) (hb : ∀ z, 1+w.2*v z ∈ Icc 0 (1+|w.2| * ‖V.ψ‖+t)) :
      ‖1+w.2 • v‖ ≤ 1+|w.2| * ‖V.ψ‖+S := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro z
    change ‖1+w.2*v z‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (hb z).1]
    exact (hb z).2.trans (by linarith)
  exact ⟨bound _ (fun z => (h.concentrations hi t hs z).1),
    bound _ (fun z => (h.concentrations hi t hs z).2)⟩

end ClassicalPath
end PlacementProofs
end
