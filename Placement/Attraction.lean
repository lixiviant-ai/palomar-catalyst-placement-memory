module
public import Placement.Observation

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]
namespace WindowPath
variable {V : System Ω} {R : HeatFlow V} {T U k t s r : ℝ} {u : Trajectory Ω}
  {w : Initial Ω} (h : WindowPath R T U k w u)

private theorem left_slope {f : ℝ → ℝ} {D : ℝ} (hs : r < s)
    (hm : ∀ q ∈ Icc r s, f q ≤ f s) (hd : HasDerivAt f D s) : 0 ≤ D := by
  apply ge_of_tendsto hd.tendsto_slope_zero_left
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (sub_neg.mpr hs))] with z hz hz'
  change z < 0 at hz
  change r-s < z at hz'
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hz.le)
    (sub_nonpos.mpr (hm _ ⟨by linarith, by linarith⟩))

include h in
private theorem da (hs : s ∈ Ioo 0 U) (z : Ω) :
    HasDerivAt (fun t => u.a t z)
      (V.x * V.L (u.a s) z + u.c s z *
       (-(1+w.2*u.b s z)*u.a s z-u.b s z)) s := by
  have hd := (ContinuousMap.evalCLM ℝ z : C(Ω,ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
    (h.eqn s hs).first
  convert hd using 1
  · rfl
  change _ = ((V.x • V.L (u.a s) + u.c s * sourceA w.2 (u.a s) (u.b s)) z)
  simp only [sourceA,ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.mul_apply,
    ContinuousMap.sub_apply,smul_eq_mul,ContinuousMap.neg_apply]
  ring

include h in
private theorem db (hs : s ∈ Ioo 0 U) (z : Ω) :
    HasDerivAt (fun t => u.b t z)
      (V.y * V.L (u.b s) z + u.c s z *
       ((1+w.2*u.b s z)*u.a s z-(2*(1+w.2*u.b s z)+1)*u.b s z)) s := by
  have hd := (ContinuousMap.evalCLM ℝ z : C(Ω,ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
    (h.eqn s hs).second
  convert hd using 1
  · rfl
  change _ = ((V.y • V.L (u.b s) + u.c s * sourceB w.2 (u.a s) (u.b s)) z)
  have h3 : (3:C(Ω,ℝ)) z = 3 := by rfl
  have h2 : (2:C(Ω,ℝ)) z = 2 := by rfl
  simp only [sourceB,ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.mul_apply,
    ContinuousMap.sub_apply,smul_eq_mul,ContinuousMap.pow_apply,h3,h2]
  ring

omit [MeasurableSpace Ω] [BorelSpace Ω] in
private theorem jointly {a : ℝ → C(Ω,ℝ)} (ha : ContinuousOn a (Icc 0 U))
    (hr : 0 ≤ r) (ht : t ≤ U) :
    ContinuousOn (fun p : ℝ × Ω => a p.1 p.2) (Icc r t ×ˢ univ) := by
  have hu : ContinuousOn (fun p : ℝ × Ω => a p.1) (Icc r t ×ˢ univ) :=
    ha.comp continuous_fst.continuousOn (fun _ h => ⟨hr.trans h.1.1,h.1.2.trans ht⟩)
  exact continuous_eval.comp_continuousOn (hu.prodMk continuous_snd.continuousOn)

include h in
/-- In six units of time with c at least one half, B rises above
three fifths everywhere. The moving floor increases by 1/10 per unit
while the reaction below it contributes at least 7/50. -/
theorem floorB (hi : ∀ z, 0 ≤ 1+w.2*V.ψ z) (hr : 0 < r) (ht : r+6 < U)
    (hc : ∀ q ∈ Icc r (r+6), ∀ z, 1/2 ≤ u.c q z) :
    ∀ z, 3/5 ≤ 1+w.2*u.b (r+6) z := by
  intro z
  by_contra! hn
  let F (p : ℝ × Ω) := (p.1-r)/10 - (1+w.2*u.b p.1 p.2)
  have hcon : ContinuousOn F (Icc r (r+6) ×ˢ univ) :=
    ((continuous_fst.sub continuous_const).div_const _).continuousOn.sub
      (continuousOn_const.add (continuousOn_const.mul (jointly h.cb hr.le ht.le)))
  have hz : (r+6,z) ∈ Icc r (r+6) ×ˢ (univ : Set Ω) := ⟨⟨by linarith,le_rfl⟩,trivial⟩
  obtain ⟨⟨s,x⟩,⟨hs,_⟩,hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn ⟨_,hz⟩ hcon
  change s ∈ Icc r (r+6) at hs
  have hst : s ∈ Ioo 0 U := ⟨hr.trans_le hs.1,hs.2.trans_lt ht⟩
  have hpos : 0 < (s-r)/10 - (1+w.2*u.b s x) :=
    lt_of_lt_of_le (by unfold F; dsimp only; linarith : 0 < F (r+6,z)) (hm hz)
  have hb := h.positiveB s hst x
  have hhigh : 1+w.2*u.b s x < 3/5 := by linarith [hs.2]
  have hleft : r < s := by linarith
  have hl := R.affine_min (δ := w.2) (z := x) (h.rb s hst) (by
    intro y
    have he : F (s,y) ≤ F (s,x) := hm (show (s,y) ∈ Icc r (r+6) ×ˢ (univ : Set Ω) from ⟨hs,trivial⟩)
    simp only [F] at he
    linarith)
  have ha := R.positiveA (δ := w.2) (by rw [h.a₀]; exact hi) h.ca h.cb h.ra h.eqn h.rangeC
    s ⟨hst.1.le,hst.2.le⟩ x
  have hreact : 7/25 ≤ (1+w.2*u.a s x)*(1+w.2*u.b s x)+1-2*(1+w.2*u.b s x)^2 := by
    nlinarith only [mul_nonneg ha hb,pow_le_pow_left₀ hb hhigh.le 2]
  have lower := mul_le_mul (hc s hs x) hreact (by norm_num : (0:ℝ) ≤ 7/25)
    (h.rangeC s ⟨hst.1,hst.2.le⟩ x).1
  have hdiff := mul_nonneg (V.slow.le.trans V.order) hl
  have hd := (((hasDerivAt_id' s).sub_const r).div_const 10).sub
    (((h.db hst x).const_mul w.2).const_add 1)
  have hp := left_slope (f := fun q => F (q,x)) hleft (fun q hq => hm (show (q,x) ∈ Icc r (r+6) ×ˢ (univ : Set Ω)
    from ⟨⟨hq.1,hq.2.trans hs.2⟩,trivial⟩)) hd
  linarith only [lower,hdiff,hp]

/-- At a positive maximum of the weighted absolute value of a component,
diffusion can only reduce its outward derivative. -/
private theorem outward {a : ℝ → C(Ω,ℝ)} {D Z : ℝ} {x : Ω}
    (hleft : r < s) (hra : R.regular (a s)) (hd : 0 ≤ D)
    (ha : HasDerivAt (fun q => a q x) (D * V.L (a s) x + Z) s)
    (hm : ∀ q ∈ Icc r s, ∀ y, exp (q/40)*|a q y| ≤ exp (s/40)*|a s x|) :
    ∃ σ : ℝ, |σ| = 1 ∧ σ*a s x = |a s x| ∧ 0 ≤ |a s x|/40 + σ*Z := by
  obtain ⟨σ,hσ,hs⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ*a s x = |a s x| := by
    rcases le_total 0 (a s x) with e|e
    · exact ⟨1,abs_one,by rw [abs_of_nonneg e,one_mul]⟩
    exact ⟨-1,by norm_num,by rw [abs_of_nonpos e,neg_one_mul]⟩
  have hh (q : ℝ) (y : Ω) : σ*a q y ≤ |a q y| :=
    (le_abs_self _).trans (by rw [abs_mul,hσ,one_mul])
  have hl := R.affine_min (δ := -σ) (z := x) hra (by
    intro y
    rw [neg_mul,neg_mul,neg_le_neg_iff,hs]
    exact (hh s y).trans (le_of_mul_le_mul_left (hm s ⟨hleft.le,le_rfl⟩ y) (exp_pos _)))
  rw [neg_mul,neg_nonneg] at hl
  let F (q : ℝ) := exp (q/40)*(σ*a q x)
  have hs' (q : ℝ) (hq : q ∈ Icc r s) : F q ≤ F s := by
    unfold F
    rw [hs]
    exact (mul_le_mul_of_nonneg_left (hh q x) (exp_pos _).le).trans (hm q hq x)
  have hp := left_slope hleft hs'
    (((hasDerivAt_id' s).div_const 40).exp.mul (ha.const_mul σ))
  refine ⟨σ,hσ,hs,?_⟩
  rw [hs] at hp
  apply nonneg_of_mul_nonneg_right _ (exp_pos (s/40))
  linarith only [hp,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (exp_pos (s/40)).le hd) hl]

private theorem forceA {a b B c σ : ℝ} (hb : 3/5 ≤ B) (hc : 1/2 ≤ c)
    (hp : 0 < |a|) (hm : 2*|b| ≤ |a|)
    (hσ : |σ| = 1) (he : σ*a = |a|) :
    |a|/40 + σ*(c*(-B*a-b)) < 0 := by
  have hu : -σ*b ≤ |b| := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_neg,hσ,one_mul]
  have h : σ*(-B*a-b) ≤ -|a|/10 := by
    have e : σ*(-B*a-b) = -B*|a| + -σ*b := by rw [← he]; ring
    rw [e]
    linarith only [hu,hm,mul_le_mul_of_nonneg_right hb hp.le]
  linarith only [hp,mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ c),
    mul_le_mul_of_nonneg_right hc hp.le]

private theorem forceB {a b B c σ : ℝ} (hb : 3/5 ≤ B) (hc : 1/2 ≤ c)
    (hp : 0 < |b|) (hm : |a| ≤ 2*|b|)
    (hσ : |σ| = 1) (he : σ*b = |b|) :
    |b|/40 + σ*(c*(B*a-(2*B+1)*b)) < 0 := by
  have hu : σ*a ≤ |a| := by
    apply (le_abs_self _).trans
    rw [abs_mul,hσ,one_mul]
  have h : σ*(B*a-(2*B+1)*b) ≤ -|b| := by
    have e : σ*(B*a-(2*B+1)*b) = B*(σ*a) - (2*B+1)*|b| := by rw [← he]; ring
    rw [e]
    linarith only [mul_le_mul_of_nonneg_left (hu.trans hm) (by linarith : 0 ≤ B)]
  linarith only [hp,mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ c),
    mul_le_mul_of_nonneg_right hc hp.le]

include h in
/-- A weighted sup norm works for every B above three fifths, without
an upper bound on B. The weights 1 and 2 exploit the exact cancellation
between B a and 2B b at a maximum of the second component. -/
theorem exponential (hr : 0 < r) (hrt : r ≤ t) (ht : t < U)
    (hc : ∀ q ∈ Icc r t, ∀ z, 1/2 ≤ u.c q z)
    (hb : ∀ q ∈ Icc r t, ∀ z, 3/5 ≤ 1+w.2*u.b q z) :
    max ‖u.a t‖ (2*‖u.b t‖) ≤ exp (r/40)*max ‖u.a r‖ (2*‖u.b r‖) / exp (t/40) := by
  let F (p : ℝ × Ω) := exp (p.1/40)*max |u.a p.1 p.2| (2*|u.b p.1 p.2|)
  let M := exp (r/40)*max ‖u.a r‖ (2*‖u.b r‖)
  have hM : 0 ≤ M := by unfold M; positivity
  have hcon : ContinuousOn F (Icc r t ×ˢ univ) :=
    (continuous_fst.div_const _).rexp.continuousOn.mul
      ((jointly h.ca hr.le ht.le).abs.sup (continuousOn_const.mul (jointly h.cb hr.le ht.le).abs))
  have hf (z : Ω) : F (t,z) ≤ M := by
    by_contra! hn
    have hz : (t,z) ∈ Icc r t ×ˢ (univ : Set Ω) := ⟨⟨hrt,le_rfl⟩,trivial⟩
    obtain ⟨⟨s,x⟩,⟨hs,_⟩,hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn ⟨_,hz⟩ hcon
    change s ∈ Icc r t at hs
    have high : M < F (s,x) := hn.trans_le (hm hz)
    have hleft : r < s := hs.1.lt_of_ne (by
      intro e
      subst s
      apply high.not_ge
      exact mul_le_mul_of_nonneg_left (max_le_max
        ((u.a r).norm_coe_le_norm x) (mul_le_mul_of_nonneg_left
          ((u.b r).norm_coe_le_norm x) (by norm_num : (0:ℝ) ≤ 2))) (exp_pos _).le)
    have hst : s ∈ Ioo 0 U := ⟨hr.trans hleft,hs.2.trans_lt ht⟩
    have hpos : 0 < max |u.a s x| (2*|u.b s x|) :=
      pos_of_mul_pos_right (hM.trans_lt high) (exp_pos _).le
    have hn' (q : ℝ) (hq : q ∈ Icc r s) (y : Ω) :
        exp (q/40)*max |u.a q y| (2*|u.b q y|) ≤
        exp (s/40)*max |u.a s x| (2*|u.b s x|) :=
      hm (show (q,y) ∈ Icc r t ×ˢ (univ : Set Ω) from ⟨⟨hq.1,hq.2.trans hs.2⟩,trivial⟩)
    rcases le_total (2*|u.b s x|) |u.a s x| with e|e
    · rw [max_eq_left e] at hpos
      obtain ⟨σ,hσ,he,hout⟩ := outward hleft (h.ra s hst) V.slow.le (h.da hst x) (by
        intro q hq y
        have hh := hn' q hq y
        rw [max_eq_left e] at hh
        exact le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (exp_pos _).le) hh)
      exact (forceA (hb s hs x) (hc s hs x) hpos e hσ he).not_ge hout
    rw [max_eq_right e] at hpos
    obtain ⟨σ,hσ,he,hout⟩ := outward hleft (h.rb s hst) (V.slow.le.trans V.order) (h.db hst x) (by
      intro q hq y
      have hh := hn' q hq y
      rw [max_eq_right e] at hh
      have hq' := le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (exp_pos _).le) hh
      linarith only [hq'])
    exact (forceB (hb s hs x) (hc s hs x) (by linarith only [hpos]) e hσ he).not_ge hout
  have hp := div_nonneg hM (exp_pos (t/40)).le
  have hu (z : Ω) : max |u.a t z| (2*|u.b t z|) ≤ M / exp (t/40) :=
    (le_div_iff₀ (exp_pos _)).mpr (by rw [mul_comm]; exact hf z)
  apply max_le
  · apply (ContinuousMap.norm_le _ hp).mpr
    exact fun z => (le_max_left _ _).trans (hu z)
  · rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    apply (ContinuousMap.norm_le _ (div_nonneg hp (by norm_num))).mpr
    intro z
    rw [Real.norm_eq_abs,le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
    exact (le_max_right _ _).trans (hu z)

end WindowPath

open CatalystPlacement
namespace Continuation
variable {V : Vessel Ω} {H : Heat V} {b : Trials H}
  {w : ℕ → (Ω → ℝ) × ℝ} {u : ℕ → CatalystPlacement.Fields Ω}

theorem substrates (h : Continuation b w u) (i : ℕ) (hw : w i ∈ seeds V (b.T i))
    (hc : ∀ᶠ t in atTop, ∀ z, 1/2 ≤ (u i).c t z) :
    Tendsto (u i).a atTop (𝓝 0) ∧ Tendsto (u i).b atTop (𝓝 0) := by
  obtain ⟨d,hd⟩ := eventually_atTop.1 hc
  let r := max d 1 + 6
  have hr : 0 < r := by unfold r; linarith [le_max_right d 1]
  have hi (z : Ω) : 0 ≤ 1+(w i).2*V.ψ z := by
    rcases le_total 0 (V.ψ z) with he|he
    · exact add_nonneg zero_le_one (mul_nonneg hw.2.1.le he)
    exact (V.initial z).trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right hw.2.2 he))
  let M := exp (r/40)*max ‖(u i).a r‖ (2*‖(u i).b r‖)
  have hg : Tendsto (fun t : ℝ => M/exp (t/40)) atTop (𝓝 0) := by
    have hs : Tendsto (fun t : ℝ => t/40) atTop atTop :=
      tendsto_id.atTop_div_const (by norm_num)
    exact tendsto_const_nhds.div_atTop (tendsto_exp_atTop.comp hs)
  have he : ∀ᶠ t in atTop, max ‖(u i).a t‖ (2*‖(u i).b t‖) ≤ M/exp (t/40) := by
    filter_upwards [eventually_ge_atTop r] with t ht
    have hp := h.path i (t+1) (by linarith)
    refine hp.exponential hr ht (by linarith) (fun q hq => hd q (by
      unfold r at hq; linarith [hq.1,le_max_left d 1])) ?_
    intro q hq z
    have hq' : max d 1 + 6 ≤ q := hq.1
    have hq₀ : 0 < q-6 := by linarith [le_max_right d 1]
    have hx := hp.floorB hi hq₀ (by linarith [hq.2])
      (fun s hs => hd s (by linarith [le_max_left d 1,hs.1])) z
    rw [sub_add_cancel] at hx
    exact hx
  constructor
  · exact squeeze_zero_norm' (he.mono fun t ht => (le_max_left _ _).trans ht) hg
  · apply squeeze_zero_norm' _ hg
    filter_upwards [he] with t ht
    exact le_trans (by linarith [norm_nonneg ((u i).b t)] : ‖(u i).b t‖ ≤ 2*‖(u i).b t‖)
      ((le_max_right _ _).trans ht)

theorem attraction (h : Continuation b w u) (i : ℕ) (hw : w i ∈ seeds V (b.T i))
    (hlim : Tendsto (u i).c atTop (𝓝 1)) :
    Tendsto (fun t => 1+(w i).2 • (u i).a t) atTop (𝓝 1) ∧
    Tendsto (fun t => 1+(w i).2 • (u i).b t) atTop (𝓝 1) := by
  have hc : ∀ᶠ t in atTop, ∀ z, 1/2 ≤ (u i).c t z := by
    filter_upwards [Metric.tendsto_nhds.mp hlim (1/2) (by norm_num)] with t ht
    intro z
    rw [dist_eq_norm] at ht
    have he := (((u i).c t-1).norm_coe_le_norm z).trans_lt ht
    rw [ContinuousMap.sub_apply,ContinuousMap.one_apply,Real.norm_eq_abs,abs_lt] at he
    linarith [he.1]
  obtain ⟨ha,hb⟩ := h.substrates i hw hc
  exact ⟨by simpa using (ha.const_smul (w i).2).const_add (1:C(Ω,ℝ)),
    by simpa using (hb.const_smul (w i).2).const_add (1:C(Ω,ℝ))⟩

end Continuation
end PlacementProofs
end
