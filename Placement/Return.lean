module
public import Placement.Reference

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology

noncomputable section
namespace PlacementProofs

/-- In backward elapsed time r the history is A(r)=c̄(T-r). -/
theorem actual_pairing {A p q : ℝ → ℝ} {r d : ℝ} {w : ℝ × ℝ} {f : ℝ → ℝ × ℝ}
    (hr : 0 ≤ r) (h : Adjoint A p q d)
    (hf : ModeSolution (fun t => A (r-t)) d w f) :
    (f r).1 = p r*w.1 - q r*w.2 := by
  let B := fun t => p (r-t)*(f t).1 - q (r-t)*(f t).2
  have hb : ∀ t ∈ uIcc 0 r, HasDerivAt B ((fun _ => (0 : ℝ)) t) t := by
    rw [uIcc_of_le hr]
    intro t ht
    have hrt := sub_nonneg.mpr ht.2
    have hp := (h.2.2.1 (r-t) hrt).comp t ((hasDerivAt_id' t).const_sub r)
    have hq := (h.2.2.2 (r-t) hrt).comp t ((hasDerivAt_id' t).const_sub r)
    have hx : HasDerivAt (fun u => (f u).1) (-A (r-t)*((f t).1+(f t).2)) t := by
      simpa using! (hf.2 t ht.1).hasFDerivAt.fst.hasDerivAt
    have hy : HasDerivAt (fun u => (f u).2)
        (A (r-t)*((f t).1-3*(f t).2)-d*(f t).2) t := by
      simpa using! (hf.2 t ht.1).hasFDerivAt.snd.hasDerivAt
    convert (hp.mul hx).sub (hq.mul hy) using 1
    · rfl
    simp only [Function.comp_apply]
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hb intervalIntegrable_const
  simp [B,h.1,h.2.1,hf.1] at eq
  linarith

theorem actual_adjoint_exists {d : ℝ} {A : ℝ → ℝ} (hd : 0 ≤ d)
    (hc : Continuous A) (ha : ∀ t, A t ∈ Icc 0 1) :
    ∃ p q, Adjoint A p q d := by
  obtain ⟨f,hf⟩ := mode_exists ha hc hd (1,0)
  refine ⟨fun t => (f t).1, fun t => (f t).2, congrArg Prod.fst hf.1,
    congrArg Prod.snd hf.1, fun t ht => ?_, fun t ht => ?_⟩
  · simpa using! (hf.2 t ht).hasFDerivAt.fst.hasDerivAt
  · simpa using! (hf.2 t ht).hasFDerivAt.snd.hasDerivAt

private theorem adj_mode {A p q : ℝ → ℝ} {d t : ℝ} (h : Adjoint A p q d) (ht : 0 ≤ t) :
    ModeAt A d (fun r => (p r,q r)) t :=
  (h.2.2.1 t ht).prodMk (h.2.2.2 t ht)

theorem row_unit {A p q : ℝ → ℝ} {d r : ℝ} (hd : 0 ≤ d)
    (ha : ∀ t ≥ 0, 0 ≤ A t) (h : Adjoint A p q d) (hr : 0 ≤ r) :
    |p r| ≤ 1 ∧ |q r| ≤ 1 := by
  have hle := mode_amplitude hr hd (fun t ht => ha t ht.1) (fun _ ht => adj_mode h ht.1)
  have hu := (dist_le_amplitude (p r,q r) 0).trans
    (by rw [sub_zero]; exact hle : amplitude ((p r,q r)-0) ≤ amplitude (p 0,q 0))
  simpa [Prod.dist_eq, Real.dist_eq,max_le_iff,h.1,h.2.1,amplitude] using hu

/-- Pointwise convergence of the reversed catalyst histories implies convergence
of the first rows of their evolution operators on every finite interval. -/
theorem row_limit {ν s d : ℝ} {A p q : ℕ → ℝ → ℝ} {P Q : ℝ → ℝ}
    (hd : 0 ≤ d) (ha : ∀ n, Continuous (A n))
    (hb : ∀ n t, 0 ≤ t → A n t ∈ Icc 0 1)
    (hl : ∀ t > 0, Tendsto (fun n => A n t) atTop (𝓝 (gate ν (s-t))))
    (h : ∀ n, Adjoint (A n) (p n) (q n) d)
    (H : Adjoint (fun t => gate ν (s-t)) P Q d) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n => (p n r,q n r)) atTop (𝓝 (P r,Q r)) := by
  let E := fun n t => |A n t-gate ν (s-t)|
  have hc (n) : Continuous (E n) := by
    unfold E gate
    fun_prop (disch := intros; positivity)
  have hi : Tendsto (fun n => ∫ t in (0:ℝ)..r, E n t) atTop (𝓝 0) := by
    simp_rw [intervalIntegral.integral_of_le hr]
    have hz : (0:ℝ) = ∫ _ in Ioc (0:ℝ) r, (0:ℝ) := by simp
    conv_rhs => rw [hz]
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => (hc n).aestronglyMeasurable) (integrableOn_const (by simp))
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hx := hb n t ht.1.le
      have hy := gate_bounds ν (s-t)
      simp only [E, Real.norm_eq_abs,abs_abs,abs_le]
      constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simpa [E] using ((hl t ht.1).sub_const (gate ν (s-t))).abs
  rw [tendsto_iff_dist_tendsto_zero]
  have hi' : Tendsto (fun n => 4 * ∫ t in (0:ℝ)..r, E n t) atTop (𝓝 0) := by
    simpa using hi.const_mul 4
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hi'
  apply (dist_le_amplitude _ _).trans
  have hs := history_stability hr hd (fun t ht => (hb n t ht.1).1)
    (fun t _ => (gate_bounds ν (s-t)).1.le) (hc n)
    (fun _ ht => adj_mode (h n) ht.1) (fun _ ht => adj_mode H ht.1)
    (by norm_num) reaction_bound (by simp [amplitude,H.1,H.2.1])
  simpa [E,(h n).1,(h n).2.1,H.1,H.2.1,show amplitude 0 = 0 by simp [amplitude]] using hs

/-- Z is the rescaled catalyst harmonic and M the mean divided by m_T,
both evaluated at time T-r. -/
def returnTerm (x b : ℝ) (Z p q : ℝ → ℝ) (M : ℝ → ℝ × ℝ) (r : ℝ) :=
  exp (-(x-b)*r) * Z r *
    (p r * (reaction (M r)).1 - q r * (reaction (M r)).2)

def finiteReturn (x b T : ℝ) (Z p q : ℝ → ℝ) (M : ℝ → ℝ × ℝ) :=
  ∫ r in Ioc 0 T, returnTerm x b Z p q M r

/-- An exponential majorant uniform in the mixing rate. Only boundedness of Z
is needed when the gap x-b is uniformly positive. -/
theorem returnTerm_bound {x b η C r : ℝ} {Z p q : ℝ → ℝ} {M : ℝ → ℝ × ℝ}
    (hr : 0 ≤ r) (hb : η ≤ x-b) (hz : |Z r| ≤ C) (hm : amplitude (M r) ≤ C)
    (hp : |p r| ≤ 1) (hq : |q r| ≤ 1) :
    ‖returnTerm x b Z p q M r‖ ≤ (C*(8*C))*exp (-η*r) := by
  have hy := (dist_le_amplitude (reaction (M r)) 0).trans (by
    rw [sub_zero]
    exact (reaction_bound _).trans (mul_le_mul_of_nonneg_left hm (by norm_num)) :
    amplitude (reaction (M r)-0) ≤ 4*C)
  simp only [Prod.dist_eq,Real.dist_eq,Prod.fst_zero,Prod.snd_zero,sub_zero,max_le_iff] at hy
  have hs : |p r * (reaction (M r)).1 - q r * (reaction (M r)).2| ≤ 8*C := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    linarith [mul_le_of_le_one_left (abs_nonneg (reaction (M r)).1) hp,
      mul_le_of_le_one_left (abs_nonneg (reaction (M r)).2) hq, hy.1,hy.2]
  unfold returnTerm
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (exp_pos _),mul_comm (C*(8*C)),← mul_assoc]
  have hC := (abs_nonneg _).trans hz
  have he : exp (-(x-b)*r) ≤ exp (-η*r) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hb) hr)
  exact mul_le_mul (mul_le_mul he hz (by positivity) (by positivity)) hs
    (abs_nonneg _) (by positivity)

private theorem term_limit {x ν s r b₀ f₀ g₀ : ℝ} {b : ℕ → ℝ}
    {Z p q : ℕ → ℝ → ℝ} {M : ℕ → ℝ → ℝ × ℝ} {P Q : ℝ → ℝ}
    (hb : Tendsto b atTop (𝓝 b₀))
    (hz : Tendsto (fun n => Z n r) atTop (𝓝 (f₀*(gate ν (s-r)*(1-gate ν (s-r))))))
    (hm : Tendsto (fun n => M n r) atTop
      (𝓝 (g₀ • reactionFlow (exposure ν (s-r)) (reaction (1,0)))))
    (hp : Tendsto (fun n => (p n r,q n r)) atTop (𝓝 (P r,Q r))) :
    Tendsto (fun n => returnTerm x (b n) (Z n) (p n) (q n) (M n) r) atTop
      (𝓝 ((f₀*g₀)*kernelDensity ν s x b₀ P Q r)) := by
  have he := Real.continuous_exp.continuousAt.tendsto.comp (((hb.const_sub x).neg).mul_const r)
  have hj := (show Continuous reaction by unfold reaction; fun_prop).continuousAt.tendsto.comp hm
  have hl := (he.mul hz).mul ((hp.fst_nhds.mul hj.fst_nhds).sub (hp.snd_nhds.mul hj.snd_nhds))
  convert hl using 2
  · rfl
  simp [kernelDensity,coupling,reaction]
  ring

private theorem return_dct {ν s x d η C b₀ f₀ g₀ : ℝ} {T b : ℕ → ℝ}
    {Z p q A : ℕ → ℝ → ℝ} {M : ℕ → ℝ → ℝ × ℝ} {P Q : ℝ → ℝ}
    (hd : 0 ≤ d) (hη : 0 < η) (ht : Tendsto T atTop atTop)
    (hgap : ∀ n, η ≤ x-b n) (hb : Tendsto b atTop (𝓝 b₀))
    (hz : ∀ r > 0, Tendsto (fun n => Z n r) atTop (𝓝 (f₀*(gate ν (s-r)*(1-gate ν (s-r))))))
    (hm : ∀ r > 0, Tendsto (fun n => M n r) atTop
      (𝓝 (g₀ • reactionFlow (exposure ν (s-r)) (reaction (1,0)))))
    (hp : ∀ r > 0, Tendsto (fun n => (p n r,q n r)) atTop (𝓝 (P r,Q r)))
    (ha : ∀ n t, 0 ≤ t → 0 ≤ A n t) (h : ∀ n, Adjoint (A n) (p n) (q n) d)
    (hc : ∀ n, ContinuousOn (Z n) (Ioc 0 (T n)) ∧ ContinuousOn (M n) (Ioc 0 (T n)))
    (hB : ∀ n r, r ∈ Ioc 0 (T n) → |Z n r| ≤ C ∧ amplitude (M n r) ≤ C) :
    Tendsto (fun n => finiteReturn x (b n) (T n) (Z n) (p n) (q n) (M n)) atTop
      (𝓝 ((f₀*g₀)*returnKernel ν s x b₀ P Q)) := by
  let F := fun n => returnTerm x (b n) (Z n) (p n) (q n) (M n)
  let G := fun n => (Ioc 0 (T n)).indicator (F n)
  have eq (n) : finiteReturn x (b n) (T n) (Z n) (p n) (q n) (M n) =
      ∫ r in Ioi (0:ℝ), G n r := by
    unfold G
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
    rfl
  simp_rw [eq]
  unfold returnKernel
  rw [← integral_const_mul]
  have he := integrableOn_exp_mul_Ioi (a := -η) (by linarith) 0
  refine tendsto_integral_of_dominated_convergence (fun r => C*(8*C)*exp (-η*r))
    ?_ (he.const_mul _) ?_ ?_
  · intro n
    have hcp : ContinuousOn (p n) (Ioc 0 (T n)) :=
      fun t ht => ((h n).2.2.1 t ht.1.le).continuousAt.continuousWithinAt
    have hcq : ContinuousOn (q n) (Ioc 0 (T n)) :=
      fun t ht => ((h n).2.2.2 t ht.1.le).continuousAt.continuousWithinAt
    have hcz := (hc n).1
    have hcm := (hc n).2
    have hcf : ContinuousOn (F n) (Ioc 0 (T n)) := by
      unfold F returnTerm reaction
      fun_prop
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
      (hcf.aestronglyMeasurable measurableSet_Ioc)
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    by_cases hr' : r ∈ Ioc 0 (T n)
    · rw [show G n r = F n r from indicator_of_mem hr' _]
      have hn := row_unit hd (ha n) (h n) hr'.1.le
      exact returnTerm_bound hr'.1.le (hgap n) (hB n r hr').1 (hB n r hr').2 hn.1 hn.2
    · rw [show G n r = 0 from indicator_of_notMem hr' _, norm_zero]
      exact mul_nonneg (by nlinarith [sq_nonneg C]) (exp_pos _).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    apply (term_limit (x := x) hb (hz r hr) (hm r hr) (hp r hr)).congr'
    filter_upwards [ht.eventually (eventually_ge_atTop r)] with n hn
    exact (indicator_of_mem (show r ∈ Ioc 0 (T n) from ⟨hr,hn⟩) (F n)).symm

/-- The normalized return term for varying profiles and mixing rates. The
harmonic overlap f and the deposited overlap g may vary independently.
Taking g=f yields the squared coefficient. No limits of b, f or g are assumed. -/
theorem return_limit {ν s x d η C : ℝ} {T b f g : ℕ → ℝ}
    {Z p q A : ℕ → ℝ → ℝ} {M : ℕ → ℝ → ℝ × ℝ}
    (hν : 0 < ν) (hd : 0 ≤ d) (hη : 0 < η) (ht : Tendsto T atTop atTop)
    (hb : ∀ n, b n ∈ Icc 0 (x-η))
    (hfg : ∀ n, |f n| ≤ C ∧ |g n| ≤ C)
    (ha : ∀ n, Continuous (A n)) (hab : ∀ n t, 0 ≤ t → A n t ∈ Icc 0 1)
    (hl : ∀ r > 0, Tendsto (fun n => A n r) atTop (𝓝 (gate ν (s-r))))
    (h : ∀ n, Adjoint (A n) (p n) (q n) d)
    (hc : ∀ n, ContinuousOn (Z n) (Ioc 0 (T n)) ∧ ContinuousOn (M n) (Ioc 0 (T n)))
    (hB : ∀ n r, r ∈ Ioc 0 (T n) → |Z n r| ≤ C ∧ amplitude (M n r) ≤ C)
    (hz : ∀ r > 0, Tendsto (fun n =>
      Z n r - f n*(gate ν (s-r)*(1-gate ν (s-r)))) atTop (𝓝 0))
    (hm : ∀ r > 0, Tendsto (fun n => M n r -
      g n • reactionFlow (exposure ν (s-r)) (reaction (1,0))) atTop (𝓝 0)) :
    Tendsto (fun n => finiteReturn x (b n) (T n) (Z n) (p n) (q n) (M n) -
      (f n*g n)*forwardKernel ν s x (b n) hd) atTop (𝓝 0) := by
  obtain ⟨P,Q,H⟩ := adjoint_exists ν s hd
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hcompact : IsCompact ((Icc 0 (x-η)) ×ˢ ((Icc (-C) C) ×ˢ (Icc (-C) C))) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨⟨b₀,f₀,g₀⟩,h₀,ms,hms,lim⟩ := hcompact.tendsto_subseq
    (x := fun n => (b (ns n),f (ns n),g (ns n)))
    (fun n => ⟨hb _,abs_le.mp (hfg _).1,abs_le.mp (hfg _).2⟩)
  let j := ns ∘ ms
  have hj : Tendsto j atTop atTop := hns.comp hms.tendsto_atTop
  have bl : Tendsto (fun n => b (j n)) atTop (𝓝 b₀) := lim.fst_nhds
  have fl : Tendsto (fun n => f (j n)) atTop (𝓝 f₀) := lim.snd_nhds.fst_nhds
  have gl : Tendsto (fun n => g (j n)) atTop (𝓝 g₀) := lim.snd_nhds.snd_nhds
  have bg : b₀ < x := by
    have : b₀ ≤ x-η := h₀.1.2
    linarith
  have hlim := return_dct (ν := ν) (s := s) (x := x) (f₀ := f₀) (g₀ := g₀)
    (T := T ∘ j) (p := p ∘ j) (q := q ∘ j) (A := A ∘ j) (Z := Z ∘ j) (M := M ∘ j)
    hd hη (ht.comp hj) (fun n => by linarith [(hb (j n)).2]) bl
    (fun r hr => by
      have hh := ((hz r hr).comp hj).add (fl.mul_const (gate ν (s-r)*(1-gate ν (s-r))))
      simpa [Function.comp_def] using hh)
    (fun r hr => by
      have hh := ((hm r hr).comp hj).add (gl.smul_const
        (reactionFlow (exposure ν (s-r)) (reaction (1,0))))
      simpa [Function.comp_def] using hh)
    (fun r hr => (row_limit hd ha hab hl h H hr.le).comp hj) (fun n t hn => (hab (j n) t hn).1)
    (fun n => h (j n)) (fun n => hc (j n)) (fun n => hB (j n))
  rw [← forwardKernel_eq hd H] at hlim
  have kval := (forwardKernel_continuousAt s hν hd bg).tendsto.comp bl
  refine ⟨ms, ?_⟩
  simpa [j,Function.comp_def] using hlim.sub ((fl.mul gl).mul kval)

end PlacementProofs
end

