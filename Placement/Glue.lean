module
public import Placement.Start

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace PlacementProofs.LocalMild
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : System Ω} {R : HeatFlow V} {k T K : ℝ}
  {a b : C(Ω,ℝ)} {c : ℝ → C(Ω,ℝ)}


variable {d : ℝ} {u v : ℝ → State Ω}

theorem glue (h : Started R k d a b c u) (hd : 0 < d) (hdt : d ≤ T)
    (hc : ∀ d > 0, ∀ t ≥ 0, d+t ≤ T → c (d+t) = R.act (k*t) (c d))
    (hv : ContinuousOn v (Icc 0 (T-d))) (h₀ : v 0 = u d)
    (he : ∀ t ∈ Icc 0 (T-d), v t = flow R k t (u d) +
      ∫ r in (0:ℝ)..t, flow R k (t-r) (force V.ν (v r))) :
    ∃ y, Started R k T a b c y := by
  let y := (Iic d).piecewise u (fun t => v (t-d))
  have left (t : ℝ) (ht : t ≤ d) : y t = u t := by simp [y,ht]
  have right (t : ℝ) (ht : d ≤ t) : y t = v (t-d) := by
    rcases ht.eq_or_lt with e|e
    · subst t
      rw [left d le_rfl,sub_self,h₀]
    simp [y,e.not_ge]
  have hy : ContinuousOn y (Ioc 0 T) := by
    apply ContinuousOn.piecewise
    · intro t ht
      have htd : t = d := frontier_Iic_subset _ ht.2
      rw [htd,sub_self,h₀]
    · rw [isClosed_Iic.closure_eq]
      exact h.cont.mono (fun _ h => ⟨h.1.1,h.2⟩)
    · rw [compl_Iic,closure_Ioi]
      exact hv.comp (continuousOn_id.sub continuousOn_const)
        (fun t h => ⟨sub_nonneg.mpr h.2,sub_le_sub_right h.1.2 _⟩)
  have hyb : ∃ B, ∀ t ∈ Ioc 0 T, ‖y t‖ ≤ B := by
    obtain ⟨M,hM⟩ := h.bounded
    obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
    refine ⟨max M N,fun t ht => ?_⟩
    rcases le_total t d with e|e
    · rw [left t e]; exact (hM t ⟨ht.1,e⟩).trans (le_max_left _ _)
    rw [right t e]
    exact (hN _ ⟨sub_nonneg.mpr e,sub_le_sub_right ht.2 _⟩).trans (le_max_right _ _)

  let w := orbit R a b c
  have hw (r : ℝ) (hr : 0 < r) (t : ℝ) (ht : 0 ≤ t) (he : r+t ≤ T) :
      w (r+t) = flow R k t (w r) := by
    have hx := V.slow.le
    have hb := hx.trans V.order
    unfold w orbit flow
    rw [hc r hr t ht he,mul_add,mul_add,add_comm (V.x*r),add_comm (V.y*r),
      R.evolution _ (mul_nonneg hx hr.le) _ (mul_nonneg hx ht),
      R.evolution _ (mul_nonneg hb hr.le) _ (mul_nonneg hb ht)]
  have early (t : ℝ) (ht : t ∈ Icc 0 d) :
      u t = w t + ∫ r in (0:ℝ)..t, flow R k (t-r) (force V.ν (y r)) := by
    rw [h.equation t ht]
    apply congrArg (w t + ·)
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ht.1] at hr
    simp only [left r (hr.2.trans ht.2)]
  have eqn (s : ℝ) (hs : s ∈ Icc 0 T) :
      y s = w s + ∫ r in (0:ℝ)..s, flow R k (s-r) (force V.ν (y r)) := by
    rcases le_total s d with hl|hl
    · rw [left _ hl]
      exact early s ⟨hs.1,hl⟩
    obtain ⟨t,ht,rfl⟩ := le_iff_exists_nonneg_add.mp hl
    have hshift : (∫ r in (0:ℝ)..t, flow R k (t-r) (force V.ν (y (d+r)))) =
        ∫ r in (0:ℝ)..t, flow R k (t-r) (force V.ν (v r)) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le ht] at hr
      simp only [right _ (le_add_of_nonneg_right hr.1),add_sub_cancel_left]
    rw [right _ (le_add_of_nonneg_right ht),add_sub_cancel_left,
      he t ⟨ht,by linarith [hs.2]⟩,convolution_split h.rate hy hyb hd ht hs.2,
      hw d hd t ht hs.2,hshift,← add_assoc,early d ⟨hd.le,le_rfl⟩]
    exact congrArg (· + _) (map_add (heatMap R k t) (w d)
      (∫ r in (0:ℝ)..d, flow R k (d-r) (force V.ν (y r))))
  have hc' (p : State Ω → C(Ω,ℝ)) (hp : Continuous p)
      (hp' : ContinuousOn (fun s => p (u s)) (Icc 0 d)) :
      ContinuousOn (fun s => p (y s)) (Icc 0 T) := by
    rw [← Icc_union_Icc_eq_Icc hd.le hdt,continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
    refine ⟨hp'.congr (fun s hs => congrArg p (left s hs.2)),?_⟩
    exact (hp.comp_continuousOn (hv.comp (continuousOn_id.sub continuousOn_const)
      (fun s (hs : s ∈ Icc d T) => ⟨sub_nonneg.mpr hs.1,sub_le_sub_right hs.2 d⟩))).congr
        (fun s hs => congrArg p (right s hs.1))
  refine ⟨y,⟨restart_of_free h.rate hy hyb hw (fun t ht => eqn t ⟨ht.1.le,ht.2⟩),
    ?_,?_,?_,hc' _ continuous_fst h.ca,hc' _ (continuous_fst.comp continuous_snd) h.cb,?_,eqn⟩⟩
  · rw [left _ hd.le,h.initialA]
  · rw [left _ hd.le,h.initialB]
  · rw [left _ hd.le,h.initialC]
  apply h.correction.congr
  filter_upwards [ge_mem_nhds hd] with s hs
  rw [left _ hs]

/-- A single uniform a priori bound, valid for every prefix, rules out
breakdown before T. We concatenate finitely many genuine local solutions. -/
theorem global_orbit (R : HeatFlow V) (hT : 0 ≤ T) (hk : 0 ≤ k)
    (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ K)
    (hc : ContinuousOn c (Ioc 0 T)) (hcap : ∀ r ∈ Ioc 0 T, ‖c r‖ ≤ K)
    (hc' : ∀ d > 0, ∀ t ≥ 0, d+t ≤ T → c (d+t) = R.act (k*t) (c d))
    (hap : ∀ t ∈ Ioc 0 T, ∀ u, Started R k t a b c u → ‖u t‖ ≤ K) :
    ∃ u, Started R k T a b c u := by
  let H := horizon V.ν K
  have hH : 0 < H := horizon_pos _ ((norm_nonneg _).trans ha)
  have localize (s : ℝ) (hs : s ∈ Icc 0 T) (h : s ≤ H) : ∃ u, Started R k s a b c u := by
    obtain ⟨u,hu,_⟩ := start_orbit R hs.1 hk h ha hb
      (hc.mono (Ioc_subset_Ioc_right hs.2))
      (fun r hr => hcap r ⟨hr.1,hr.2.trans hs.2⟩)
      (fun d hd t ht he => hc' d hd t ht (he.trans hs.2))
    exact ⟨u,hu⟩
  have steps (n : ℕ) : ∀ s ∈ Icc 0 T, s ≤ n*H → ∃ u, Started R k s a b c u := by
    induction n with
    | zero =>
      intro s hs he
      simp only [Nat.cast_zero,zero_mul] at he
      exact localize s hs (he.trans hH.le)
    | succ n ih =>
      intro s hs he
      rcases le_or_gt s H with h|h
      · exact localize s hs h
      let d := s-H
      have hd : 0 < d := sub_pos.mpr h
      have hds : d ≤ s := sub_le_self _ hH.le
      have hdt := hds.trans hs.2
      obtain ⟨u,hu⟩ := ih d ⟨hd.le,hdt⟩ (by
        rw [Nat.cast_succ,add_mul,one_mul] at he
        exact sub_le_iff_le_add.mpr he)
      have hu' := hap d ⟨hd,hdt⟩ u hu
      simp only [Prod.norm_def,max_le_iff] at hu'
      obtain ⟨v,hv,hv₀,hv',_⟩ := start_continuous (K := K) R (sub_nonneg.mpr hds) hk
        (by change s-(s-H) ≤ H; linarith) hu'.1 hu'.2.1 hu'.2.2
      refine glue hu hd hds (fun r hr t ht he => hc' r hr t ht (he.trans hs.2))
        hv' hv₀ ?_
      exact hv.equation
  obtain ⟨n,hn⟩ := exists_nat_gt (T/H)
  exact steps n T ⟨hT,le_rfl⟩ ((div_lt_iff₀ hH).mp hn).le

open HeatExtension
theorem global_rough [NormalSpace Ω] [V.μ.WeaklyRegular] [Measure.IsOpenPosMeasure V.μ]
    (E : HeatExtension R) (hT : 0 ≤ T) (hk : 0 < k)
    (hK : 1 ≤ K)
    (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ K)
    {f : Ω → ℝ} (hf : Integrable f V.μ) (hf' : ∀ᵐ z ∂V.μ, f z ∈ Icc 0 1)
    (hap : ∀ t ∈ Ioc 0 T, ∀ y,
      Started R k t a b (fun s => E.op (k*s) (hf.toL1 f)) y → ‖y t‖ ≤ K) :
    let w := fun t => E.op (k*t) (hf.toL1 f)
    ∃ u, Started R k T a b w u ∧
      Tendsto (fun t => embed V (u t).2.2) (𝓝[>] 0) (𝓝 (hf.toL1 f)) := by
  intro w
  obtain ⟨hc,hc',hl⟩ := E.rough_data hf hf' hk
  have hcap (r : ℝ) (hr : r ∈ Ioc 0 T) : ‖w r‖ ≤ K := by
    apply (ContinuousMap.norm_le _ (zero_le_one.trans hK)).mpr
    intro z
    rw [Real.norm_eq_abs,abs_of_nonneg (hc' r hr.1 z).1]
    exact (hc' r hr.1 z).2.trans hK
  obtain ⟨u,hu⟩ := global_orbit R hT hk.le ha hb
    (hc.mono fun _ h => h.1) hcap (fun d hd t h _ => by
      rw [mul_add,add_comm,E.evolution _ (mul_pos hk hd) _ (mul_nonneg hk.le h)]) hap
  refine ⟨u,hu,?_⟩
  have hu' := ((embed V).continuous.continuousAt.comp hu.correction).continuousWithinAt
    (s := Ioi 0) |>.tendsto
  simpa only [Function.comp_apply,hu.initialC,sub_self,map_zero,zero_add,map_sub,
    sub_add_cancel] using hu'.add hl

end PlacementProofs.LocalMild
end
