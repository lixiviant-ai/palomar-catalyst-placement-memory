module

public import Placement.Fluctuation
public import Placement.Threshold

@[expose] public section

open Real Filter MeasureTheory Set
open scoped Topology

namespace PlacementProofs

variable {a b t T ν C K B M : ℝ} {n : ℕ}

theorem heatCap_continuous (hn : 0 < n) (hC : 0 < C) (hν : 0 < ν) (hb : 0 < b) (T : ℝ) :
    ContinuousOn (heatCap n C ν T b) (Icc 0 T) := by
  intro t ht
  rcases ht.1.eq_or_lt with ht0 | ht0
  · subst t
    have hpow : Tendsto (fun r : ℝ => (b*r)^(-(n:ℝ)/2)) (𝓝[>] 0) atTop := by
      refine (tendsto_rpow_neg_nhdsGT_zero
        (div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity : 0 < (n:ℝ))) (by norm_num : (0:ℝ) < 2))).comp
          (f := fun r : ℝ => b*r) ?_
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have hw : Tendsto (fun r : ℝ => b*r) (𝓝 0) (𝓝 (b*0)) :=
          (show ContinuousAt (fun r : ℝ => b*r) 0 by fun_prop).tendsto
        rw [mul_zero] at hw
        exact hw.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hb hr
    have h := eventually_nhdsWithin_iff.mp
      (hpow.eventually (eventually_ge_atTop (1/(C*exp (ν*(0-T))))))
    suffices he : heatCap n C ν T b =ᶠ[𝓝 0] fun _ => 1 from
      (continuousAt_const.congr_of_eventuallyEq he).continuousWithinAt
    filter_upwards [h] with r hr
    unfold heatCap
    split
    · next hp =>
      apply min_eq_left
      have hs := (div_le_iff₀ (by positivity : 0 < C * exp (ν*(0-T)))).mp (hr hp)
      rw [mul_comm] at hs
      apply hs.trans
      apply mul_le_mul _ (le_add_of_nonneg_left zero_le_one) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (sub_le_sub hp.le le_rfl) hν.le)) hC.le
    · rfl
  · exact ((heatCap_continuousOn n C ν T hb (half_pos ht0) (t+1)).continuousAt
      (Icc_mem_nhds (half_lt_self ht0) (by linarith))).continuousWithinAt

variable {D g : ℝ → ℝ}

private theorem partial_le (hg : ContinuousOn g (Icc 0 T)) (hp : ∀ x ∈ Icc 0 T, 0 ≤ g x)
    (ht : t ∈ Icc 0 T) : (∫ r in (0:ℝ)..t, g r) ≤ ∫ r in (0:ℝ)..T, g r := by
  have hT := ht.1.trans ht.2
  exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hp x ⟨hx.1.le, hx.2⟩)
    (hg.intervalIntegrable_of_Icc hT)

/-- A local inequality valid up to exit implies a global estimate as soon
as its Gronwall majorant is strictly smaller than the tube radius. -/
theorem no_first_exit {A : ℝ} (hD : ContinuousOn D (Icc 0 T)) (h0 : D 0 = 0)
    (hg : ContinuousOn g (Icc 0 T)) (hp : ∀ x ∈ Icc 0 T, 0 ≤ g x)
    (hA : 0 ≤ A) (hB : (∫ r in (0:ℝ)..T, g r) ≤ B)
    (hsmall : A*exp B < 1)
    (hlocal : ∀ x ∈ Icc 0 T, (∀ r ∈ Icc 0 x, D r ≤ 1) →
      D x ≤ A + ∫ r in (0:ℝ)..x, g r * D r)
    (ht : t ∈ Icc 0 T) : D t ≤ A*exp B := by
  have aux (x : ℝ) (hx : x ∈ Icc 0 T) (hu : ∀ r ∈ Icc 0 x, D r ≤ 1) : D x ≤ A*exp B := by
    have hs := Icc_subset_Icc (le_refl (0:ℝ)) hx.2
    exact (gronwall_variable hx.1 (hD.mono hs) (hg.mono hs)
      (fun r hr => hp r (hs hr))
      (fun r hr => hlocal r (hs hr) (fun s h => hu s ⟨h.1,h.2.trans hr.2⟩))).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ((partial_le hg hp hx).trans hB)) hA)
  apply aux t ht
  intro r hr
  by_contra! h
  have hrT : r ≤ T := hr.2.trans ht.2
  have he := intermediate_value_Icc hr.1 (hD.mono (Icc_subset_Icc le_rfl hrT))
    (show (1:ℝ) ∈ Icc (D 0) (D r) from ⟨by rw [h0]; norm_num, h.le⟩)
  let S := Icc 0 T ∩ D ⁻¹' {(1:ℝ)}
  have hs : IsCompact S := by
    obtain ⟨U,hU,heq⟩ := continuousOn_iff_isClosed.mp hD {1} isClosed_singleton
    unfold S
    rw [inter_comm, heq, inter_comm]
    exact isCompact_Icc.inter_right hU
  obtain ⟨u,hu,hdu⟩ := he
  obtain ⟨x,hx⟩ := hs.exists_isLeast ⟨u,⟨hu.1,hu.2.trans hrT⟩,hdu⟩
  have hdx : D x = 1 := hx.1.2
  apply (not_lt.mpr hdx.ge)
  apply lt_of_le_of_lt _ hsmall
  apply aux x hx.1.1
  intro v hv
  by_contra! hv'
  obtain ⟨w,hw,hdw⟩ := intermediate_value_Icc hv.1
    (hD.mono (Icc_subset_Icc le_rfl (hv.2.trans hx.1.1.2)))
    (show (1:ℝ) ∈ Icc (D 0) (D v) from ⟨by rw [h0]; norm_num, hv'.le⟩)
  have hxw : x ≤ w := hx.2 ⟨⟨hw.1,hw.2.trans (hv.2.trans hx.1.1.2)⟩,hdw⟩
  exact hv'.ne (by rw [hv.2.antisymm (hxw.trans hw.2), hdx])


/-- The weighted history F of the catalyst and its discounted size. -/
noncomputable def returnHistory (a : ℝ) (G : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ r in (0:ℝ)..t, exp (a*r) * G r

variable {G : ℝ → ℝ}

theorem history_mono (hG : ContinuousOn G (Icc 0 T)) (hp : ∀ x ∈ Icc 0 T, 0 ≤ G x)
    (a : ℝ) : MonotoneOn (returnHistory a G) (Icc 0 T) := by
  intro x hx y hy hxy
  have hs := Icc_subset_Icc (le_refl (0:ℝ)) hy.2
  exact partial_le ((by fun_prop : ContinuousOn (fun r => exp (a*r)) (Icc 0 y)).mul
    (hG.mono hs)) (fun r hr => mul_nonneg (exp_pos _).le (hp r (hs hr))) ⟨hx.1,hxy⟩

theorem history_discounted (hG : ContinuousOn G (Icc 0 T))
    (hp : ∀ x ∈ Icc 0 T, 0 ≤ G x) (ha : 0 ≤ a) (ht : t ∈ Icc 0 T) :
    exp (-(a*t)) * returnHistory a G t ≤ ∫ r in (0:ℝ)..T, G r := by
  have hs := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  refine le_trans ?_ (partial_le hG hp ht)
  rw [returnHistory, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on ht.1 _
    ((hG.mono hs).intervalIntegrable_of_Icc ht.1)
  · intro r hr
    rw [← mul_assoc, ← exp_add]
    exact mul_le_of_le_one_left (hp r (hs hr)) (exp_le_one_iff.mpr (by nlinarith [hr.2]))
  · exact ((continuousOn_const.mul ((by fun_prop :
      ContinuousOn (fun r => exp (a*r)) (Icc 0 t)).mul (hG.mono hs)))).intervalIntegrable_of_Icc ht.1

/-- Weighted estimate and reinsertion in the Duhamel remainder. The bound on R
retains the two separate small factors, accumulated concentration and return. -/
theorem weighted_reinsertion {R : ℝ → ℝ}
    (hD : ContinuousOn D (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hp : ∀ x ∈ Icc 0 T, 0 ≤ g x)
    (hG : ContinuousOn G (Icc 0 T)) (hG0 : ∀ x ∈ Icc 0 T, 0 ≤ G x)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hB : (∫ r in (0:ℝ)..T, g r) ≤ B)
    (hd : ∀ x ∈ Icc 0 T, D x ≤ K * (1 + M * returnHistory a G x) +
      ∫ r in (0:ℝ)..x, K * g r * D r)
    (hr : ∀ x ∈ Icc 0 T, R x ≤ K * (M * returnHistory a G x) +
      ∫ r in (0:ℝ)..x, K * g r * D r)
    (ht : t ∈ Icc 0 T) :
    D t ≤ K * (1 + M * returnHistory a G t) * exp (K*B) ∧
    R t ≤ K * (M * returnHistory a G t) +
      K * ((∫ r in (0:ℝ)..t, g r) + B * (M * returnHistory a G t)) * K * exp (K*B) := by
  have hs := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  have hf := history_mono hG hG0 a
  have hu : 0 ≤ returnHistory a G t := by
    simpa [returnHistory] using hf (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  let A := K * (1 + M * returnHistory a G t)
  have hv (x : ℝ) (hx : x ∈ Icc 0 t) : D x ≤ A * exp (K*B) := by
    have hsub := Icc_subset_Icc (le_refl (0:ℝ)) (hs hx).2
    have h' := gronwall_variable (C := A) (g := fun r => K*g r) hx.1
      (hD.mono hsub) (continuousOn_const.mul (hg.mono hsub))
      (fun r h => mul_nonneg hK (hp r (hsub h)))
      (fun r h => (hd r (hsub h)).trans (add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (hf (hsub h) ht (h.2.trans hx.2)) hM)) hK) le_rfl))
    rw [intervalIntegral.integral_const_mul] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ((partial_le hg hp (hs hx)).trans hB) hK))
      (by unfold A; positivity))
  refine ⟨hv t (right_mem_Icc.mpr ht.1), (hr t ht).trans (add_le_add le_rfl ?_)⟩
  have hi := intervalIntegral.integral_mono_on (μ := volume) ht.1
    (((continuousOn_const (c := K)).mul (hg.mono hs) |>.mul (hD.mono hs)).intervalIntegrable_of_Icc ht.1)
    (((continuousOn_const (c := K)).mul (hg.mono hs) |>.mul
      (continuousOn_const (c := A * exp (K*B)))).intervalIntegrable_of_Icc ht.1)
    (fun r h => mul_le_mul_of_nonneg_left (hv r h) (mul_nonneg hK (hp r (hs h))))
  simp only [Pi.mul_apply, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul] at hi
  apply hi.trans
  let I := ∫ r in (0:ℝ)..t, g r
  have hI : I ≤ B := (partial_le hg hp ht).trans hB
  calc
    _ = K * (I + I * (M * returnHistory a G t)) * K * exp (K*B) := by unfold A I; ring
    _ ≤ _ := by gcongr


/-- Upper bound for the free-comparison error within the tube. -/
noncomputable def freeCost (g : ℝ → ℝ) (a K B T : ℝ) : ℝ :=
  K * (∫ r in (0:ℝ)..T, g r * exp (-(a*r))) * exp (K*B)

theorem freeCost_zero (hn : 0 < n) (hC : 0 ≤ C) (hν : 0 < ν) (K B : ℝ)
    {time rate weight : ℕ → ℝ} (hb : ∀ i, 0 < rate i) (ha : ∀ i, 0 ≤ weight i)
    (hT : Tendsto time atTop atTop) (hξ : Tendsto (fun i => rate i * time i) atTop atTop)
    (hη : Tendsto (fun i => weight i * time i) atTop atTop) :
    Tendsto (fun i => freeCost (heatCap n C ν (time i) (rate i)) (weight i) K B (time i))
      atTop (𝓝 0) := by
  simpa only [freeCost, mul_zero, zero_mul] using
    (((heatWeighted_zero hn hC hν hb ha hT hξ hη).const_mul K).mul_const (exp (K*B)))

/-- Free comparison in physical units. D measures the error and U controls
the sum of the mean and fluctuation norms. The inequality for D is needed
only while D is at most one. -/
theorem free_comparison {U : ℝ → ℝ} (hT : 0 ≤ T)
    (hD : ContinuousOn D (Icc 0 T)) (h0 : D 0 = 0)
    (hg : ContinuousOn g (Icc 0 T)) (hp : ∀ x ∈ Icc 0 T, 0 ≤ g x)
    (hK : 0 ≤ K) (hB : (∫ r in (0:ℝ)..T, g r) ≤ B)
    (hsmall : freeCost g a K B T < 1)
    (hlocal : ∀ x ∈ Icc 0 T, (∀ r ∈ Icc 0 x, D r ≤ 1) →
      D x ≤ K * ∫ r in (0:ℝ)..x, g r * (exp (-(a*r)) + D r))
    (hU : ContinuousOn U (Icc 0 T)) (hu : ∀ r ∈ Icc 0 T, U r ≤ K * (exp (-(a*r)) + D r)) :
    (∀ t ∈ Icc 0 T, D t ≤ freeCost g a K B T) ∧
    (∫ r in (0:ℝ)..T, g r * U r) ≤
      K * ((∫ r in (0:ℝ)..T, g r * exp (-(a*r))) + B * freeCost g a K B T) := by
  have he : ContinuousOn (fun r => g r * exp (-(a*r))) (Icc 0 T) := hg.mul (by fun_prop)
  have hne (r : ℝ) (hr : r ∈ Icc 0 T) : 0 ≤ g r * exp (-(a*r)) :=
    mul_nonneg (hp r hr) (exp_pos _).le
  have hI := intervalIntegral.integral_nonneg (μ := volume) hT hne
  have hf : 0 ≤ freeCost g a K B T := by unfold freeCost; positivity
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : D t ≤ freeCost g a K B T := by
    refine no_first_exit (g := fun r => K*g r) hD h0 (continuousOn_const.mul hg)
      (fun r hr => mul_nonneg hK (hp r hr)) (mul_nonneg hK hI)
      (B := K*B) ?_ hsmall ?_ ht
    · rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hB hK
    intro x hx htube
    have hs := Icc_subset_Icc (le_refl (0:ℝ)) hx.2
    apply (hlocal x hx htube).trans
    have hgd : IntervalIntegrable (fun r => g r * D r) volume 0 x :=
      ((hg.mul hD).mono hs).intervalIntegrable_of_Icc hx.1
    simp only [mul_add, mul_assoc K, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_add ((he.mono hs).intervalIntegrable_of_Icc hx.1) hgd, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left (partial_le he hne hx) hK) le_rfl
  refine ⟨hd, ?_⟩
  have hi : (∫ r in (0:ℝ)..T, g r * U r) ≤
      ∫ r in (0:ℝ)..T, K * (g r * exp (-(a*r)) + g r * freeCost g a K B T) := by
    apply intervalIntegral.integral_mono_on hT ((hg.mul hU).intervalIntegrable_of_Icc hT)
      ((continuousOn_const.mul (he.add (hg.mul continuousOn_const))).intervalIntegrable_of_Icc hT)
    intro r hr
    apply (mul_le_mul_of_nonneg_left (hu r hr) (hp r hr)).trans
    simp only [Pi.mul_apply, Pi.add_apply]
    rw [mul_left_comm, ← mul_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hd r hr)) (hp r hr)) hK
  have hgct : IntervalIntegrable (fun r => g r * freeCost g a K B T) volume 0 T :=
    (hg.mul continuousOn_const).intervalIntegrable_of_Icc hT
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (he.intervalIntegrable_of_Icc hT) hgct,
    intervalIntegral.integral_mul_const] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hB hf)) hK)


/-- Integrated forcing from the fluctuation remainder. The weight is exactly
E(r) exp(-a r), where a is the substrate diffusion rate. -/
noncomputable def depositError (g : ℝ → ℝ) (ν a T : ℝ) : ℝ :=
  exp (-(ν*T)) * ∫ r in (0:ℝ)..T, exp (-((a-ν)*r)) * (∫ s in (0:ℝ)..r, g s)

theorem mean_error_integral {U R err : ℝ → ℝ} {L : ℝ} (hT : 0 ≤ T)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (ha : 0 ≤ a)
    (hg : ContinuousOn g (Icc 0 T)) (hE : ∀ r ∈ Icc 0 T, exp (ν*(r-T)) ≤ g r)
    (hB : (∫ r in (0:ℝ)..T, g r) ≤ B)
    (hG : ContinuousOn G (Icc 0 T)) (hG0 : ∀ x ∈ Icc 0 T, 0 ≤ G x)
    (hU : ContinuousOn U (Icc 0 T)) (hU0 : ∀ x ∈ Icc 0 T, 0 ≤ U x)
    (hR : ∀ x ∈ Icc 0 T, R x ≤ L * ((∫ r in (0:ℝ)..x, g r) + M * returnHistory a G x))
    (herr : IntervalIntegrable err volume 0 T)
    (he : ∀ x ∈ Icc 0 T, err x ≤ K * (exp (ν*(x-T)) * (exp (-(a*x)) * R x + M*U x))) :
    (∫ x in (0:ℝ)..T, err x) ≤ K * (L * depositError g ν a T +
      M * (L*B*(∫ x in (0:ℝ)..T, G x) + ∫ x in (0:ℝ)..T, g x * U x)) := by
  let I := ∫ x in (0:ℝ)..T, G x
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg hT hG0
  let f := fun x => exp (-((a-ν)*x)) * (∫ r in (0:ℝ)..x, g r)
  have hprim := intervalIntegral.continuousOn_primitive_interval'
    (hg.intervalIntegrable_of_Icc (μ := volume) hT) left_mem_uIcc
  rw [uIcc_of_le hT] at hprim
  have hf : ContinuousOn f (Icc 0 T) := (by fun_prop :
    ContinuousOn (fun x => exp (-((a-ν)*x))) (Icc 0 T)).mul hprim
  have h1 : IntervalIntegrable (fun r => L*exp (-(ν*T)) * f r) volume 0 T :=
    (continuousOn_const.mul hf).intervalIntegrable_of_Icc hT
  have h2 : IntervalIntegrable (fun r => L*I * g r) volume 0 T :=
    (continuousOn_const.mul hg).intervalIntegrable_of_Icc hT
  have h3 : IntervalIntegrable (fun r => g r * U r) volume 0 T :=
    (hg.mul hU).intervalIntegrable_of_Icc hT
  have h4 : IntervalIntegrable (fun r => M * (L*I*g r + g r*U r)) volume 0 T :=
    (h2.add h3).const_mul M
  have hi : (∫ x in (0:ℝ)..T, err x) ≤
      ∫ x in (0:ℝ)..T, K * (L * exp (-(ν*T)) * f x + M * (L*I*g x + g x*U x)) := by
    refine intervalIntegral.integral_mono_on hT herr ((h1.add h4).const_mul K) ?_
    intro x hx
    have e := hE x hx
    have hp := hU0 x hx
    have hF := history_discounted hG hG0 ha hx
    apply (he x hx).trans
    apply mul_le_mul_of_nonneg_left _ hK
    calc
      _ ≤ exp (ν*(x-T)) * (exp (-(a*x)) * (L *
          ((∫ r in (0:ℝ)..x, g r) + M * returnHistory a G x)) + M*U x) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (hR x hx) (exp_pos _).le) le_rfl) (exp_pos _).le
      _ = L * exp (-(ν*T)) * f x + M *
          (L * (exp (-(a*x))*returnHistory a G x) * exp (ν*(x-T)) + exp (ν*(x-T))*U x) := by
        unfold f
        rw [mul_assoc L (exp (-(ν*T))), ← mul_assoc (exp (-(ν*T))), ← exp_add,
          show -(ν*T) + -((a-ν)*x) = ν*(x-T) + -(a*x) by ring, exp_add]
        ring
      _ ≤ _ := by
        have ee : 0 ≤ g x := (exp_pos _).le.trans e
        change exp (-(a*x)) * returnHistory a G x ≤ I at hF
        gcongr
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h4,
    intervalIntegral.integral_add h2 h3] at hi
  apply hi.trans
  unfold depositError
  calc
    _ = K * (L * (exp (-(ν*T)) * ∫ x in (0:ℝ)..T, f x) +
      M * (L * (∫ x in (0:ℝ)..T, g x) * I + ∫ x in (0:ℝ)..T, g x * U x)) := by ring
    _ ≤ _ := by unfold f I at *; gcongr

/-- Absorb the return from the mean even when its supremum vanishes. -/
theorem mean_absorption {A J I H L err : ℝ} (hM : 0 ≤ M)
    (hm : M ≤ A + err) (he : err ≤ K * (L * J + M * (L*B*I + H)))
    (hs : K * (L*B*I + H) ≤ 1/2) :
    M ≤ 2 * (A + K*L*J) := by
  linarith only [hm, he, mul_le_mul_of_nonneg_left hs hM]


/-- Integral L_T before multiplication by the seed amplitude. -/
noncomputable def depositLength (d T : ℝ) : ℝ :=
  ∫ r in (0:ℝ)..T, exp (-(d*r))

theorem depositLength_formula {d : ℝ} (hd : d ≠ 0) (T : ℝ) :
    depositLength d T = (1-exp (-(d*T)))/d := by
  have hf (r : ℝ) : HasDerivAt (fun x => -exp (-(d*x))/d) (exp (-(d*r))) r := by
    convert ((((hasDerivAt_id' r).const_mul d).neg.exp.neg).div_const d) using 1
    field_simp
    rfl
  unfold depositLength
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hf r)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_zero, neg_zero, exp_zero]
  ring

theorem depositLength_upper {d : ℝ} (hd : 0 < d) (T : ℝ) :
    depositLength d T ≤ 1/d := by
  rw [depositLength_formula hd.ne']
  exact div_le_div_of_nonneg_right (sub_le_self _ (exp_pos _).le) hd.le

theorem depositLength_lower {d D : ℝ} (hd : 0 ≤ d) (hD : d ≤ D) (ht : 1 ≤ T) :
    exp (-D) ≤ depositLength d T := by
  have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (intervalIntegrable_const (c := exp (-D))) (Continuous.intervalIntegrable
      (u := fun r : ℝ => exp (-(d*r))) (by fun_prop) _ _)
    (fun r hr => exp_le_exp.mpr (neg_le_neg ((mul_le_of_le_one_right hd hr.2).trans hD)))
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at h
  exact h.trans (intervalIntegral.integral_mono_interval le_rfl zero_le_one ht
    (Eventually.of_forall fun _ => (exp_pos _).le) (Continuous.intervalIntegrable (by fun_prop) _ _))

theorem depositLength_scale (hν : ν ≤ a) (hb : 0 < b) (T : ℝ) :
    exp (-(ν*T)) * depositLength (a-ν+b) T * exp ((a-b)*T) = returnScale (a-ν) T b := by
  rw [depositLength_formula (by linarith : a-ν+b ≠ 0), returnScale,
    show (a-ν)*T-b*T = -(ν*T)+(a-b)*T by ring, exp_add]
  ring

private theorem primitive_cont_on (hg : ContinuousOn g (Icc 0 T)) (ht : 0 ≤ T) :
    ContinuousOn (fun x => ∫ r in (0:ℝ)..x, g r) (Icc 0 T) := by
  have h := intervalIntegral.continuousOn_primitive_interval'
    (hg.intervalIntegrable_of_Icc (μ := volume) ht) left_mem_uIcc
  rwa [uIcc_of_le ht] at h

/-- A common bound for J_T, using the larger of the free signal and seed scale. -/
theorem depositError_endpoint (hT : 0 ≤ T) (hg : ContinuousOn g (Icc 0 T))
    (hp : ∀ x ∈ Icc 0 T, 0 ≤ g x)
    (hB : (∫ x in (0:ℝ)..T, (∫ r in (0:ℝ)..x, g r)) ≤ B)
    (ν a : ℝ) : depositError g ν a T ≤ exp (-(min ν a*T)) * B := by
  have hc := primitive_cont_on hg hT
  unfold depositError
  rw [← intervalIntegral.integral_const_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left hB (exp_pos _).le)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hT
    ((continuousOn_const.mul ((by fun_prop :
      ContinuousOn (fun r => exp (-((a-ν)*r))) (Icc 0 T)).mul hc)).intervalIntegrable_of_Icc hT)
    ((continuousOn_const.mul hc).intervalIntegrable_of_Icc hT) ?_
  intro r hr
  simp only [← mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_)
  · exact intervalIntegral.integral_nonneg hr.1 fun s hs => hp s ⟨hs.1,hs.2.trans hr.2⟩
  · nlinarith [mul_le_mul_of_nonneg_right (min_le_left ν a) (sub_nonneg.mpr hr.2),
      mul_le_mul_of_nonneg_right (min_le_right ν a) hr.1]

theorem history_endpoint (hT : 0 ≤ T) (hg : ContinuousOn g (Icc 0 T))
    (hp : ∀ x ∈ Icc 0 T, 0 ≤ g x) (hB : (∫ x in (0:ℝ)..T, g x) ≤ B)
    {k : ℝ} (hk : k ≤ b) (ha : k ≤ a) :
    returnHistory a (fun r => g r * exp (-(b*r))) T ≤ exp ((a-k)*T) * B := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hB (exp_pos _).le)
  rw [returnHistory, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hT
    ((show ContinuousOn (fun r => exp (a*r)*(g r*exp (-(b*r)))) (Icc 0 T) from
      (by fun_prop : ContinuousOn (fun r => exp (a*r)) (Icc 0 T)).mul
        (hg.mul (by fun_prop))).intervalIntegrable_of_Icc hT)
    ((continuousOn_const.mul hg).intervalIntegrable_of_Icc hT) ?_
  intro r hr
  rw [mul_comm (g r), ← mul_assoc, ← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by
    nlinarith [mul_le_mul_of_nonneg_right hk hr.1,
      mul_le_mul_of_nonneg_left hr.2 (sub_nonneg.mpr ha)])) (hp r hr)


theorem subcritical_growth (hT : 0 ≤ T) (ha : 0 ≤ a) (hd : a < ν) (hb : 0 ≤ b)
    (hg : ContinuousOn g (Icc 0 T)) (hp : ∀ x ∈ Icc 0 T, 0 ≤ g x)
    (hB : (∫ x in (0:ℝ)..T, (∫ r in (0:ℝ)..x, g r)) ≤ B)
    (hK : 0 ≤ K)
    (hm : M ≤ K * (exp (-(ν*T)) * depositLength (a-ν+b) T + depositError g ν a T)) :
    let A := K * (1/(ν-a) + B)
    M ≤ A * exp (-(a*T)) ∧
    M * returnHistory a (fun r => g r * exp (-(b*r))) T ≤ A *
      (∫ r in (0:ℝ)..T, g r * exp (-(b*r))) := by
  intro A
  have he := depositError_endpoint hT hg hp hB ν a
  rw [min_eq_right hd.le] at he
  have hw : exp (-(ν*T)) * depositLength (a-ν+b) T ≤ exp (-(a*T)) * (1/(ν-a)) := by
    have hl : depositLength (a-ν+b) T ≤ depositLength (a-ν) T :=
      intervalIntegral.integral_mono_on hT (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (fun r hr => exp_le_exp.mpr (by nlinarith [hr.1]))
    apply (mul_le_mul_of_nonneg_left hl (exp_pos _).le).trans
    rw [depositLength_formula (by linarith : a-ν ≠ 0),
      show -(a*T) = -(ν*T) + -((a-ν)*T) by ring, exp_add, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [show a-ν = -(ν-a) by ring, div_neg, ← neg_div, mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr hd.le)
  have h : M ≤ A * exp (-(a*T)) :=
    hm.trans ((mul_le_mul_of_nonneg_left (add_le_add hw he) hK).trans_eq (by unfold A; ring))
  have hB' : 0 ≤ B := le_trans (intervalIntegral.integral_nonneg hT
    (fun x hx => intervalIntegral.integral_nonneg hx.1
      (fun r hr => hp r ⟨hr.1,hr.2.trans hx.2⟩))) hB
  have hg' : ContinuousOn (fun r => g r * exp (-(b*r))) (Icc 0 T) := hg.mul (by fun_prop)
  have hp' (r : ℝ) (hr : r ∈ Icc 0 T) := mul_nonneg (hp r hr) (exp_pos (-(b*r))).le
  have hF : 0 ≤ returnHistory a (fun r => g r * exp (-(b*r))) T :=
    intervalIntegral.integral_nonneg hT fun r hr => mul_nonneg (exp_pos _).le (hp' r hr)
  refine ⟨h, (mul_le_mul_of_nonneg_right h hF).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (history_discounted hg' hp' ha (right_mem_Icc.mpr hT))
    (by unfold A; have := sub_pos.mpr hd; positivity)

theorem bounded_rate_growth (hT : 1 ≤ T) (hν : 0 < ν) (hd : ν ≤ a) (hb : 0 < b)
    (hk : b ≤ a-ν+ν/2)
    (hg : ContinuousOn g (Icc 0 T)) (hp : ∀ x ∈ Icc 0 T, 0 ≤ g x)
    (hB : (∫ x in (0:ℝ)..T, (∫ r in (0:ℝ)..x, g r)) ≤ B)
    (hI : (∫ x in (0:ℝ)..T, g x) ≤ B)
    (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hm : M ≤ K * (exp (-(ν*T)) * depositLength (a-ν+b) T + depositError g ν a T)) :
    let A := K * (1 + B / exp (-(2*(a-ν)+ν/2)))
    M ≤ A * (exp (-(ν*T)) * depositLength (a-ν+b) T) ∧
    M * returnHistory a (fun r => g r * exp (-(b*r))) T ≤ A * B * returnScale (a-ν) T b := by
  intro A
  have ht := zero_le_one.trans hT
  have hB' := (intervalIntegral.integral_nonneg ht hp).trans hI
  have he := depositError_endpoint ht hg hp hB ν a
  rw [min_eq_left hd] at he
  have hl := depositLength_lower (by linarith : 0 ≤ a-ν+b)
    (by linarith : a-ν+b ≤ 2*(a-ν)+ν/2) hT
  have hx := mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ B / exp (-(2*(a-ν)+ν/2)))
  rw [div_mul_cancel₀ _ (exp_pos _).ne'] at hx
  have h : M ≤ A * (exp (-(ν*T)) * depositLength (a-ν+b) T) := by
    exact hm.trans ((mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (he.trans (mul_le_mul_of_nonneg_left hx (exp_pos _).le))) hK).trans_eq
        (by unfold A; ring))
  refine ⟨h, (mul_le_mul_of_nonneg_left
    (history_endpoint ht hg hp hI le_rfl (by linarith : b ≤ a)) hM).trans ?_⟩
  rw [← depositLength_scale hd hb T]
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ exp ((a-b)*T)*B)).trans_eq (by ring)

theorem fast_rate_growth (hT : 0 ≤ T) (hν : 0 < ν) (hd : ν ≤ a)
    (hk : a-ν+ν/2 < b)
    (hg : ContinuousOn g (Icc 0 T)) (hp : ∀ x ∈ Icc 0 T, 0 ≤ g x)
    (hB : (∫ x in (0:ℝ)..T, (∫ r in (0:ℝ)..x, g r)) ≤ B)
    (hI : (∫ x in (0:ℝ)..T, g x) ≤ B)
    (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hm : M ≤ K * (exp (-(ν*T)) * depositLength (a-ν+b) T + depositError g ν a T)) :
    let A := K * (1/(ν/2)+B)
    M ≤ A * exp (-(ν*T)) ∧
    M * returnHistory a (fun r => g r * exp (-(b*r))) T ≤ A * B * exp (-(ν*T)/2) := by
  intro A
  have hB' := (intervalIntegral.integral_nonneg hT hp).trans hI
  have he := depositError_endpoint hT hg hp hB ν a
  rw [min_eq_left hd] at he
  have hl := (depositLength_upper (by linarith : 0 < a-ν+b) T).trans
    (one_div_le_one_div_of_le (half_pos hν) (by linarith : ν/2 ≤ a-ν+b))
  have h : M ≤ A * exp (-(ν*T)) :=
    hm.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hl (exp_pos _).le) he) hK).trans_eq (by unfold A; ring))
  refine ⟨h, (mul_le_mul_of_nonneg_left
    (history_endpoint hT hg hp hI hk.le (by linarith)) hM).trans ?_⟩
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ exp ((a-(a-ν+ν/2))*T)*B)).trans_eq
  rw [show -(ν*T)/2 = -(ν*T) + (a-(a-ν+ν/2))*T by ring, exp_add]
  ring


/-- Split the positive excess equally between two exponential weights.
The discounted history controls J_T/ε by a single weighted heat integral. -/
theorem depositError_discounted (hT : 0 ≤ T) (hd : ν < a)
    (hg : ContinuousOn g (Icc 0 T)) (hp : ∀ x ∈ Icc 0 T, 0 ≤ g x) :
    depositError g ν a T / exp (-(ν*T)) ∈ Icc (0:ℝ)
      ((1/((a-ν)/2)) * (∫ r in (0:ℝ)..T, g r * exp (-(((a-ν)/2)*r)))) := by
  unfold depositError
  rw [mul_div_cancel_left₀ _ (exp_pos _).ne']
  have hp' (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ ∫ r in (0:ℝ)..t, g r :=
    intervalIntegral.integral_nonneg ht.1 (fun r hr => hp r ⟨hr.1,hr.2.trans ht.2⟩)
  refine ⟨intervalIntegral.integral_nonneg hT
    (fun t ht => mul_nonneg (exp_pos _).le (hp' t ht)), ?_⟩
  let d := (a-ν)/2
  have h : 0 < d := half_pos (sub_pos.mpr hd)
  let w := fun r => g r * exp (-(d*r))
  have hw : ContinuousOn w (Icc 0 T) := hg.mul (by fun_prop)
  have hw' (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ w t := mul_nonneg (hp t ht) (exp_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_right (depositLength_upper h T)
    (intervalIntegral.integral_nonneg hT hw'))
  rw [depositLength, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on hT
    ((show ContinuousOn (fun r => exp (-((a-ν)*r))) (Icc 0 T) by fun_prop).mul
      (primitive_cont_on hg hT) |>.intervalIntegrable_of_Icc hT)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  intro x hx
  have he := history_discounted hw hw' h.le hx
  have hr : returnHistory d w x = ∫ r in (0:ℝ)..x, g r := by
    unfold returnHistory w
    simp_rw [mul_left_comm (exp (d*_)) (g _), exp_neg, mul_inv_cancel₀ (exp_pos _).ne', mul_one]
  rw [hr] at he
  rw [show -((a-ν)*x) = -(d*x) + -(d*x) by unfold d; ring, exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left he (exp_pos _).le

theorem depositError_zero (hn : 0 < n) (hC : 0 < C) (hν : 0 < ν) (hd : ν < a)
    {time rate : ℕ → ℝ} (hb : ∀ i, 0 < rate i)
    (hT : Tendsto time atTop atTop) (hξ : Tendsto (fun i => rate i * time i) atTop atTop) :
    Tendsto (fun i => depositError (heatCap n C ν (time i) (rate i)) ν a (time i) /
      exp (-(ν*time i))) atTop (𝓝 0) := by
  have h := half_pos (sub_pos.mpr hd)
  have hw := (heatWeighted_zero hn hC.le hν hb (fun _ => h.le) hT hξ
    (hT.const_mul_atTop h)).const_mul (1/((a-ν)/2))
  rw [mul_zero] at hw
  have he (i : ℕ) (ht : 0 ≤ time i) :=
    depositError_discounted ht hd (heatCap_continuous hn hC hν (hb i) (time i))
      (fun r _ => (heatCap_range n hC.le ν (time i) (hb i).le r).1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw ?_ ?_
  · filter_upwards [hT.eventually (eventually_ge_atTop 0)] with i hi using (he i hi).1
  · filter_upwards [hT.eventually (eventually_ge_atTop 0)] with i hi using (he i hi).2

theorem critical_deposit_ratio {η : ℝ} (hT : 0 < T) (hb : 0 < b) (hη : 0 < η)
    (hr : η ≤ returnScale 0 T b)
    (hp : ∀ x ∈ Icc 0 T, 0 ≤ g x)
    (hB : (∫ x in (0:ℝ)..T, (∫ r in (0:ℝ)..x, g r)) ≤ B)
    (ν : ℝ) :
    depositError g ν ν T / (exp (-(ν*T))*depositLength b T) ∈
      Icc (0:ℝ) (B/η * exp (-(b*T))) := by
  have hR : returnScale 0 T b = exp (-(b*T)) * depositLength b T := by
    rw [returnScale, depositLength_formula hb.ne', zero_mul, zero_sub, zero_add, mul_div_assoc]
  rw [hR] at hr
  have hL : 0 < depositLength b T := pos_of_mul_pos_right (hη.trans_le hr) (exp_pos _).le
  have hi : 0 ≤ ∫ x in (0:ℝ)..T, (∫ r in (0:ℝ)..x, g r) :=
    intervalIntegral.integral_nonneg hT.le (fun x hx => intervalIntegral.integral_nonneg hx.1
      (fun r hr' => hp r ⟨hr'.1,hr'.2.trans hx.2⟩))
  simp only [depositError, sub_self, zero_mul, neg_zero, exp_zero, one_mul,
    mul_div_mul_left _ _ (exp_pos _).ne']
  refine ⟨div_nonneg hi hL.le, (div_le_iff₀ hL).mpr (hB.trans ?_)⟩
  rw [mul_assoc]
  exact (div_mul_cancel₀ B hη.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left hr (div_nonneg (hi.trans hB) hη.le))

/-- Both the tube condition and the absorption condition eventually hold for
the physical comparison majorants, with fixed constants and divergent mixing. -/
theorem feedback_small (hn : 0 < n) (hC : 0 ≤ C) (hν : 0 < ν) (K L B : ℝ)
    {time rate weight : ℕ → ℝ} (hb : ∀ i, 0 < rate i) (ha : ∀ i, 0 ≤ weight i)
    (hT : Tendsto time atTop atTop) (hξ : Tendsto (fun i => rate i * time i) atTop atTop)
    (hη : Tendsto (fun i => weight i * time i) atTop atTop) :
    ∀ᶠ i in atTop,
      let g := heatCap n C ν (time i) (rate i)
      let U := freeCost g (weight i) K B (time i)
      U < 1 ∧ K * (L*B*(∫ r in (0:ℝ)..time i, heatDecay n C ν (time i) (rate i) r) +
        K * ((∫ r in (0:ℝ)..time i, g r * exp (-(weight i*r))) + B*U)) ≤ 1/2 := by
  have hu := freeCost_zero hn hC hν K B hb ha hT hξ hη
  have hw := heatWeighted_zero hn hC hν hb ha hT hξ hη
  have hg := heatDecay_zero hn hC hν hb hT hξ
  have hf := (((hg.const_mul (L*B)).add ((hw.add (hu.const_mul B)).const_mul K)).const_mul K)
  simp only [mul_zero, add_zero] at hf
  exact (hu.eventually (gt_mem_nhds zero_lt_one)).and
    (hf.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)))

end PlacementProofs
