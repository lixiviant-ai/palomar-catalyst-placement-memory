module
public import Placement.Fluctuation

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
namespace MildTime
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : ℝ → X → X} {F : X → X} {u : ℝ → X} {v : X} {T K M L c t : ℝ}

/-- A bounded mild orbit on a closed interval after a positive-time restart. -/
structure Bounds (S : ℝ → X → X) (F : X → X) (u : ℝ → X) (v : X) (T K M L : ℝ) : Prop where
  kn : 0 ≤ K
  mn : 0 ≤ M
  ln : 0 ≤ L
  cont : ContinuousOn u (Icc 0 T)
  force : ContinuousOn (fun t => F (u t)) (Icc 0 T)
  cap : ∀ t ∈ Icc 0 T, ‖F (u t)‖ ≤ M
  lip : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ‖F (u t) - F (u s)‖ ≤ L * ‖u t - u s‖
  joint : Continuous (fun p : ℝ × X => S p.1 p.2)
  contract : ∀ t ≥ 0, ∀ x y, ‖S t x-S t y‖ ≤ ‖x-y‖
  zero : ∀ t ≥ 0, S t 0 = 0
  regular : ∀ t ≥ 0, ∀ c ≥ 1, ∀ x, ‖S (c*t) x-S t x‖ ≤ K*(c-1)*‖x‖
  mild : ∀ t ∈ Icc 0 T, u t = S t v + ∫ r in (0:ℝ)..t, S (t-r) (F (u r))

variable (h : Bounds S F u v T K M L)
include h

theorem scaled (hc : 1 ≤ c) (ht : 0 ≤ t) (htc : c*t ≤ T) :
    ‖u (c*t)-u t‖ ≤ (K*‖v‖+(1+K)*M*T)*(c-1) +
      ∫ r in (0:ℝ)..t, L*‖u (c*r)-u r‖ := by
  have hc0 := zero_le_one.trans hc
  have h1 : Icc (0:ℝ) t ⊆ Icc 0 T :=
    Icc_subset_Icc le_rfl ((le_mul_of_one_le_left ht hc).trans htc)
  have h2 : MapsTo (fun r => c*r) (Icc 0 t) (Icc 0 T) :=
    fun _ hr => ⟨mul_nonneg hc0 hr.1,(mul_le_mul_of_nonneg_left hr.2 hc0).trans htc⟩
  let A := fun r => S (c*t-c*r) (F (u (c*r)))
  let B := fun r => S (t-r) (F (u r))
  have ha : ContinuousOn A (Icc 0 t) := h.joint.comp_continuousOn
    ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).prodMk
      (h.force.comp (continuousOn_const.mul continuousOn_id) h2))
  have hb : ContinuousOn B (Icc 0 t) := h.joint.comp_continuousOn
    ((continuousOn_const.sub continuousOn_id).prodMk (h.force.mono h1))
  have hf : ContinuousOn (fun r => L*‖u (c*r)-u r‖) (Icc 0 t) :=
    continuousOn_const.mul (((h.cont.comp (continuousOn_const.mul continuousOn_id) h2).sub
      (h.cont.mono h1)).norm)
  have hi (r : ℝ) (hr : r ∈ Icc 0 t) :
      ‖c • A r - B r‖ ≤ (1+K)*M*(c-1) + L*‖u (c*r)-u r‖ := by
    have hp := sub_nonneg.mpr hr.2
    have hn : ‖A r‖ ≤ M := by
      have hh := h.contract (c*t-c*r) (by rw [← mul_sub]; exact mul_nonneg hc0 hp) (F (u (c*r))) 0
      rw [h.zero _ (by rw [← mul_sub]; exact mul_nonneg hc0 hp),sub_zero,sub_zero] at hh
      exact hh.trans (h.cap _ (h2 hr))
    have hz := (h.contract (c*(t-r)) (mul_nonneg hc0 hp) (F (u (c*r))) (F (u r))).trans
      (h.lip _ (h2 hr) _ (h1 hr))
    rw [mul_sub] at hz
    have hs := (h.regular _ hp c hc (F (u r))).trans
      (mul_le_mul_of_nonneg_left (h.cap _ (h1 hr)) (mul_nonneg h.kn (sub_nonneg.mpr hc)))
    rw [mul_sub c t r] at hs
    have hx : ‖c • A r-A r‖ ≤ (c-1)*M := by
      rw [show c • A r - A r = (c-1) • A r by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hc)]
      exact mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hc)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (A r) _).trans ?_
    refine (add_le_add hx (norm_sub_le_norm_sub_add_norm_sub _ (S (c*t-c*r) (F (u r))) _)).trans ?_
    exact (add_le_add le_rfl (add_le_add hz hs)).trans_eq (by ring)
  have hj : u (c*t) = S (c*t) v + ∫ r in (0:ℝ)..t, c • A r := by
    rw [h.mild _ (h2 (right_mem_Icc.mpr ht)),intervalIntegral.integral_smul]
    unfold A
    rw [intervalIntegral.smul_integral_comp_mul_left (fun r => S (c*t-r) (F (u r))) c,mul_zero]
  rw [hj,h.mild _ (h1 (right_mem_Icc.mpr ht)),add_sub_add_comm,
    ← intervalIntegral.integral_sub (f := fun r => c • A r) (g := fun r => S (t-r) (F (u r))) (μ := volume) ((show ContinuousOn (fun r => c • A r) (Icc 0 t) from continuousOn_const.smul ha).intervalIntegrable_of_Icc ht)
      (hb.intervalIntegrable_of_Icc ht)]
  have hj' := (continuousOn_const.add hf :
    ContinuousOn (fun r => (1+K)*M*(c-1) + L*‖u (c*r)-u r‖) (Icc 0 t))
  refine (norm_add_le _ _).trans ((add_le_add (h.regular _ ht c hc v)
    (intervalIntegral.norm_integral_le_of_norm_le ht
      (Eventually.of_forall fun r hr => hi r ⟨hr.1.le,hr.2⟩) (hj'.intervalIntegrable_of_Icc ht))).trans ?_)
  rw [intervalIntegral.integral_add intervalIntegrable_const (hf.intervalIntegrable_of_Icc ht),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  have hK := h.kn
  have hM := h.mn
  have he := mul_le_mul_of_nonneg_right (h1 (right_mem_Icc.mpr ht)).2
    (show 0 ≤ (1+K)*M*(c-1) by have := sub_nonneg.mpr hc; positivity)
  linarith

theorem compare (hc : 1 ≤ c) (ht : 0 ≤ t) (htc : c*t ≤ T) :
    ‖u (c*t)-u t‖ ≤ (K*‖v‖+(1+K)*M*T)*(c-1)*exp (T*L) := by
  have hc0 := zero_le_one.trans hc
  have h1 : Icc (0:ℝ) t ⊆ Icc 0 T :=
    Icc_subset_Icc le_rfl ((le_mul_of_one_le_left ht hc).trans htc)
  have h2 : MapsTo (fun r => c*r) (Icc 0 t) (Icc 0 T) :=
    fun _ hr => ⟨mul_nonneg hc0 hr.1,(mul_le_mul_of_nonneg_left hr.2 hc0).trans htc⟩
  have hd : ContinuousOn (fun r => ‖u (c*r)-u r‖) (Icc 0 t) :=
    ((h.cont.comp (continuousOn_const.mul continuousOn_id) h2).sub (h.cont.mono h1)).norm
  have he := gronwall_variable (g := fun _ => L)
    (C := (K*‖v‖+(1+K)*M*T)*(c-1)) ht hd continuousOn_const (fun _ _ => h.ln)
    (fun r hr => scaled h hc hr.1 (h2 hr).2)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at he
  have hT := (mul_nonneg hc0 ht).trans htc
  have hK := h.kn
  have hM := h.mn
  have hc' := sub_nonneg.mpr hc
  exact he.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (h1 (right_mem_Icc.mpr ht)).2 h.ln))
    (by positivity))

theorem lipschitz {a : ℝ} (ha : 0 < a) (hT : a ≤ T) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc a T, ∀ s ∈ Icc a T,
      ‖u s-u t‖ ≤ D*|s-t| := by
  let A := (K*‖v‖+(1+K)*M*T)*exp (T*L)
  have hK := h.kn
  have hM := h.mn
  have hT' := ha.trans_le hT
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A/a,by positivity,?_⟩
  have aux (t s : ℝ) (ht : a ≤ t) (hs : s ≤ T) (hle : t ≤ s) :
      ‖u s-u t‖ ≤ A/a*|s-t| := by
    have hp := ha.trans_le ht
    have he := div_mul_cancel₀ s hp.ne'
    have hx := compare h ((one_le_div hp).mpr hle) hp.le (he.trans_le hs)
    rw [he] at hx
    apply hx.trans
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    calc
      _ = A/t*(s-t) := by unfold A; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hA ha ht)
        (sub_nonneg.mpr hle)
  intro t ht s hs
  rcases le_total t s with hst|hst
  · exact aux t s ht.1 hs.2 hst
  rw [norm_sub_rev,abs_sub_comm]
  exact aux s t hs.1 ht.2 hst

end MildTime
end PlacementProofs

