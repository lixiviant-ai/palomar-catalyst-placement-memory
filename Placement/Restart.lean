module
public import Placement.LocalMild
public import Placement.Rough

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace PlacementProofs.LocalMild
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : System Ω}

structure Mild (R : HeatFlow V) (k T : ℝ) (u : ℝ → State Ω) : Prop where
  rate : 0 ≤ k
  cont : ContinuousOn u (Ioc 0 T)
  bounded : ∃ K, ∀ r ∈ Ioc 0 T, ‖u r‖ ≤ K
  restart : ∀ d > 0, ∀ t ≥ 0, d+t ≤ T →
    u (d+t) = flow R k t (u d) +
      ∫ r in (0:ℝ)..t, flow R k (t-r) (force V.ν (u (d+r)))

variable {R : HeatFlow V} {k T K : ℝ} {u : ℝ → State Ω}

def heatMap (R : HeatFlow V) (k t : ℝ) : State Ω →L[ℝ] State Ω :=
  (R.act (V.x*t)).prodMap ((R.act (V.y*t)).prodMap (R.act (k*t)))

theorem compose (R : HeatFlow V) (hk : 0 ≤ k) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (z : State Ω) : flow R k (t+s) z = flow R k t (flow R k s z) := by
  have hx := V.slow.le
  have hy := hx.trans V.order
  simp only [flow,mul_add,R.evolution _ (mul_nonneg hx hs) _ (mul_nonneg hx ht),
    R.evolution _ (mul_nonneg hy hs) _ (mul_nonneg hy ht),
    R.evolution _ (mul_nonneg hk hs) _ (mul_nonneg hk ht)]

theorem force_cont (V : System Ω) : Continuous (force (Ω := Ω) V.ν) := by
  unfold force
  fun_prop

theorem integrand_cont (R : HeatFlow V) (hk : 0 ≤ k) {t : ℝ}
    {s : Set ℝ} (hs : ∀ r ∈ s, r ≤ t) (hu : ContinuousOn u s) :
    ContinuousOn (fun r => flow R k (t-r) (force V.ν (u r))) s := by
  refine ((flow_cont R k hk).comp_continuousOn
    (((show ContinuousOn (fun r => t-r) s by fun_prop)).prodMk
      ((force_cont V).comp_continuousOn hu))).congr ?_
  intro r hr
  simp only [Function.comp_apply,max_eq_right (sub_nonneg.mpr (hs r hr))]

theorem integrable (R : HeatFlow V) (hk : 0 ≤ k) (hu : ContinuousOn u (Ioc 0 T))
    (hb : ∃ B, ∀ r ∈ Ioc 0 T, ‖u r‖ ≤ B) (t : ℝ) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun r => flow R k (t-r) (force V.ν (u r))) volume 0 t := by
  obtain ⟨B,hB⟩ := hb
  let M := max 0 B
  have hM : 0 ≤ M := le_max_left _ _
  have hs : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  apply (integrable_const (lip V.ν M*M)).mono'
    ((integrand_cont R hk (t := t) (fun _ h => h.2) (hu.mono hs)).aestronglyMeasurable
      measurableSet_Ioc)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hj : ‖u r‖ ≤ M := (hB r (hs hr)).trans (le_max_right _ _)
  have hi := force_lip (ν := V.ν) _ hj 0 (by rwa [norm_zero])
  have hh := flow_norm R hk (sub_nonneg.mpr hr.2) (force V.ν (u r)) 0
  rw [show force V.ν (0 : State Ω) = 0 by simp [force],sub_zero,sub_zero] at hi
  rw [show flow R k (t-r) 0 = 0 by simp [flow],sub_zero,sub_zero] at hh
  exact hh.trans (hi.trans (mul_le_mul_of_nonneg_left hj (by unfold lip; positivity)))

theorem convolution_split {d t : ℝ}
    (hk : 0 ≤ k) (hu : ContinuousOn u (Ioc 0 T))
    (hb : ∃ B, ∀ r ∈ Ioc 0 T, ‖u r‖ ≤ B)
    (hd : 0 < d) (ht : 0 ≤ t) (hdt : d+t ≤ T) :
    (∫ r in (0:ℝ)..d+t, flow R k (d+t-r) (force V.ν (u r))) =
      flow R k t (∫ r in (0:ℝ)..d, flow R k (d-r) (force V.ν (u r))) +
      ∫ r in (0:ℝ)..t, flow R k (t-r) (force V.ν (u (d+r))) := by
  let g (s r : ℝ) := flow R k (s-r) (force V.ν (u r))
  have hi : IntervalIntegrable (g (d+t)) volume 0 (d+t) :=
    integrable R hk hu hb _ ⟨by positivity,hdt⟩
  have hj : IntervalIntegrable (g d) volume 0 d :=
    integrable R hk hu hb _ ⟨hd.le,by linarith⟩
  have h₁ : (∫ r in (0:ℝ)..d, g (d+t) r) = flow R k t (∫ r in (0:ℝ)..d, g d r) := by
    change _ = heatMap R k t (∫ r in (0:ℝ)..d, g d r)
    rw [← (heatMap R k t).intervalIntegral_comp_comm hj]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hd.le] at hr
    change flow R k (d+t-r) (force V.ν (u r)) = flow R k t (flow R k (d-r) (force V.ν (u r)))
    rw [show d+t-r = t+(d-r) by ring,compose R hk ht (sub_nonneg.mpr hr.2)]
  have h₂ : (∫ r in d..d+t, g (d+t) r) =
      ∫ r in (0:ℝ)..t, flow R k (t-r) (force V.ν (u (d+r))) := by
    have h := intervalIntegral.integral_comp_add_left (f := g (d+t)) (a := 0) (b := t) d
    rw [add_zero] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro r _
    simp only [g,add_sub_add_left_eq_sub]
  have h₃ : (∫ r in (0:ℝ)..d+t, g (d+t) r) =
      (∫ r in (0:ℝ)..d, g (d+t) r) + ∫ r in d..d+t, g (d+t) r := by
    symm
    apply intervalIntegral.integral_add_adjacent_intervals
    · exact hi.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by positivity : 0 ≤ d+t)]; exact ⟨le_rfl,by positivity⟩)
        (by rw [uIcc_of_le (by positivity : 0 ≤ d+t)]; exact ⟨hd.le,by linarith⟩))
    · exact hi.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le (by positivity : 0 ≤ d+t)]; exact ⟨hd.le,by linarith⟩) right_mem_uIcc)
  rw [h₁,h₂] at h₃
  exact h₃

theorem restart_of_free {w : ℝ → State Ω}
    (hk : 0 ≤ k) (hu : ContinuousOn u (Ioc 0 T))
    (hb : ∃ B, ∀ r ∈ Ioc 0 T, ‖u r‖ ≤ B)
    (hw : ∀ d > 0, ∀ t ≥ 0, d+t ≤ T → w (d+t) = flow R k t (w d))
    (he : ∀ t ∈ Ioc 0 T, u t = w t +
      ∫ r in (0:ℝ)..t, flow R k (t-r) (force V.ν (u r))) :
    Mild R k T u := by
  refine ⟨hk,hu,hb,?_⟩
  intro d hd t ht hdt
  have h₃ := convolution_split (R := R) hk hu hb hd ht hdt
  rw [he _ ⟨by positivity,hdt⟩,hw d hd t ht hdt,he d ⟨hd,by linarith⟩,h₃,← add_assoc]
  exact congrArg (· + _) (map_add (heatMap R k t) (w d)
    (∫ r in (0:ℝ)..d, flow R k (d-r) (force V.ν (u r)))).symm

namespace Mild

theorem shifted (h : Mild R k T u) (d : ℝ) (hd : 0 < d) (t : ℝ) (ht : 0 ≤ t)
    (he : d+t ≤ T) : IntervalIntegrable (fun r => flow R k (t-r) (force V.ν (u (d+r))))
      volume 0 t := by
  have hs : ContinuousOn (fun r => u (d+r)) (Icc 0 t) :=
    h.cont.comp (continuousOn_const.add continuousOn_id)
      (fun r hr => ⟨by linarith [hr.1],by linarith [hr.2]⟩)
  exact (integrand_cont R h.rate (fun _ h => h.2) hs).intervalIntegrable_of_Icc ht

theorem first (h : Mild R k T u) (d : ℝ) (hd : 0 < d) (t : ℝ) (ht : 0 ≤ t)
    (he : d+t ≤ T) : (u (d+t)).1 = R.act (V.x*t) (u d).1 +
      ∫ r in (0:ℝ)..t, R.act (V.x*(t-r)) (force V.ν (u (d+r))).1 := by
  let P : State Ω →L[ℝ] C(Ω,ℝ) := ContinuousLinearMap.fst ℝ _ _
  have hi := P.intervalIntegral_comp_comm (h.shifted d hd t ht he)
  have hj := congrArg P (h.restart d hd t ht he)
  rw [map_add,← hi] at hj
  exact hj

theorem second (h : Mild R k T u) (d : ℝ) (hd : 0 < d) (t : ℝ) (ht : 0 ≤ t)
    (he : d+t ≤ T) : (u (d+t)).2.1 = R.act (V.y*t) (u d).2.1 +
      ∫ r in (0:ℝ)..t, R.act (V.y*(t-r)) (force V.ν (u (d+r))).2.1 := by
  let P : State Ω →L[ℝ] C(Ω,ℝ) := (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hi := P.intervalIntegral_comp_comm (h.shifted d hd t ht he)
  have hj := congrArg P (h.restart d hd t ht he)
  rw [map_add,← hi] at hj
  exact hj

theorem third (h : Mild R k T u) (d : ℝ) (hd : 0 < d) (t : ℝ) (ht : 0 ≤ t)
    (he : d+t ≤ T) : (u (d+t)).2.2 = R.act (k*t) (u d).2.2 +
      ∫ r in (0:ℝ)..t, R.act (k*(t-r)) (force V.ν (u (d+r))).2.2 := by
  let P : State Ω →L[ℝ] C(Ω,ℝ) := (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hi := P.intervalIntegral_comp_comm (h.shifted d hd t ht he)
  have hj := congrArg P (h.restart d hd t ht he)
  rw [map_add,← hi] at hj
  exact hj

end Mild

end PlacementProofs.LocalMild
end
