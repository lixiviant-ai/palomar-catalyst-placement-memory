module
public import Placement.KernelTimeSlope

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.SmoothVessel
open KernelOperator GaussianBound

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℝ → Kernel Ω}
  {n : ℕ} {A b σ r₀ t : ℝ} {U : Set Ω}

private lemma swap (v w : C(Ω,ℝ)) :
    moment μ v w = moment μ w v := by
  simp only [moment,LinearMap.coe_mk,AddHom.coe_mk,mul_comm]

namespace Data
variable (H : Data μ K U n A b σ r₀)
include H

private theorem contract (s : ℝ) (hs : 0 < s) (v : C(Ω,ℝ)) :
    moment μ (heatOperator μ K s v) (heatOperator μ K s v) ≤ moment μ v v := by
  let S := heatOperator μ K s
  change (∫ z, S v z * S v z ∂μ) ≤ ∫ z, (v*v) z ∂μ
  rw [← H.preserves _ hs.le]
  apply integral_mono (field_integrable μ (S v*S v)) (field_integrable μ (S (v*v)))
  intro x
  let a := S v x
  have hh := operator_pos (μ := μ) H.pos s hs.le
    (v*v - (2*a) • v + (a*a) • (1:C(Ω,ℝ))) (fun y => by
      simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.sub_apply,
        ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.one_apply]
      nlinarith [sq_nonneg (v y-a)]) x
  rw [map_add,map_sub,map_smul,map_smul,H.constants _ hs.le] at hh
  simp only [ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
    smul_eq_mul,ContinuousMap.one_apply] at hh
  change a*a ≤ S (v*v) x
  change 0 ≤ S (v*v) x - 2*a*a + a*a*1 at hh
  linarith

theorem row (s : ℝ) (hs : 0 < s) (u : ℝ) (hu : 0 < u) (x : Ω) :
    K (s+u) x = heatOperator μ K u (K s x) := by
  ext y
  rw [heatOperator,ite_eq_left hu,KernelOperator.continuous_eval,H.restart s hs u hu]
  simp_rw [H.symm u hu y]

theorem entry (x y : Ω) : ContinuousOn (fun t => K t x y) (Ioi (0:ℝ)) := by
  intro t ht
  have hp : 0 < t := ht
  let v := K (t/2) x
  have hh : ContinuousAt (fun s => heatOperator μ K (s-t/2) v) t :=
    H.joint.continuousAt (prod_mem_nhds (Ici_mem_nhds (show 0 < t-t/2 by linarith)) univ_mem) |>.comp
      (f := fun s => (s-t/2,v)) (by fun_prop)
  have hl := (ContinuousMap.evalCLM ℝ (M := ℝ) y).continuous.continuousAt.comp hh
  refine ContinuousAt.continuousWithinAt (hl.congr ?_)
  filter_upwards [lt_mem_nhds (show t/2 < t by linarith)] with u hu
  have he := H.row (t/2) (half_pos hp) _ (sub_pos.mpr hu) x
  rw [add_sub_cancel] at he
  simp only [Function.comp_apply,he,v,ContinuousMap.evalCLM_apply]

def pair (K : ℝ → Kernel Ω) (x y : Ω) (t : ℝ) :=
  K t x x + K t y y + 2*K t x y

private theorem dot {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (x y : Ω) :
    moment μ (K u y) (K s x) = K (s+u) x y := by
  change (∫ z, K s x z * K u y z ∂μ) = _
  rw [H.restart s hs u hu]
  simp_rw [H.symm u hu y]

/-- Polarized diagonal values give scalar correlations even at two
distinct points. In particular the proof needs no eigenbasis. -/
theorem pair_correlation (x y : Ω) : Correlation (pair K x y) := by
  let v := fun s => K s x + K s y
  have hd {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
      moment μ (v u) (v s) = pair K x y (s+u) := by
    unfold v pair
    rw [map_add,swap,map_add,swap (K u x + K u y),map_add,
      swap (K s x),swap (K s x),swap (K s y),swap (K s y),H.dot hs hu,H.dot hs hu,H.dot hs hu,H.dot hs hu,
      H.symm (s+u) (add_pos hs hu) y x]
    ring
  have hr {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
      v (s+u) = heatOperator μ K u (v s) := by
    unfold v
    rw [H.row s hs u hu,H.row s hs u hu,map_add]
  have he {s h : ℝ} (hs : 0 < s) (hh : 0 < h) :
      pair K x y s - 2*pair K x y (s+h) + pair K x y (s+h+h) =
        moment μ (v (s/2)-v (s/2+h)) (v (s/2)-v (s/2+h)) := by
    have ha := half_pos hs
    have hb := add_pos ha hh
    rw [map_sub,swap,map_sub,swap (v (s/2)-v (s/2+h)),map_sub,
      hd ha ha,hd hb ha,hd ha hb,hd hb hb,
      show s/2+h+(s/2+h)=s+h+h by ring,show s/2+h+s/2=s+h by ring,
      show s/2+(s/2+h)=s+h by ring,add_halves]
    ring
  constructor
  · exact ((H.entry x x).add (H.entry y y)).add (continuousOn_const.mul (H.entry x y))
  · intro s hs
    unfold pair
    linarith [H.pos s hs x x,H.pos s hs y y,H.pos s hs x y]
  · intro s hs h hh
    have hl := H.contract (h/2) (half_pos hh) (v (s/2))
    rw [← hr (half_pos hs) (half_pos hh),hd (add_pos (half_pos hs) (half_pos hh)) (add_pos (half_pos hs) (half_pos hh)),
      hd (half_pos hs) (half_pos hs),add_halves,show s/2+h/2+(s/2+h/2)=s+h by ring] at hl
    exact hl
  · intro s hs h hh
    rw [he hs hh]
    exact integral_nonneg fun z => mul_self_nonneg _
  · intro s hs h hh k hk
    have hl := H.contract (k/2) (half_pos hk) (v (s/2)-v (s/2+h))
    rw [map_sub,← hr (half_pos hs) (half_pos hk),← hr (add_pos (half_pos hs) hh) (half_pos hk),
      show s/2+h+k/2=(s+k)/2+h by ring,← add_div] at hl
    rw [add_right_comm s h k,show s+h+h+k=s+k+h+h by ring,he (add_pos hs hk) hh,he hs hh]
    exact hl

end Data
end PlacementProofs.SmoothVessel
end
