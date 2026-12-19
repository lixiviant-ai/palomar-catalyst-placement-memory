module
public import Placement.Projection
public import Placement.Fluctuation

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def average (v : C(Ω, ℝ)) := moment μ 1 v

theorem average_eq (v : C(Ω, ℝ)) : average μ v = ∫ x, v x ∂μ := by
  simp [average,moment]

omit [MeasurableSpace Ω] [BorelSpace Ω] in
theorem unit_norm_bound : ‖(1:C(Ω, ℝ))‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro x
  simp

theorem average_bound (v : C(Ω, ℝ)) : |average μ v| ≤ ‖v‖ :=
  (moment_bound μ 1 v).trans (mul_le_of_le_one_left (norm_nonneg _) unit_norm_bound)

def removeMean : C(Ω, ℝ) →ₗ[ℝ] C(Ω, ℝ) where
  toFun v := v - moment μ 1 v • (1:C(Ω, ℝ))
  map_add' u v := by rw [map_add,add_smul]; abel
  map_smul' r v := by simp [smul_sub,mul_smul]

theorem removeMean_bound (v : C(Ω, ℝ)) : ‖removeMean μ v‖ ≤ 2 * ‖v‖ := by
  change ‖v - average μ v • (1:C(Ω, ℝ))‖ ≤ _
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,two_mul]
  exact add_le_add le_rfl ((mul_le_of_le_one_right (abs_nonneg _) unit_norm_bound).trans
    (average_bound μ _))

theorem removeMean_constant (r : ℝ) :
    removeMean μ ((r • (1:C(Ω, ℝ)))^2) = 0 := by
  rw [show (r • (1:C(Ω, ℝ)))^2 = r^2 • (1:C(Ω, ℝ)) by ext; simp]
  change _ - moment μ 1 (r^2 • (1:C(Ω,ℝ))) • (1:C(Ω,ℝ)) = 0
  rw [map_smul,moment_one,smul_eq_mul,mul_one,sub_self]

def massNorm (v : C(Ω, ℝ)) := ∫ x, |v x| ∂μ

theorem massNorm_bound (v : C(Ω, ℝ)) : massNorm μ v ≤ ‖v‖ := by
  have h := integral_mono (field_integrable μ v).abs (integrable_const ‖v‖)
    (fun x => by simpa only [Real.norm_eq_abs] using v.norm_coe_le_norm x)
  simpa [massNorm] using h

theorem massNorm_sub (u v : C(Ω, ℝ)) :
    massNorm μ (u-v) ≤ massNorm μ u + massNorm μ v := by
  unfold massNorm
  rw [← integral_add (field_integrable μ u).abs (field_integrable μ v).abs]
  exact integral_mono (field_integrable μ (u-v)).abs
    ((field_integrable μ u).abs.add (field_integrable μ v).abs)
    (fun x => abs_sub _ _)

theorem mass_of_nonneg (v : C(Ω, ℝ)) (hv : ∀ x, 0 ≤ v x) :
    massNorm μ v = average μ v := by
  rw [average_eq]
  simp only [massNorm,abs_of_nonneg (hv _)]


/-- A positive heat evolution of a unit-mass seed is reduced by the
quadratic sink. The comparison is expressed pointwise for positive times. -/
theorem mild_comparison {f g : Ω → ℝ} {E : ℝ} (hE : 0 < E)
    (v : C(Ω, ℝ)) (hv : ∀ x, 0 ≤ v x) (hg : ∀ x, 0 ≤ g x)
    (hf : Integrable f μ) (hm : (∫ x, f x ∂μ) = 1)
    (heq : ∀ x, v x = E*(f x-g x)) {R : ℝ} (hR : 0 ≤ R) (hp : ∀ x, f x ≤ R) :
    ‖v‖ ≤ E*R ∧ massNorm μ v ≤ E := by
  have hu (x : Ω) : v x ≤ E*f x := by
    rw [heq]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (hg x)) hE.le
  constructor
  · apply (ContinuousMap.norm_le _ (mul_nonneg hE.le hR)).mpr
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (hv x)]
    exact (hu x).trans (mul_le_mul_of_nonneg_left (hp x) hE.le)
  · rw [mass_of_nonneg μ v hv,average_eq]
    have h := integral_mono (field_integrable μ v) (hf.const_mul E) hu
    simpa only [integral_const_mul,hm,mul_one] using h

variable {T k ν C M : ℝ} {n : ℕ}
def spatialCost (n : ℕ) (C ν M : ℝ) :=
  fluctuationCost C ν M (1 + C * (1 + (1/2 : ℝ)^(-(n:ℝ)/2)) * (1/ν))

/-- The heat evolution P acts after removal of the mean. H is the heat
evolution of the initial profile. At time zero c may be set to zero
as a placeholder; all trace data are imposed separately on the moments. -/
structure HeatData (n : ℕ) (C ν M T k : ℝ) (P : ℝ → C(Ω,ℝ) → C(Ω,ℝ))
    (c : ℝ → C(Ω,ℝ)) (H : ℝ → Ω → ℝ) : Prop where
  bound : ∀ s, 0 ≤ s → ∀ v, ‖P s v‖ ≤ M * exp (-s) * ‖v‖
  cap : ∀ r ∈ Icc 0 T, ‖c r‖ ≤ 1
  positive : ∀ r ∈ Icc 0 T, ∀ x, 0 ≤ c r x
  start : c 0 = 0
  heat : ∀ r ∈ Ioc 0 T, Integrable (H r) μ ∧ (∫ x, H r x ∂μ) = 1 ∧
    ∀ x, H r x ≤ C * (1 + (k*r)^(-(n:ℝ)/2))
  sink : ∀ r ∈ Ioc 0 T, ∃ g : Ω → ℝ, (∀ x, 0 ≤ g x) ∧
    ∀ x, c r x = exp (ν*(r-T))*(H r x-g x)
  cont : ContinuousOn (fun r => (1/exp (ν*(r-T))) • removeMean μ (c r)) (Icc (1/k) T)
  mild : ∀ x ∈ Icc (1/k) T, (1/exp (ν*(x-T))) • removeMean μ (c x) =
      P (k*(x-1/k)) ((1/exp (ν*(1/k-T))) • removeMean μ (c (1/k))) -
        ∫ r in (1/k)..x, P (k*(x-r)) ((ν/exp (ν*(r-T))) • removeMean μ ((c r)^2))

theorem spatial_bounds {P : ℝ → C(Ω,ℝ) → C(Ω,ℝ)}
    {c : ℝ → C(Ω,ℝ)} {H : ℝ → Ω → ℝ} (h : HeatData μ n C ν M T k P c H)
    (hn : 0 < n) (hC : 1 ≤ C) (hν : 0 < ν) (hk : 0 < k) (hM : 0 ≤ M)
    (hξ : 1 ≤ k*T) (hrem : heatRemainder n C ν T ≤ 1) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖removeMean μ (c t)‖ ≤ spatialCost n C ν M * heatDecay n C ν T k t ∧
    massNorm μ (removeMean μ (c t)) ≤ spatialCost n C ν M * exp (ν*(t-T))*exp (-(k*t)) := by
  let R := fun r => C*(1 + (k*r)^(-(n:ℝ)/2))
  have aux (r : ℝ) (hr : r ∈ Ioc 0 T) :
      ‖c r‖ ≤ exp (ν*(r-T))*R r ∧ massNorm μ (c r) ≤ exp (ν*(r-T)) := by
    obtain ⟨g,hg,heq⟩ := h.sink r hr
    obtain ⟨hi,hm,hp⟩ := h.heat r hr
    have hr' := hr.1
    exact mild_comparison μ (exp_pos _) (c r) (h.positive r ⟨hr'.le,hr.2⟩)
      hg hi hm heq (by unfold R; positivity) hp
  rw [mul_assoc (spatialCost n C ν M)]
  refine catalyst_fluctuation (removeMean μ) P (massNorm μ) c
    (fun r => average μ (c r) • (1:C(Ω,ℝ))) R hn hC hν hk hM
    (removeMean_bound μ) h.bound (massNorm_bound μ) (massNorm_sub μ) h.cap
    (fun r hr => (aux r hr).1) (fun _ _ => le_rfl) ?_
    (fun _ _ => removeMean_constant μ _) h.cont h.mild hξ hrem ht
  intro r hr
  have hm : massNorm μ (c r) ≤ exp (ν*(r-T)) := by
    rcases hr.1.eq_or_lt with he|he
    · rw [← he,h.start]
      simp [massNorm,(exp_pos _).le]
    exact (aux r ⟨he,hr.2⟩).2
  refine ⟨hm,?_⟩
  rw [norm_smul,Real.norm_eq_abs,← mass_of_nonneg μ _ (h.positive r hr),
    abs_of_nonneg (show 0 ≤ massNorm μ (c r) from integral_nonneg (fun _ => abs_nonneg _))]
  exact (mul_le_of_le_one_right (integral_nonneg (fun _ => abs_nonneg _))
    unit_norm_bound).trans hm

end PlacementProofs


