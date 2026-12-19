module
public import Placement.IntervalBasis

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.IntervalBasis

/-- All modes including the constant are specified. -/
structure Spectral (S : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)) : Prop where
  modes : ∀ t ≥ 0, ∀ n : ℕ, S t (mode n) = exp (-((n:ℝ)^2)*t) • mode n
  contraction : ∀ t ≥ 0, ∀ v, ‖S t v‖ ≤ ‖v‖

theorem ext_modes {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A B : C(Ω,ℝ) →L[ℝ] X)
    (h : ∀ n, A (mode n) = B (mode n)) (v : C(Ω,ℝ)) : A v = B v := by
  refine closure_minimal (s := (polys : Set C(Ω,ℝ))) ?_
    (isClosed_eq A.continuous B.continuous) (dense v)
  intro w hw
  change A w = B w
  change w ∈ Submodule.span ℝ (range mode) at hw
  induction hw using Submodule.span_induction with
  | mem x hx => obtain ⟨n,rfl⟩ := hx; exact h n
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul r x _ hx => rw [map_smul,map_smul,hx]

theorem nonzero_mode (v : C(Ω,ℝ)) (hv : v ≠ 0) (hz : (∫ z, v z ∂μ) = 0) :
    ∃ n : ℕ, 0 < n ∧ moment μ (mode n) v ≠ 0 := by
  by_contra! hn
  have hh : ∀ n : ℕ, testCLM μ v (mode n) = (0 : C(Ω,ℝ) →L[ℝ] ℝ) (mode n) := by
    intro n
    change moment μ v (mode n) = 0
    rcases n.eq_zero_or_pos with h|h
    · simpa [h,moment] using hz
    simpa [moment,mul_comm] using hn n h
  have he : (∫ z, v z * v z ∂μ) = 0 := ext_modes _ _ hh v
  have ha := (integral_eq_zero_iff_of_nonneg (f := fun z => v z * v z)
    (fun _ => mul_self_nonneg _) (field_integrable μ (v*v))).mp he
  have heq := Measure.eq_of_ae_eq ha (v.continuous.mul v.continuous) continuous_const
  apply hv
  ext z
  exact mul_self_eq_zero.mp (congrFun heq z)

namespace Spectral
variable {S : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)} (h : Spectral S)
include h

theorem zero : ∀ v, S 0 v = v := by
  apply ext_modes _ (ContinuousLinearMap.id ℝ _)
  intro n
  simp [h.modes 0 le_rfl]

theorem evolution : ∀ u ≥ 0, ∀ t ≥ 0, ∀ v, S (t+u) v = S t (S u v) := by
  intro u hu t ht
  apply ext_modes _ ((S t).comp (S u))
  intro n
  rw [ContinuousLinearMap.comp_apply,h.modes _ (add_nonneg ht hu),h.modes u hu,map_smul,
    h.modes t ht,smul_smul,← exp_add,mul_add,add_comm]

theorem constants : ∀ t ≥ 0, S t 1 = 1 := by
  intro t ht
  simpa using h.modes t ht 0

theorem first : ∀ t ≥ 0, S t ψ = exp (-t) • ψ := by
  intro t ht
  rw [ψ,map_smul,h.modes t ht,smul_comm]
  simp

theorem test (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (v : C(Ω,ℝ)) :
    moment μ (mode n) (S t v) = exp (-((n:ℝ)^2)*t) * moment μ (mode n) v := by
  refine ext_modes ((testCLM μ (mode n)).comp (S t))
    (exp (-((n:ℝ)^2)*t) • testCLM μ (mode n)) ?_ v
  intro m
  change moment μ (mode n) (S t (mode m)) = _ * moment μ (mode n) (mode m)
  rw [h.modes t ht,map_smul,smul_eq_mul]
  by_cases e : n = m
  · rw [e]
  rw [orthogonal e,mul_zero,mul_zero]

theorem mass : ∀ t ≥ 0, ∀ v, (∫ z, S t v z ∂μ) = ∫ z, v z ∂μ := by
  intro t ht v
  simpa [moment] using h.test t ht 0 v

theorem symmetric : ∀ t ≥ 0, ∀ u v : C(Ω,ℝ),
    (∫ z, S t v z * u z ∂μ) = ∫ z, v z * S t u z ∂μ := by
  intro t ht u v
  have hx (n : ℕ) : testCLM μ (S t v) (mode n) =
      (testCLM μ v).comp (S t) (mode n) := by
    change moment μ (S t v) (mode n) = moment μ v (S t (mode n))
    rw [h.modes t ht,map_smul,smul_eq_mul]
    simpa [moment,mul_comm] using h.test t ht n v
  have he : moment μ (S t v) u = moment μ v (S t u) := ext_modes _ _ hx u
  simpa [moment,mul_comm] using he

theorem frequency (v : C(Ω,ℝ)) (hv : v ≠ 0) (hz : (∫ z, v z ∂μ) = 0) {r : ℝ}
    (he : S 1 v = exp (-r) • v) : ∃ n : ℕ, 0 < n ∧ r = (n:ℝ)^2 := by
  obtain ⟨n,hn,hm⟩ := nonzero_mode v hv hz
  have e := h.test 1 zero_le_one n v
  rw [he,map_smul,smul_eq_mul,mul_one] at e
  exact ⟨n,hn,neg_injective (exp_injective (mul_right_cancel₀ hm e))⟩

theorem normalized : ∀ v : C(Ω,ℝ), v ≠ 0 → (∫ z, v z ∂μ) = 0 → ∀ r > 0,
    (∀ t ≥ 0, S t v = exp (-r*t) • v) → 1 ≤ r := by
  intro v hv hz r _ he
  obtain ⟨n,hn,rfl⟩ := h.frequency v hv hz (r := r) (by simpa using he 1 zero_le_one)
  exact one_le_pow₀ (by exact_mod_cast hn : (1:ℝ) ≤ n)

theorem fixed : ∀ v : C(Ω,ℝ), (∫ z, v z ∂μ) = 0 → (∀ t ≥ 0, S t v = v) → v = 0 := by
  intro v hz he
  by_contra hv
  obtain ⟨n,hn,e⟩ := h.frequency v hv hz (r := 0) (by simpa using he 1 zero_le_one)
  exact (by positivity : 0 < (n:ℝ)^2).ne e

theorem dist_le (t : ℝ) (ht : 0 ≤ t) (u v : C(Ω,ℝ)) :
    dist (S t u) (S t v) ≤ dist u v := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact h.contraction t ht _

theorem poly_cont {w : C(Ω,ℝ)} (hw : w ∈ polys) :
    ContinuousOn (fun t => S t w) (Ici 0) := by
  change w ∈ Submodule.span ℝ (range mode) at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n,rfl⟩ := hx
    exact (show ContinuousOn (fun t => exp (-((n:ℝ)^2)*t) • mode n) (Ici 0) by
      fun_prop).congr (fun t ht => h.modes t ht n)
  | zero => simp [continuousOn_const]
  | add x y _ _ hx hy => simpa only [map_add,Pi.add_def] using hx.add hy
  | smul r x _ hx => simpa only [map_smul,Pi.smul_apply] using
      (show ContinuousOn (fun t => r • S t x) (Ici 0) by fun_prop)

theorem joint : ContinuousOn (fun p : ℝ × C(Ω,ℝ) => S p.1 p.2) (Ici 0 ×ˢ univ) := by
  rintro ⟨t,v⟩ ⟨ht,_⟩
  apply Metric.continuousWithinAt_iff'.mpr
  intro ε hε
  have hδ : 0 < ε/4 := by positivity
  obtain ⟨w,hw,hd⟩ := Metric.mem_closure_iff.mp (dense v) (ε/4) hδ
  have h₁ : ContinuousOn (fun p : ℝ × C(Ω,ℝ) => S p.1 w) (Ici 0 ×ˢ univ) :=
    (h.poly_cont hw).comp continuous_fst.continuousOn (fun _ h => h.1)
  have h₂ : ContinuousOn (fun p : ℝ × C(Ω,ℝ) => p.2) (Ici 0 ×ˢ univ) :=
    continuous_snd.continuousOn
  have hp : (t,v) ∈ Ici 0 ×ˢ (univ : Set C(Ω,ℝ)) := ⟨ht,trivial⟩
  filter_upwards [self_mem_nhdsWithin,Metric.continuousWithinAt_iff'.mp
    (h₁ _ hp) _ hδ,Metric.continuousWithinAt_iff'.mp (h₂ _ hp) _ hδ] with p hs ha hb
  change dist (S p.1 w) (S t w) < ε/4 at ha
  change dist p.2 v < ε/4 at hb
  apply lt_of_le_of_lt (dist_triangle _ (S p.1 w) _)
  have he := (h.dist_le p.1 hs.1 p.2 w).trans (dist_triangle _ v _)
  have hf := h.dist_le t ht w v
  rw [dist_comm w v] at hf
  linarith [dist_triangle (S p.1 w) (S t w) (S t v)]

end Spectral
end PlacementProofs.IntervalBasis
end
