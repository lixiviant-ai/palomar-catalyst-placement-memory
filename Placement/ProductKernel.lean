module
public import Placement.KernelOperator
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.ProductKernel
open KernelOperator

variable {Ω Ω' : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [TopologicalSpace Ω'] [CompactSpace Ω']

def pull (f : C(Ω',Ω)) : Kernel Ω →L[ℝ] Kernel Ω' :=
  ((ContinuousMap.compCLM ℝ ℝ f).compLeftContinuous ℝ Ω').comp
    (ContinuousMap.compCLM ℝ C(Ω,ℝ) f)

def tensor (α β : ℝ) (K : ℝ → Kernel Ω) (L : ℝ → Kernel Ω') (t : ℝ) :
    Kernel (Ω × Ω') :=
  pull ContinuousMap.fst (K (α*t)) * pull ContinuousMap.snd (L (β*t))

variable {α β t : ℝ} {K : ℝ → Kernel Ω} {L : ℝ → Kernel Ω'}

theorem tensor_apply (α β : ℝ) (K : ℝ → Kernel Ω) (L : ℝ → Kernel Ω') (t : ℝ)
    (x y : Ω × Ω') :
    tensor α β K L t x y = K (α*t) x.1 y.1 * L (β*t) x.2 y.2 := rfl

private theorem get_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} {t : ℝ} (h : DifferentiableAt ℝ f t) : HasDerivAt f (deriv f t) t :=
  h.hasDerivAt

private theorem comp_deriv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y)
    {f : ℝ → X} {d : X} {t : ℝ} (hd : HasDerivAt f d t) :
    HasDerivAt (fun s => L (f s)) (L d) t :=
  L.hasFDerivAt.comp_hasDerivAt t hd

private theorem pull_deriv (f : C(Ω',Ω)) (h : DifferentiableAt ℝ K (α*t)) :
    HasDerivAt (fun s => pull f (K (α*s))) (α • pull f (deriv K (α*t))) t := by
  have hx : HasDerivAt (fun s : ℝ => α*s) α t := by
    simpa using (hasDerivAt_id' t).const_mul α
  have hh := HasDerivAt.scomp (g₁ := K) t (get_deriv (f := K) h) hx
  rw [← map_smul]
  exact comp_deriv (Y := Kernel Ω') (f := K ∘ fun s => α*s) (pull f) hh

theorem tensor_derivative (hK : DifferentiableAt ℝ K (α*t)) (hL : DifferentiableAt ℝ L (β*t)) :
    HasDerivAt (tensor α β K L)
      ((α • pull ContinuousMap.fst (deriv K (α*t))) * pull ContinuousMap.snd (L (β*t)) +
        pull ContinuousMap.fst (K (α*t)) * (β • pull ContinuousMap.snd (deriv L (β*t)))) t :=
  HasDerivAt.mul (𝕜 := ℝ) (𝔸 := Kernel (Ω × Ω')) (x := t)
    (c := fun s => pull ContinuousMap.fst (K (α*s)))
    (d := fun s => pull ContinuousMap.snd (L (β*s)))
    (pull_deriv ContinuousMap.fst hK) (pull_deriv ContinuousMap.snd hL)

theorem tensor_deriv_apply (hK : DifferentiableAt ℝ K (α*t)) (hL : DifferentiableAt ℝ L (β*t))
    (x y : Ω × Ω') :
    deriv (tensor α β K L) t x y =
      α * deriv K (α*t) x.1 y.1 * L (β*t) x.2 y.2 +
      K (α*t) x.1 y.1 * (β * deriv L (β*t) x.2 y.2) := by
  rw [HasDerivAt.deriv (f := tensor α β K L) (tensor_derivative hK hL)]
  rfl

variable [MeasurableSpace Ω] [MeasurableSpace Ω']

structure Bounds (μ : Measure Ω) (n : ℕ) (C D : ℝ) (K : ℝ → Kernel Ω) : Prop where
  pos : ∀ t > 0, ∀ x y, 0 < K t x y
  mass : ∀ t > 0, ∀ x, (∫ y, K t x y ∂μ) = 1
  smooth : ∀ t > 0, ∀ x y, K t x y ≤ C*(1+t^(-(n:ℝ)/2))
  diff : ∀ t > 0, DifferentiableAt ℝ K t
  slope : ∀ t > 0, ∀ x, (∫ y, |deriv K t x y| ∂μ) ≤ D/t

variable {μ : Measure Ω} {ν : Measure Ω'} {n m : ℕ} {C D C' D' : ℝ}

theorem Bounds.operator_derivative [BorelSpace Ω] [IsProbabilityMeasure μ]
    (hK : Bounds μ n C D K) {S : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)}
    (hs : ∀ s > 0, S s = continuousOp μ (K s)) (ht : 0 < t) :
    ‖continuousOp μ (deriv K t)‖ ≤ D/t ∧ HasDerivAt S (continuousOp μ (deriv K t)) t := by
  have hm (x : Ω) : ∫ y, |deriv K t x y| ∂μ ≤ D/t := hK.slope _ ht x
  have : Nonempty Ω := by obtain ⟨z,_⟩ := (ae_of_all μ (fun _ => trivial)).exists; exact ⟨z⟩
  have hp : 0 ≤ D/t := (integral_nonneg (fun _ => abs_nonneg _)).trans (hm (Classical.arbitrary Ω))
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ hp
    intro v
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    rw [KernelOperator.continuous_eval]
    have hi := (field_integrable μ (deriv K t x)).abs.const_mul ‖v‖
    apply (norm_integral_le_of_norm_le hi _).trans
    · rw [integral_const_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hm x) (norm_nonneg _)
    · filter_upwards with y
      rw [norm_mul,Real.norm_eq_abs (deriv K t x y)]
      exact mul_le_mul_of_nonneg_right (v.norm_coe_le_norm y) (abs_nonneg _)
  · have hd := get_deriv (f := K) (hK.diff _ ht)
    apply (comp_deriv (Y := C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)) (continuousOp μ) (f := K) hd).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s h
    exact hs s h

private lemma factor {n : ℕ} (ht : 0 < t) (ha : 1 ≤ α) :
    1 + (α*t)^(-(n:ℝ)/2) ≤ 1 + t^(-(n:ℝ)/2) :=
  add_le_add le_rfl (rpow_le_rpow_of_nonpos ht
    (le_mul_of_one_le_left ht.le ha) (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) zero_le_two))

private lemma product_cost (ht : 0 < t) (n m : ℕ) :
    (1 + t^(-(n:ℝ)/2)) * (1 + t^(-(m:ℝ)/2)) ≤ 4 * (1+t^(-((n+m:ℕ):ℝ)/2)) := by
  rw [Nat.cast_add,neg_add,add_div,rpow_add ht]
  have hneg (l : ℕ) : -(l:ℝ)/2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) zero_le_two
  rcases le_total 1 t with h|h
  · have hn := rpow_le_one_of_one_le_of_nonpos h (hneg n)
    have hm := rpow_le_one_of_one_le_of_nonpos h (hneg m)
    nlinarith [mul_nonneg (rpow_nonneg ht.le (-(n:ℝ)/2)) (rpow_nonneg ht.le (-(m:ℝ)/2))]
  · have hn := one_le_rpow_of_pos_of_le_one_of_nonpos ht h (hneg n)
    have hm := one_le_rpow_of_pos_of_le_one_of_nonpos ht h (hneg m)
    nlinarith

private lemma smooth_mul (hK : Bounds μ n C D K) (hL : Bounds ν m C' D' L)
    (ha : 1 ≤ α) (hb : 1 ≤ β) (ht : 0 < t) (x y : Ω × Ω') :
    tensor α β K L t x y ≤ 4*C*C'*(1+t^(-((n+m:ℕ):ℝ)/2)) := by
  have h₁ := mul_pos (zero_lt_one.trans_le ha) ht
  have h₂ := mul_pos (zero_lt_one.trans_le hb) ht
  have hA := hK.smooth _ h₁ x.1 y.1
  have hB := hL.smooth _ h₂ x.2 y.2
  have hC : 0 < C := pos_of_mul_pos_left ((hK.pos _ h₁ x.1 y.1).trans_le hA) (by positivity)
  have hC' : 0 < C' := pos_of_mul_pos_left ((hL.pos _ h₂ x.2 y.2).trans_le hB) (by positivity)
  have hx := hA.trans (mul_le_mul_of_nonneg_left (factor ht ha) hC.le)
  have hy := hB.trans (mul_le_mul_of_nonneg_left (factor ht hb) hC'.le)
  apply (mul_le_mul hx hy (hL.pos _ h₂ _ _).le (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_left (product_cost ht n m) (mul_pos hC hC').le]

/-- The differentiated factors have separate row integrals. Each heat-rate
factor cancels against the same factor in the rescaled time. -/
private theorem slope_mul [BorelSpace Ω] [BorelSpace Ω']
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hK : Bounds μ n C D K) (hL : Bounds ν m C' D' L)
    (ha : 0 < α) (hb : 0 < β) (ht : 0 < t) (x : Ω × Ω') :
    (∫ y, |deriv (tensor α β K L) t x y| ∂μ.prod ν) ≤ (D+D')/t := by
  have h₁ := mul_pos ha ht
  have h₂ := mul_pos hb ht
  let f := fun z => α * |deriv K (α*t) x.1 z|
  let g := fun z => β * |deriv L (β*t) x.2 z|
  have hf : Integrable f μ := (field_integrable μ _).abs.const_mul α
  have hg : Integrable g ν := (field_integrable ν _).abs.const_mul β
  let F := fun y : Ω × Ω' => f y.1 * L (β*t) x.2 y.2
  let G := fun y : Ω × Ω' => K (α*t) x.1 y.1 * g y.2
  have hF : Integrable F (μ.prod ν) := hf.mul_prod (field_integrable ν _)
  have hG : Integrable G (μ.prod ν) := (field_integrable μ _).mul_prod hg
  have he (y : Ω × Ω') : |deriv (tensor α β K L) t x y| ≤ F y + G y := by
    rw [tensor_deriv_apply (hK.diff _ h₁) (hL.diff _ h₂)]
    apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_of_pos ha,abs_of_pos hb,abs_of_pos (hK.pos _ h₁ _ _),
      abs_of_pos (hL.pos _ h₂ _ _),F,G,f,g,le_refl]
  apply (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (hF.add hG) (ae_of_all _ he)).trans
  simp only [Pi.add_apply]
  rw [integral_add hF hG]
  unfold F G
  rw [integral_prod_mul f (L (β*t) x.2),integral_prod_mul (K (α*t) x.1) g,
    hK.mass _ h₁,hL.mass _ h₂,mul_one,one_mul]
  unfold f g
  rw [integral_const_mul,integral_const_mul,add_div]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left (hK.slope _ h₁ x.1) ha.le).trans_eq (by field_simp)
  · exact (mul_le_mul_of_nonneg_left (hL.slope _ h₂ x.2) hb.le).trans_eq (by field_simp)

theorem Bounds.tensor [BorelSpace Ω] [BorelSpace Ω']
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hK : Bounds μ n C D K) (hL : Bounds ν m C' D' L) (ha : 1 ≤ α) (hb : 1 ≤ β) :
    Bounds (μ.prod ν) (n+m) (4*C*C') (D+D') (ProductKernel.tensor α β K L) := by
  have hα := zero_lt_one.trans_le ha
  have hβ := zero_lt_one.trans_le hb
  refine ⟨?_,?_,fun _ ht => smooth_mul hK hL ha hb ht,?_,fun _ ht => slope_mul hK hL hα hβ ht⟩
  · intro t ht x y
    exact mul_pos (hK.pos _ (mul_pos hα ht) _ _) (hL.pos _ (mul_pos hβ ht) _ _)
  · intro t ht x
    simp only [tensor_apply]
    rw [integral_prod_mul (K (α*t) x.1) (L (β*t) x.2),hK.mass _ (mul_pos hα ht),
      hL.mass _ (mul_pos hβ ht),one_mul]
  · intro t ht
    exact HasDerivAt.differentiableAt (f := ProductKernel.tensor α β K L)
      (tensor_derivative (hK.diff _ (mul_pos hα ht)) (hL.diff _ (mul_pos hβ ht)))

end PlacementProofs.ProductKernel
end
