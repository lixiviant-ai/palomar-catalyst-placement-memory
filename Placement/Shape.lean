module

public import Placement.Slow
public import Placement.Substrate
public import Placement.Bias

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology

namespace PlacementProofs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {T ν a C ρ η : ℝ}

def shapeWeight (C ρ T t : ℝ) := C * exp (ρ*(t-T))
def shapeCost (C ρ : ℝ) := (C/ρ) * exp (C/ρ)

private theorem shape_integral (hC : 0 < C) (hρ : 0 < ρ) {t : ℝ} (ht : t ≤ T) :
    (∫ r in (0:ℝ)..t, shapeWeight C ρ T r) ≤ C/ρ := by
  have hd (r : ℝ) : HasDerivAt (fun s => exp (ρ*(s-T))/ρ) (exp (ρ*(r-T))) r := by
    convert ((((hasDerivAt_id' r).sub_const T).const_mul ρ).exp.div_const ρ) using 1
    field_simp
  unfold shapeWeight
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hd r) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [show C/ρ = C*(1/ρ) by ring]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans
    (div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hρ.le (sub_nonpos.mpr ht))) hρ.le)) hC.le

/-- Normalized heat evolution H acting on the two substrate fields. F, F₀ and
F₁ are the full, flat and first-variation reaction terms. The common free term
cancels in the first difference, and the variation has zero initial data. -/
structure ShapeMild (H : ℝ → X →ₗ[ℝ] X) (V V₀ Y F F₀ F₁ : ℝ → X) (a T : ℝ) : Prop where
  bound : ∀ t ≥ 0, ∀ x, ‖H t x‖ ≤ exp (a*t) * ‖x‖
  cont : ContinuousOn V (Icc 0 T) ∧ ContinuousOn V₀ (Icc 0 T) ∧ ContinuousOn Y (Icc 0 T)
  integrable : ∀ t ∈ Icc 0 T,
    IntervalIntegrable (fun r => H (t-r) (F r-F₀ r)) volume 0 t ∧
    IntervalIntegrable (fun r => H (t-r) (F₁ r)) volume 0 t
  base : ∀ t ∈ Icc 0 T, V t - V₀ t = ∫ r in (0:ℝ)..t, H (t-r) (F r - F₀ r)
  linear : ∀ t ∈ Icc 0 T, Y t = ∫ r in (0:ℝ)..t, H (t-r) (F₁ r)

/-- Local operator estimates used only inside the unit tube around V₀.
A and A₀ multiply the linear reaction by the actual and flat catalyst.
N includes the contrast and the quadratic term before its free decay. -/
structure ShapeRates (A A₀ A₁ : ℝ → X →ₗ[ℝ] X) (N V V₀ Y F F₀ F₁ : ℝ → X)
    (ν a C η T : ℝ) : Prop where
  full : ∀ t ∈ Icc 0 T, F t = A t (V t) + exp (-a*t) • N t
  flat : ∀ t ∈ Icc 0 T, F₀ t = A₀ t (V₀ t)
  linear : ∀ t ∈ Icc 0 T, F₁ t = A₀ t (Y t) + A₁ t (V₀ t)
  scale : ∀ t ∈ Icc 0 T, ∀ x, ‖A t x‖ ≤ shapeWeight C ν T t * ‖x‖
  base : ∀ t ∈ Icc 0 T, ∀ x, ‖A₀ t x‖ ≤ shapeWeight C ν T t * ‖x‖
  shift : ∀ t ∈ Icc 0 T, ∀ x, ‖A t x - A₀ t x‖ ≤ shapeWeight C ν T t * η * ‖x‖
  shift₀ : ∀ t ∈ Icc 0 T, ‖A t (V₀ t) - A₀ t (V₀ t)‖ ≤ shapeWeight C ν T t * η
  residual : ∀ t ∈ Icc 0 T, ‖A t (V₀ t) - A₀ t (V₀ t) - η • A₁ t (V₀ t)‖ ≤
    shapeWeight C ν T t * η^2
  quadratic : ∀ t ∈ Icc 0 T, ‖V t - V₀ t‖ ≤ 1 → ‖N t‖ ≤ shapeWeight C ν T t

variable {H A A₀ A₁ : ℝ → X →ₗ[ℝ] X} {V V₀ Y F F₀ F₁ N : ℝ → X}

private theorem shape_source (h : ShapeRates A A₀ A₁ N V V₀ Y F F₀ F₁ ν a C η T)
    {r : ℝ} (hr : r ∈ Icc 0 T) (hu : ‖V r - V₀ r‖ ≤ 1) :
    ‖F r-F₀ r‖ ≤ shapeWeight C ν T r * (η+‖V r-V₀ r‖+exp (-a*r)) ∧
    ‖F r-F₀ r-η • F₁ r‖ ≤ shapeWeight C ν T r *
      (η^2+η*‖V r-V₀ r‖+‖V r-V₀ r-η • Y r‖+exp (-a*r)) := by
  have hn : ‖exp (-a*r) • N r‖ ≤ exp (-a*r)*shapeWeight C ν T r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (h.quadratic r hr hu) (exp_pos _).le
  rw [h.full r hr, h.flat r hr, h.linear r hr]
  constructor
  · rw [show A r (V r) + exp (-a*r) • N r - A₀ r (V₀ r) =
        A r (V r-V₀ r) + (A r (V₀ r)-A₀ r (V₀ r)) + exp (-a*r) • N r by
          rw [map_sub]; abel]
    apply (norm_add_le _ _).trans
    apply (add_le_add ((norm_add_le _ _).trans
      (add_le_add (h.scale r hr _) (h.shift₀ r hr))) hn).trans
    exact le_of_eq (by ring)
  · rw [show A r (V r) + exp (-a*r) • N r - A₀ r (V₀ r) -
        η • (A₀ r (Y r)+A₁ r (V₀ r)) =
        A₀ r (V r-V₀ r-η • Y r) + (A r (V r-V₀ r) - A₀ r (V r-V₀ r)) +
        (A r (V₀ r)-A₀ r (V₀ r)-η • A₁ r (V₀ r)) + exp (-a*r) • N r by
          simp only [map_sub,map_smul,smul_add]; abel]
    apply (norm_add_le _ _).trans
    apply (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (h.base r hr _) (h.shift r hr _))) (h.residual r hr))) hn).trans
    exact le_of_eq (by ring)

private theorem source_decay {r t b : ℝ} (hC : 0 < C) (hρ : 0 < ρ)
    (ha : ρ ≤ a) (hd : 2*ρ ≤ ν-a) (hr : r ∈ Icc 0 t) (ht : t ≤ T) (hb : 0 ≤ b) :
    exp (a*(t-r)) * (shapeWeight C ν T r * (b+exp (-a*r))) ≤
    shapeWeight C ρ T r * (b+exp (-ρ*T)) := by
  have h₁ : a*(t-r)+ν*(r-T) ≤ ρ*(r-T) := by
    linarith [mul_nonneg (hρ.le.trans ha) (sub_nonneg.mpr ht),
      mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr (hr.2.trans ht)),
      mul_nonneg hρ.le (sub_nonneg.mpr (hr.2.trans ht))]
  have h₂ : a*(t-r)+ν*(r-T) + -a*r ≤ ρ*(r-T) + -ρ*T := by
    linarith [mul_nonneg (hρ.le.trans ha) (sub_nonneg.mpr ht),
      mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr (hr.2.trans ht)),
      mul_nonneg (sub_nonneg.mpr ha) hr.1]
  unfold shapeWeight
  rw [← mul_assoc, mul_left_comm (exp _) C, ← Real.exp_add, mul_assoc, mul_assoc C,
    mul_add (exp _), mul_add (exp _), ← Real.exp_add, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h₁) hb)
    (Real.exp_le_exp.mpr h₂)) hC.le

private theorem mild_shape_rule (h : ShapeMild H V V₀ Y F F₀ F₁ a T)
    {D : ℝ → ℝ} {B : ℝ → X} {t b : ℝ} (hC : 0 < C) (hρ : 0 < ρ)
    (ha : ρ ≤ a) (hd : 2*ρ ≤ ν-a) (ht : t ∈ Icc 0 T) (hb : 0 ≤ b)
    (hD : ContinuousOn D (Icc 0 T)) (hpos : ∀ r, 0 ≤ D r)
    (heq : D t = ‖∫ r in (0:ℝ)..t, H (t-r) (B r)‖)
    (hsrc : ∀ r ∈ Icc 0 t, ‖B r‖ ≤ shapeWeight C ν T r * (b+D r+exp (-a*r))) :
    D t ≤ C/ρ * (b+exp (-ρ*T)) + ∫ r in (0:ℝ)..t, shapeWeight C ρ T r * D r := by
  have hg : Continuous (shapeWeight C ρ T) := by unfold shapeWeight; fun_prop
  have hf : ContinuousOn D (Icc 0 t) := hD.mono (Icc_subset_Icc le_rfl ht.2)
  have hbound : D t ≤ ∫ r in (0:ℝ)..t,
      shapeWeight C ρ T r * (b+exp (-ρ*T)+D r) := by
    rw [heq]
    apply intervalIntegral.norm_integral_le_of_norm_le ht.1
    · apply Eventually.of_forall
      intro r hr'
      have hr := Ioc_subset_Icc_self hr'
      apply (h.bound _ (sub_nonneg.mpr hr.2) _).trans
      apply (mul_le_mul_of_nonneg_left (hsrc r hr) (exp_pos _).le).trans
      rw [add_right_comm b (exp _)]
      exact source_decay hC hρ ha hd hr ht.2 (add_nonneg hb (hpos r))
    · exact (hg.continuousOn.mul (continuousOn_const.add hf)).intervalIntegrable_of_Icc ht.1
  apply hbound.trans
  simp_rw [mul_add (shapeWeight _ _ _ _) (b+exp _)]
  rw [intervalIntegral.integral_add (f := fun r => shapeWeight C ρ T r * (b+exp (-ρ*T)))
    (g := fun r => shapeWeight C ρ T r * D r) ((hg.mul continuous_const).intervalIntegrable _ _)
    ((hg.continuousOn.mul hf).intervalIntegrable_of_Icc ht.1),
    intervalIntegral.integral_mul_const]
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (shape_integral hC hρ ht.2) (by positivity)) _

/-- Two perturbative estimates on the entire clock. One can take any positive ρ
below both a and (ν-a)/2, which is possible precisely in the slow regime. -/
theorem shape_perturbation (h : ShapeMild H V V₀ Y F F₀ F₁ a T)
    (hs : ShapeRates A A₀ A₁ N V V₀ Y F F₀ F₁ ν a C η T)
    (hC : 0 < C) (hρ : 0 < ρ) (ha : ρ ≤ a) (hd : 2*ρ ≤ ν-a)
    (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hsmall : shapeCost C ρ * (η+exp (-ρ*T)) < 1)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖V t-V₀ t‖ ≤ shapeCost C ρ * (η+exp (-ρ*T)) ∧
    ‖V t-V₀ t-η • Y t‖ ≤ shapeCost C ρ * (1+shapeCost C ρ) * (η^2+exp (-ρ*T)) := by
  let D := fun r => ‖V r-V₀ r‖
  let R := fun r => ‖V r-V₀ r-η • Y r‖
  have hD : ContinuousOn D (Icc 0 T) := (h.cont.1.sub h.cont.2.1).norm
  have hR : ContinuousOn R (Icc 0 T) :=
    ((h.cont.1.sub h.cont.2.1).sub (continuousOn_const.smul h.cont.2.2)).norm
  have hg : Continuous (shapeWeight C ρ T) := by unfold shapeWeight; fun_prop
  have hp (r) : 0 ≤ shapeWeight C ρ T r := by unfold shapeWeight; positivity
  have h₀ : D 0 = 0 := by simp [D,h.base 0 ⟨le_rfl,ht.1.trans ht.2⟩]
  have hz : 0 < shapeCost C ρ := by unfold shapeCost; positivity
  have hdif (s : ℝ) (hs' : s ∈ Icc 0 T) :
      D s ≤ shapeCost C ρ * (η+exp (-ρ*T)) := by
    rw [shapeCost, mul_right_comm]
    apply no_first_exit hD h₀ hg.continuousOn (fun r _ => hp r) (by positivity)
      (shape_integral hC hρ le_rfl) _ _ hs'
    · rwa [mul_right_comm, ← shapeCost]
    · intro x hx hu
      apply mild_shape_rule h (B := fun r => F r-F₀ r) hC hρ ha hd hx hη hD
        (fun _ => norm_nonneg _) (congrArg norm (h.base x hx))
      exact fun r hr => (shape_source hs ⟨hr.1,hr.2.trans hx.2⟩ (hu r hr)).1
  refine ⟨hdif t ht,?_⟩
  let b := η^2 + η * (shapeCost C ρ * (η+exp (-ρ*T)))
  have hb : 0 ≤ b := by unfold b; positivity
  have herr : R t ≤ (C/ρ * (b+exp (-ρ*T))) * exp (C/ρ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (shape_integral hC hρ ht.2)) (by positivity))
    apply gronwall_variable ht.1 (hR.mono (Icc_subset_Icc le_rfl ht.2))
      hg.continuousOn (fun r _ => hp r)
    intro s hs'
    have hsT : s ∈ Icc 0 T := ⟨hs'.1,hs'.2.trans ht.2⟩
    apply mild_shape_rule h (B := fun r => F r-F₀ r-η • F₁ r) hC hρ ha hd hsT hb hR
      (fun _ => norm_nonneg _)
    · simp only [R,h.base s hsT,h.linear s hsT]
      rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_sub (h.integrable s hsT).1
        (g := fun r => η • H (s-r) (F₁ r)) ((h.integrable s hsT).2.smul η)]
      simp only [map_sub,map_smul]
    · intro r hr
      have hrT : r ∈ Icc 0 T := ⟨hr.1,hr.2.trans hsT.2⟩
      have hdiff := hdif r hrT
      apply (shape_source hs hrT (hdiff.trans hsmall.le)).2.trans
      exact mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hdiff hη) _) _) _)
        (by unfold shapeWeight; positivity)
  rw [mul_right_comm, ← shapeCost] at herr
  apply herr.trans
  rw [mul_assoc (shapeCost _ _) (1+_)]
  apply mul_le_mul_of_nonneg_left _ hz.le
  unfold b
  linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hη') hz.le) (exp_pos (-ρ*T)).le]

omit [NormedSpace ℝ X] in
private theorem shape_tri (x y : X) : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by
  simpa using norm_add_le (x-y) y

section BiasRates
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  {P : ℝ → C(Ω,ℝ) →ₗ[ℝ] C(Ω,ℝ)} {c : ℝ → C(Ω,ℝ)} {ζ : C(Ω,ℝ)}
  {k μ L B : ℝ}

/-- A single constant for all bounds, independent of the clock and bias. -/
def shapeConstant (L B : ℝ) := L * (4*B^2) * L

/-- Convert the catalyst comparison into the perturbative operator bounds.
J is the bilinear product of the catalyst field with the linear reaction.
The quadratic map only needs its local bound on a fixed ball. -/
theorem rates_of_bias (J : C(Ω,ℝ) →ₗ[ℝ] X →ₗ[ℝ] X)
    (hJ : ∀ f x, ‖J f x‖ ≤ L*‖f‖*‖x‖)
    (hL : 1 ≤ L) (hB : 1 ≤ B) (h : BiasHeat P c ζ ν T k μ η)
    (hν : 0 < ν) (hT : 0 < T) (hk : 0 ≤ k) (hμ : 0 ≤ μ)
    (hζ : ‖ζ‖ ≤ B) (hη : 0 < η) (hsmall : 4*(η*B) < 1)
    (hv : ∀ t ∈ Icc 0 T, ‖V₀ t‖ ≤ L)
    (hn : ∀ t ∈ Icc 0 T, ‖V t-V₀ t‖ ≤ 1 → ‖N t‖ ≤ L*‖c t‖)
    (hf : ∀ t ∈ Icc 0 T, F t = J (c t) (V t) + exp (-a*t) • N t)
    (hf₀ : ∀ t ∈ Icc 0 T, F₀ t = J (flat ν T t • (1:C(Ω,ℝ))) (V₀ t))
    (hf₁ : ∀ t ∈ Icc 0 T, F₁ t = J (flat ν T t • (1:C(Ω,ℝ))) (Y t) +
      J (seedDerivative ν T μ k t • ζ) (V₀ t)) :
    ShapeRates (fun t => J (c t)) (fun t => J (flat ν T t • (1:C(Ω,ℝ))))
      (fun t => J (seedDerivative ν T μ k t • ζ)) N V V₀ Y F F₀ F₁ ν a
      (shapeConstant L B) η T := by
  have hL' := zero_lt_one.trans_le hL
  have hB' := zero_lt_one.trans_le hB
  have hb {t : ℝ} (ht : t ∈ Icc 0 T) := bias_shape h hν hT hk hμ hζ
    (by rw [abs_of_pos hη]; positivity) (by rwa [abs_of_pos hη]) ht
  let E := fun r => exp (ν*(r-T))
  let Z := fun r => flat ν T r • (1:C(Ω,ℝ))
  have hz (r) (hr : r ∈ Icc 0 T) : ‖Z r‖ ≤ E r := by
    have he : exp (-ν*T) ≤ E r := Real.exp_le_exp.mpr (by nlinarith [hr.1])
    unfold Z
    rw [norm_smul,Real.norm_eq_abs]
    apply (mul_le_of_le_one_right (abs_nonneg _) unit_norm_bound).trans
    change |E r/(1-exp (-ν*T)+E r)| ≤ E r
    have hx : 1 ≤ 1-exp (-ν*T)+E r := by linarith
    have hp : 0 ≤ E r := (exp_pos _).le
    rw [abs_of_nonneg (div_nonneg hp (by linarith))]
    exact div_le_self hp hx
  have hs (r) (hr : r ∈ Icc 0 T) : ‖c r-Z r‖ ≤ 4*B^2*η*E r := by
    have h₁ := (hb hr).1
    rw [abs_of_pos hη] at h₁
    apply h₁.trans
    rw [mul_right_comm 2 η]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by nlinarith : 2*B ≤ 4*B^2) hη.le) (exp_pos _).le
  have hc (r) (hr : r ∈ Icc 0 T) : ‖c r‖ ≤ 4*B^2*E r := by
    have h₁ := (hb hr).1
    rw [abs_of_pos hη] at h₁
    apply (shape_tri _ (Z r)).trans
    apply (add_le_add h₁ (hz r hr)).trans
    change 2*η*B*E r + E r ≤ _
    rw [show 2*η*B*E r+E r = (2*η*B+1)*E r by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (exp_pos _).le
  have hrate (r) (hr : r ∈ Icc 0 T) : L*‖c r‖ ≤ shapeWeight (shapeConstant L B) ν T r := by
    apply (mul_le_mul_of_nonneg_left (hc r hr) hL'.le).trans
    unfold shapeWeight shapeConstant E
    rw [mul_right_comm _ L (exp _), ← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hL
  refine ⟨hf,hf₀,hf₁,?_,?_,?_,?_,?_,?_⟩
  · intro r hr x
    exact (hJ _ _).trans (mul_le_mul_of_nonneg_right (hrate r hr) (norm_nonneg _))
  · intro r hr x
    apply (hJ _ _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
    apply (mul_le_mul_of_nonneg_left (hz r hr) hL'.le).trans
    unfold shapeWeight shapeConstant E
    exact mul_le_mul_of_nonneg_right
      (le_trans (le_mul_of_one_le_right hL'.le (by nlinarith : 1 ≤ 4*B^2))
        (le_mul_of_one_le_right (by positivity) hL)) (exp_pos _).le
  · intro r hr x
    rw [← LinearMap.sub_apply, ← map_sub]
    apply (hJ _ _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (mul_le_mul_of_nonneg_left (hs r hr) hL'.le).trans
    unfold shapeWeight shapeConstant E
    linarith only [mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ L*(4*B^2)*η*exp (ν*(r-T)) by positivity)]
  · intro r hr
    rw [← LinearMap.sub_apply, ← map_sub]
    apply (hJ _ _).trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (hs r hr) hL'.le) (hv r hr)
      (norm_nonneg _) (by unfold E; positivity)).trans
    unfold shapeWeight shapeConstant E
    exact le_of_eq (by ring)
  · intro r hr
    rw [← LinearMap.sub_apply, ← map_sub, ← LinearMap.smul_apply, ← map_smul,
      ← LinearMap.sub_apply, ← map_sub, smul_smul]
    apply (hJ _ _).trans
    have he : E r ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hν.le (sub_nonpos.mpr hr.2))
    have h₂ : (E r)^2 ≤ E r := pow_le_of_le_one (exp_pos _).le he (by norm_num)
    apply (mul_le_mul (mul_le_mul_of_nonneg_left ((hb hr).2.trans
      (mul_le_mul_of_nonneg_left h₂ (by positivity))) hL'.le) (hv r hr)
      (norm_nonneg _) (by unfold E; positivity)).trans
    unfold shapeWeight shapeConstant E
    exact le_of_eq (by ring)
  · intro r hr hx
    exact (hn r hr hx).trans (hrate r hr)

end BiasRates

section Projection
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
abbrev ShapeSpace (Ω : Type*) [TopologicalSpace Ω] := C(Ω,ℝ) × C(Ω,ℝ)

/-- Pointwise catalyst multiplication followed by the linear reaction matrix. -/
def shapeJ : C(Ω,ℝ) →ₗ[ℝ] ShapeSpace Ω →ₗ[ℝ] ShapeSpace Ω :=
  LinearMap.mk₂ ℝ (fun (f : C(Ω,ℝ)) (z : ShapeSpace Ω) =>
    (f * (-(z.1+z.2)), f * (z.1-(3:ℝ) • z.2)))
    (by intros; ext <;> simp <;> ring) (by intros; ext <;> simp)
    (by intros; ext <;> simp <;> ring) (by intros; ext <;> simp <;> ring)

theorem shapeJ_bound {L : ℝ} (hL : 4 ≤ L) (f : C(Ω,ℝ)) (z : ShapeSpace Ω) :
    ‖shapeJ f z‖ ≤ L*‖f‖*‖z‖ := by
  have h₁ : ‖z.1‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h₂ : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  rw [mul_comm L, mul_assoc, Prod.norm_def (shapeJ f z)]
  refine max_le (le_trans (norm_mul_le f (-(z.1+z.2))) ?_)
    (le_trans (norm_mul_le f (z.1-(3:ℝ) • z.2)) ?_)
  · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [norm_neg]
    linarith [norm_add_le z.1 z.2, norm_nonneg z, mul_le_mul_of_nonneg_right hL (norm_nonneg z)]
  · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    linarith [mul_le_mul_of_nonneg_right hL (norm_nonneg z)]

variable [MeasurableSpace Ω] [BorelSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]

/-- The only heat-generator assumption needed to identify the projected tangent
is the tested linear equation. The normalized first diffusion rate cancels
and the second leaves the gap d. -/
theorem shape_projection {p q : ℝ → ℝ} {d k μ : ℝ} (ψ ζ : C(Ω,ℝ))
    {Y F₁ : ℝ → ShapeSpace Ω} {t : ℝ}
    (hf : F₁ t = shapeJ (flat ν T t • (1:C(Ω,ℝ))) (Y t) +
      shapeJ (seedDerivative ν T μ k t • ζ) (p t • ψ, q t • ψ))
    (h₁ : HasDerivAt (fun r => moment m ψ (Y r).1) (moment m ψ (F₁ t).1) t)
    (h₂ : HasDerivAt (fun r => moment m ψ (Y r).2)
      (moment m ψ (F₁ t).2 - d*moment m ψ (Y t).2) t) :
    ShapeAt (flat ν T) (fun r => moment m ψ (ζ*ψ) * seedDerivative ν T μ k r)
      p q (fun r => moment m ψ (Y r).1) (fun r => moment m ψ (Y r).2) d t := by
  have ha : (F₁ t).1 = (-flat ν T t) • ((Y t).1+(Y t).2) -
      (seedDerivative ν T μ k t*(p t+q t)) • (ζ*ψ) := by
    rw [hf]
    ext x
    simp [shapeJ]
    ring
  have hb : (F₁ t).2 = flat ν T t • ((Y t).1 - (3:ℝ) • (Y t).2) +
      (seedDerivative ν T μ k t*(p t-3*q t)) • (ζ*ψ) := by
    rw [hf]
    ext x
    simp [shapeJ]
    ring
  rw [ha] at h₁
  rw [hb] at h₂
  constructor
  · convert h₁ using 1
    simp only [map_add,map_sub,map_smul,smul_eq_mul]
    ring
  · convert h₂ using 1
    simp only [map_add,map_sub,map_smul,smul_eq_mul]
    ring

/-- Testing the field remainder gives the scalar estimate required by SlowControl. -/
theorem shape_readout_error {ψ : C(Ω,ℝ)} {P Z p Φ e : ℝ}
    {v y : ShapeSpace Ω} (hp : ‖ψ‖ ≤ P) (hψ : moment m ψ ψ = 1)
    (hr : ‖v.1-p • ψ-η • y.1‖ ≤ Z*(η^2+exp (-ρ*T))) (he : |p-Φ| ≤ e) :
    |moment m ψ v.1 - Φ - η * moment m ψ y.1| ≤ P*Z*η^2 + (P*Z*exp (-ρ*T)+e) := by
  have h := (moment_bound m ψ (v.1-p • ψ-η • y.1)).trans
    (mul_le_mul hp hr (norm_nonneg _) ((norm_nonneg ψ).trans hp))
  simp only [map_sub,map_smul,smul_eq_mul,hψ,mul_one] at h
  rw [abs_le] at h he ⊢
  constructor <;> linarith

end Projection

/-- A finite flat catalyst is exactly a translated logistic curve. -/
def flatDelay (ν T : ℝ) := -log (1-exp (-ν*T))/ν

theorem flat_translated (hν : 0 < ν) (hT : 0 < T) (s : ℝ) :
    flat ν T s = gate ν (flatDelay ν T-T+s) := by
  have hp := flat_denom hν hT
  unfold flat gate
  rw [show -ν*(flatDelay ν T-T+s) = log (1-exp (-ν*T)) - ν*(s-T) by
    unfold flatDelay; field_simp; ring, Real.exp_sub, Real.exp_log hp]
  field_simp
  ring

def shapeReferenceError {d : ℝ} (hν : 0 < ν) (hd : 0 ≤ d) (T : ℝ) :=
  amplitude (reaction (1,0)) * exposure ν (flatDelay ν T-T) +
    dist (reference hν hd (flatDelay ν T)) (reference hν hd 0)

theorem shape_reference_bound {d : ℝ} {p q : ℝ → ℝ} (hν : 0 < ν) (hd : 0 ≤ d)
    (hT : 0 < T) (hp : Adjoint (flat ν T) p q d) :
    |p T - (reference hν hd 0).1| ≤ shapeReferenceError hν hd T := by
  let s := flatDelay ν T
  let r := s-T
  have hs : ModeSolution (fun t => gate ν (r+t)) d (1,0) (fun u => (p u,q u)) := by
    refine ⟨Prod.ext hp.1 hp.2.1, fun t ht => ?_⟩
    dsimp only [r,s]
    rw [← flat_translated hν hT]
    exact (hp.2.2.1 t ht).prodMk (hp.2.2.2 t ht)
  have he : (p T,q T) = trajectory ν hd r (1,0) s := by
    unfold trajectory
    rw [show s-r = T by unfold r; ring]
    exact mode_unique (fun t => ⟨(gate_bounds _ _).1.le,(gate_bounds _ _).2.le⟩)
      hd hs (propagate_solves ν r hd (1,0)) (show T ∈ Ici 0 from hT.le)
  have h := (dist_le_amplitude _ _).trans (reference_error (t := s) (u := r)
    hν hd (sub_le_self _ hT.le))
  rw [← he,dist_comm] at h
  have h' := (dist_triangle (p T,q T) (reference hν hd s) (reference hν hd 0)).trans
    (add_le_add_left h _)
  rw [Prod.dist_eq,Real.dist_eq] at h'
  exact (le_max_left _ _).trans h'

theorem shape_reference_zero {d : ℝ} (hν : 0 < ν) (hd : 0 ≤ d) :
    Tendsto (shapeReferenceError hν hd) atTop (𝓝 0) := by
  have he : Tendsto (fun t => exp (-ν*t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul,id_eq] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hν)
  have hs : Tendsto (flatDelay ν) atTop (𝓝 0) := by
    unfold flatDelay
    simpa using! (((he.const_sub 1).log (by norm_num)).neg.div_const ν)
  have hr : Tendsto (fun t => flatDelay ν t-t) atTop atBot := by
    simp_rw [sub_eq_add_neg]
    exact hs.add_atBot tendsto_neg_atTop_atBot
  have hu := (show HasDerivAt _ _ _ from reference_solves hν hd 0).continuousAt.tendsto.comp hs
  have hd' := (hu.dist (tendsto_const_nhds (x := reference hν hd 0)))
  simpa [shapeReferenceError,Function.comp_def] using!
    (((exposure_atBot hν).comp hr).const_mul (amplitude (reaction (1,0)))).add hd'

section Runs

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]

def shapeBase (ψ : C(Ω,ℝ)) (p q : ℝ → ℝ) (t : ℝ) : ShapeSpace Ω :=
  (p t • ψ,q t • ψ)

/-- A run supplies the normalized mild trajectories, the homogeneous mode
equation, and the two tested heat-generator identities for the linearized
trajectory. The local quadratic estimate is needed only within distance one
of the flat trajectory. The coefficient L may include the contrast bound. -/
structure ShapeRun (ψ ζ : C(Ω,ℝ)) (ν a d μ k T η L U : ℝ) where
  heat : ℝ → C(Ω,ℝ) →ₗ[ℝ] C(Ω,ℝ)
  catalyst : ℝ → C(Ω,ℝ)
  bias : BiasHeat heat catalyst ζ ν T k μ η
  H : ℝ → ShapeSpace Ω →ₗ[ℝ] ShapeSpace Ω
  V : ℝ → ShapeSpace Ω
  Y : ℝ → ShapeSpace Ω
  N : ℝ → ShapeSpace Ω
  F : ℝ → ShapeSpace Ω
  F₀ : ℝ → ShapeSpace Ω
  F₁ : ℝ → ShapeSpace Ω
  p : ℝ → ℝ
  q : ℝ → ℝ
  baseMode : Adjoint (flat ν T) p q d
  mild : ShapeMild H V (shapeBase ψ p q) Y F F₀ F₁ a T
  quadratic : ∀ t ∈ Icc 0 T, ‖V t-shapeBase ψ p q t‖ ≤ 1 → ‖N t‖ ≤ L*‖catalyst t‖
  full : ∀ t ∈ Icc 0 T, F t = shapeJ (catalyst t) (V t) + exp (-a*t) • N t
  base : ∀ t ∈ Icc 0 T, F₀ t = shapeJ (flat ν T t • (1:C(Ω,ℝ))) (shapeBase ψ p q t)
  linear : ∀ t ∈ Icc 0 T, F₁ t = shapeJ (flat ν T t • (1:C(Ω,ℝ))) (Y t) +
      shapeJ (seedDerivative ν T μ k t • ζ) (shapeBase ψ p q t)
  first : ∀ t ∈ Icc 0 T, HasDerivAt (fun r => moment m ψ (Y r).1) (moment m ψ (F₁ t).1) t
  second : ∀ t ∈ Icc 0 T, HasDerivAt (fun r => moment m ψ (Y r).2)
      (moment m ψ (F₁ t).2 - d*moment m ψ (Y t).2) t
  reading : U = moment m ψ (V T).1

variable {m} {ψ ζ : C(Ω,ℝ)} {d μ k B L U : ℝ}

def shapeRemainder (L B ρ : ℝ) :=
  let Z := shapeCost (shapeConstant L B) ρ
  L * (Z*(1+Z))

theorem ShapeRun.estimate (run : ShapeRun m ψ ζ ν a d μ k T η L U)
    (hν : 0 < ν) (hd : 0 ≤ d) (hT : 0 < T) (hk : 0 ≤ k) (hμ : 0 ≤ μ)
    (hρ : 0 < ρ) (ha : ρ ≤ a) (hgap : 2*ρ ≤ ν-a)
    (hL : 4 ≤ L) (hB : 1 ≤ B) (hp : ‖ψ‖ ≤ L) (hn : moment m ψ ψ = 1)
    (hζ : ‖ζ‖ ≤ B) (hη : 0 < η) (hsmall : 4*(η*B) < 1)
    (hclose : shapeCost (shapeConstant L B) ρ * (η+exp (-ρ*T)) < 1) :
    ∃ p q u v : ℝ → ℝ,
      Adjoint (flat ν T) p q d ∧ u 0 = 0 ∧ v 0 = 0 ∧
      (∀ t ∈ Icc 0 T, ShapeAt (flat ν T)
        (fun r => moment m ψ (ζ*ψ) * seedDerivative ν T μ k r) p q u v d t) ∧
      |U - (reference hν hd 0).1 - η*u T| ≤ shapeRemainder L B ρ * η^2 +
        (shapeRemainder L B ρ * exp (-ρ*T) + shapeReferenceError hν hd T) := by
  have hL' : 1 ≤ L := by linarith
  have hv (t : ℝ) (ht : t ∈ Icc 0 T) : ‖shapeBase ψ run.p run.q t‖ ≤ L := by
    have hc (s : ℝ) (_ : 0 ≤ s) : 0 ≤ flat ν T s := by
      have h := flat_denom hν hT
      unfold flat
      positivity
    obtain ⟨h₁,h₂⟩ := row_unit hd hc run.baseMode ht.1
    simp only [shapeBase,Prod.norm_def,norm_smul,Real.norm_eq_abs]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) h₁).trans hp)
      ((mul_le_of_le_one_left (norm_nonneg _) h₂).trans hp)
  have hr := rates_of_bias shapeJ (shapeJ_bound hL) hL' hB run.bias hν hT hk hμ
    hζ hη hsmall hv run.quadratic run.full run.base run.linear
  have hC : 0 < shapeConstant L B := by unfold shapeConstant; positivity
  have hη' : η ≤ 1 := by nlinarith
  have herr := (shape_perturbation run.mild hr hC hρ ha hgap hη.le hη' hclose
    (right_mem_Icc.mpr hT.le)).2
  have hz : run.Y 0 = 0 := by rw [run.mild.linear 0 ⟨le_rfl,hT.le⟩]; simp
  refine ⟨run.p,run.q,fun t => moment m ψ (run.Y t).1,fun t => moment m ψ (run.Y t).2,
    run.baseMode,by simp [hz],by simp [hz],?_,?_⟩
  · exact fun t ht => shape_projection m ψ ζ (run.linear t ht) (run.first t ht) (run.second t ht)
  · nth_rw 1 [run.reading]
    apply shape_readout_error (v := run.V T) (y := run.Y T)
      (Z := shapeCost (shapeConstant L B) ρ * (1 + shapeCost (shapeConstant L B) ρ)) m hp hn _ (shape_reference_bound hν hd hT run.baseMode)
    rw [Prod.norm_def] at herr
    exact (le_max_left _ _).trans herr

/-- A family of mild runs with a common bound and arbitrarily small fixed
biases satisfies the precise error interface of the finite sign argument. -/
theorem slowControl_of_runs {D : Type*} {S : ℕ → Set D} {read : ℕ → D → ℝ}
    {time rate : ℕ → ℝ} {η₀ : ℝ}
    (hν : 0 < ν) (hd : 0 ≤ d) (ha : 0 < a) (hgap : a < ν)
    (ht : ∀ n, 0 < time n) (hT : Tendsto time atTop atTop)
    (hk : ∀ n, 0 ≤ rate n) (hμ : 0 ≤ μ)
    (hL : 4 ≤ L) (hB : 1 ≤ B) (hp : ‖ψ‖ ≤ L) (hn : moment m ψ ψ = 1)
    (hζ : ‖ζ‖ ≤ B) (h₀ : 0 < η₀)
    (hrun : ∀ η, 0 < η → η ≤ η₀ → ∀ᶠ n in atTop, ∃ y ∈ S n,
      Nonempty (ShapeRun m ψ ζ ν a d μ (rate n) (time n) η L (read n y))) :
    SlowControl ν d μ (moment m ψ (ζ*ψ)) time rate S read (reference hν hd 0).1 := by
  intro M φ hφ _
  let ρ := min a ((ν-a)/2)
  have hρ : 0 < ρ := lt_min ha (by linarith)
  have ha' : ρ ≤ a := min_le_left _ _
  have hg : 2*ρ ≤ ν-a := by linarith [show ρ ≤ (ν-a)/2 from min_le_right _ _]
  let Z := shapeCost (shapeConstant L B) ρ
  have hZ : 0 < Z := by unfold Z shapeCost shapeConstant; positivity
  have hB' := zero_lt_one.trans_le hB
  have hrem : 0 < shapeRemainder L B ρ := by
    unfold shapeRemainder
    change 0 < L*(Z*(1+Z))
    positivity
  refine ⟨shapeRemainder L B ρ,min η₀ (min (1/8/B) (1/2/Z)),hrem,
    by positivity,fun η hη hη' => ?_⟩
  obtain ⟨hη₀,hηB,hηZ⟩ := (le_min_iff.mp hη').imp_right le_min_iff.mp
  have hsmall : 4*(η*B) < 1 := by linarith [(le_div_iff₀ hB').mp hηB]
  have hZη : Z*η ≤ 1/2 := by linarith [(le_div_iff₀ hZ).mp hηZ]
  have he : Tendsto (fun n => exp (-ρ*time (φ n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp ((hT.comp hφ.tendsto_atTop).const_mul_atTop hρ)
  have herr := (he.const_mul (shapeRemainder L B ρ)).add
    ((shape_reference_zero hν hd).comp (hT.comp hφ.tendsto_atTop))
  rw [mul_zero,add_zero] at herr
  refine ⟨_,herr,?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually (hrun η hη hη₀),
    he.eventually (gt_mem_nhds (by positivity : 0 < 1/2/Z))] with n hrunN hn'
  obtain ⟨y,hy,⟨run⟩⟩ := hrunN
  have hcl : Z*(η+exp (-ρ*time (φ n))) < 1 := by
    linarith [(lt_div_iff₀ hZ).mp hn']
  exact ⟨y,hy,run.estimate hν hd (ht _) (hk _) hμ hρ ha' hg hL hB hp hn hζ hη hsmall hcl⟩

end Runs

end PlacementProofs
end
