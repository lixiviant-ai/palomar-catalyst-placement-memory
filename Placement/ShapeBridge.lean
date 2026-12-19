module

public import Placement.Shape
public import Placement.Duhamel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology NNReal
namespace PlacementProofs

section Volterra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {T a : ℝ} {H : ℝ → X →ₗ[ℝ] X} {F : ℝ → X → X}

omit [CompleteSpace X] in
private theorem volterra_cont (hH : Continuous (fun z : ℝ × X => H z.1 z.2))
    {f : ℝ → X} (hf : Continuous f) :
    Continuous (fun t => ∫ r in (0:ℝ)..t, H (t-r) (f r)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun t r => H (t-r) (f r)) _ continuous_id
  exact hH.comp ((continuous_fst.sub continuous_snd).prodMk (hf.comp continuous_snd))

private theorem damped_mass (t : ℝ) :
    (∫ r in (0:ℝ)..t, exp (8*(r-t))) ≤ 1/8 := by
  have hd (r : ℝ) : HasDerivAt (fun s => exp (8*(s-t))/8) (exp (8*(r-t))) r := by
    convert ((((hasDerivAt_id' r).sub_const t).const_mul 8).exp.div_const 8) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (Continuous.intervalIntegrable (by fun_prop) _ _), sub_self, mul_zero, exp_zero]
  exact sub_le_self _ (by positivity)

/-- A weighted contraction constructs the entire linearized trajectory. The
source is extended continuously outside the interval to simplify endpoints. -/
theorem shape_volterra (hT : 0 ≤ T) (a : ℝ)
    (hH : Continuous (fun z : ℝ × X => H z.1 z.2))
    (hbound : ∀ t ≥ 0, ∀ x, ‖H t x‖ ≤ exp (a*t)*‖x‖)
    (hc : Continuous (fun z : ℝ × X => F z.1 z.2))
    (hl : ∀ t ∈ Icc 0 T, ∀ x y, ‖F t x-F t y‖ ≤ 4*‖x-y‖) :
    ∃ Y G : ℝ → X, Continuous Y ∧ Continuous G ∧ (∀ t ∈ Icc 0 T, G t = F t (Y t)) ∧
      ∀ t, Y t = ∫ r in (0:ℝ)..t, H (t-r) (G r) := by
  let b := a+8
  let G := fun (u : C(Icc (0:ℝ) T,X)) (r : ℝ) =>
    F r (exp (b*r) • u (projIcc 0 T hT r))
  have hg (u) : Continuous (G u) :=
    hc.comp (continuous_id.prodMk ((show Continuous (fun r : ℝ => exp (b*r)) by fun_prop).smul
      (u.continuous.comp continuous_projIcc)))
  let Y := fun u (t : ℝ) => ∫ r in (0:ℝ)..t, H (t-r) (G u r)
  have hy (u) : Continuous (Y u) := volterra_cont hH (hg u)
  let A : C(Icc (0:ℝ) T,X) → C(Icc (0:ℝ) T,X) := fun u =>
    ⟨fun t => exp (-(b*t.val)) • Y u t.val, by
      exact (show Continuous (fun t : Icc (0:ℝ) T => exp (-(b*t.val))) by fun_prop).smul
        ((hy u).comp continuous_subtype_val)⟩
  have hA : ContractingWith (1/2 : ℝ≥0) A := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    let s := t.val
    have hs : 0 ≤ s := t.property.1
    have hi (z) : IntervalIntegrable (fun r => H (s-r) (G z r)) volume 0 s :=
      (hH.comp ((continuous_const.sub continuous_id).prodMk (hg z))).intervalIntegrable _ _
    change ‖exp (-(b*s)) • Y u s - exp (-(b*s)) • Y v s‖ ≤ _
    unfold Y
    rw [← smul_sub, ← intervalIntegral.integral_sub (hi u) (hi v),
      ← intervalIntegral.integral_smul]
    have hx : ‖∫ r in (0:ℝ)..s, exp (-(b*s)) •
        (H (s-r) (G u r)-H (s-r) (G v r))‖ ≤
        ∫ r in (0:ℝ)..s, 4*‖u-v‖ * exp (8*(r-s)) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hs _
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      apply Eventually.of_forall
      intro r hr
      have hr' : r ∈ Icc 0 T := ⟨hr.1.le,hr.2.trans t.property.2⟩
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _), ← map_sub]
      apply (mul_le_mul_of_nonneg_left (hbound _ (sub_nonneg.mpr hr.2) _) (exp_pos _).le).trans
      have h := hl r hr' (exp (b*r) • u (projIcc 0 T hT r)) (exp (b*r) • v (projIcc 0 T hT r))
      rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)] at h
      have h' := h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((u-v).norm_coe_le_norm (projIcc 0 T hT r)) (exp_pos _).le) (by norm_num))
      apply (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h' (exp_pos _).le) (exp_pos _).le).trans
      rw [show 8*(r-s) = -(b*s)+(a*(s-r)+b*r) by unfold b; ring,
        Real.exp_add,Real.exp_add]
      exact le_of_eq (by ring)
    rw [intervalIntegral.integral_const_mul] at hx
    apply hx.trans
    apply (mul_le_mul_of_nonneg_left (damped_mass s) (by positivity : 0 ≤ 4*‖u-v‖)).trans
    exact le_of_eq (by ring)
  obtain ⟨u,hu,_⟩ := hA.exists_fixedPoint 0 (by finiteness)
  refine ⟨Y u,G u,hy u,hg u,?_,fun _ => rfl⟩
  intro t ht
  have hf : exp (-(b*t)) • Y u t = u ⟨t,ht⟩ :=
    congrArg (fun w : C(Icc (0:ℝ) T,X) => w ⟨t,ht⟩) hu
  unfold G
  rw [projIcc_of_mem _ ht, ← hf, smul_smul, ← Real.exp_add, add_neg_cancel, exp_zero,one_smul]

/-- Testing the mild equation with an eigenfunctional gives the exact modal ODE,
including both endpoints. -/
theorem shape_test_derivative {Y G : ℝ → X} (L : X →L[ℝ] ℝ) (d t : ℝ)
    (hH : Continuous (fun z : ℝ × X => H z.1 z.2)) (hg : Continuous G)
    (htest : ∀ s v, L (H s v) = exp (-d*s)*L v)
    (hy : ∀ t, Y t = ∫ r in (0:ℝ)..t, H (t-r) (G r)) :
    HasDerivAt (fun r => L (Y r)) (L (G t)-d*L (Y t)) t := by
  let g := fun r => exp (d*r)*L (G r)
  have hc : Continuous g := by unfold g; fun_prop
  have he (s : ℝ) : L (Y s) = exp (-d*s)*(∫ r in (0:ℝ)..s, g r) := by
    have hi : Continuous (fun r => H (s-r) (G r)) :=
      hH.comp ((continuous_const.sub continuous_id).prodMk hg)
    rw [hy,← L.intervalIntegral_comp_comm (hi.intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    rw [htest, show -d*(s-r) = -d*s+d*r by ring,Real.exp_add,mul_assoc]
  have hf := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  simp_rw [he]
  convert (((hasDerivAt_id' t).const_mul (-d)).exp.mul hf) using 1
  unfold g
  rw [← mul_assoc (exp _) (exp _) _,← Real.exp_add,show -d*t+d*t = 0 by ring,Real.exp_zero]
  ring

end Volterra

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  {P : ℝ → C(Ω,ℝ) →ₗ[ℝ] C(Ω,ℝ)} {ψ ζ : C(Ω,ℝ)} {a b c : ℝ → C(Ω,ℝ)}
  {T x y ν k μ η δ M : ℝ}

/-- Extend the normalized heat evolution to negative arguments only to
continue the two first-mode moments through time zero. -/
def shapeHeat (P : ℝ → C(Ω,ℝ) →ₗ[ℝ] C(Ω,ℝ)) (x y t : ℝ) :
    ShapeSpace Ω →ₗ[ℝ] ShapeSpace Ω where
  toFun z := (exp (x*max t 0) • P (x*max t 0) z.1,
    exp (y*max t 0-(y-x)*t) • P (y*max t 0) z.2)
  map_add' z w := by simp [smul_add]
  map_smul' l z := by simp [smul_comm l]

omit [CompactSpace Ω] in
theorem shapeHeat_pos {t : ℝ} (ht : 0 ≤ t) (z : ShapeSpace Ω) :
    shapeHeat P x y t z = exp (x*t) • (P (x*t) z.1,P (y*t) z.2) := by
  simp [shapeHeat,max_eq_left ht,show y*t-(y-x)*t = x*t by ring]

theorem shapeHeat_bound (h : BiasHeat P c ζ ν T k μ η)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (t : ℝ) (ht : 0 ≤ t) (z : ShapeSpace Ω) :
    ‖shapeHeat P x y t z‖ ≤ exp (x*t)*‖z‖ := by
  rw [shapeHeat_pos ht,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (max_le_max (h.contraction (mul_nonneg hx ht) _)
    (h.contraction (mul_nonneg hy ht) _)) (exp_pos _).le

omit [CompactSpace Ω] in
theorem shapeHeat_cont (h : BiasHeat P c ζ ν T k μ η)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Continuous (fun z : ℝ × ShapeSpace Ω => shapeHeat P x y z.1 z.2) := by
  have aux {r : ℝ} (hr : 0 ≤ r) {f : ℝ × ShapeSpace Ω → C(Ω,ℝ)} (hf : Continuous f) :
      Continuous (fun z : ℝ × ShapeSpace Ω => P (r*max z.1 0) (f z)) :=
    h.joint.comp_continuous ((continuous_const.mul
      (continuous_fst.max continuous_const)).prodMk hf) (fun z =>
      ⟨mul_nonneg hr (le_max_right _ _),mem_univ _⟩)
  exact Continuous.prodMk ((show Continuous (fun z : ℝ × ShapeSpace Ω =>
      exp (x*max z.1 0)) by fun_prop).smul (aux hx continuous_snd.fst))
    ((show Continuous (fun z : ℝ × ShapeSpace Ω =>
      exp (y*max z.1 0-(y-x)*z.1)) by fun_prop).smul (aux hy continuous_snd.snd))

variable [MeasurableSpace Ω] [BorelSpace Ω] {m : Measure Ω} [IsProbabilityMeasure m]

theorem shapeHeat_tests (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : ∀ s ≥ 0, ∀ v, moment m ψ (P s v) = exp (-s)*moment m ψ v)
    (t : ℝ) (z : ShapeSpace Ω) :
    moment m ψ (shapeHeat P x y t z).1 = moment m ψ z.1 ∧
    moment m ψ (shapeHeat P x y t z).2 = exp (-(y-x)*t)*moment m ψ z.2 := by
  simp only [shapeHeat,LinearMap.coe_mk,AddHom.coe_mk,map_smul,smul_eq_mul,
    hs _ (mul_nonneg hx (le_max_right t 0)), hs _ (mul_nonneg hy (le_max_right t 0)),
    ← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  rw [show y*max t 0-(y-x)*t + -(y*max t 0) = -(y-x)*t by ring]

  simp

theorem linear_shape_exists {p q : ℝ → ℝ}
    (h : BiasHeat P c ζ ν T k μ η) (hν : 0 < ν) (hT : 0 < T)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : ∀ s ≥ 0, ∀ v, moment m ψ (P s v) = exp (-s)*moment m ψ v)
    (hp : Adjoint (flat ν T) p q (y-x)) :
    ∃ Y F₁ : ℝ → ShapeSpace Ω, Continuous Y ∧ Continuous F₁ ∧
      (∀ t, Y t = ∫ r in (0:ℝ)..t, shapeHeat P x y (t-r) (F₁ r)) ∧
      (∀ t ∈ Icc 0 T, F₁ t = shapeJ (flat ν T t • (1:C(Ω,ℝ))) (Y t) +
        shapeJ (seedDerivative ν T μ k t • ζ) (shapeBase ψ p q t)) ∧
      (∀ t, HasDerivAt (fun r => moment m ψ (Y r).1) (moment m ψ (F₁ t).1) t) ∧
      (∀ t, HasDerivAt (fun r => moment m ψ (Y r).2)
        (moment m ψ (F₁ t).2 - (y-x)*moment m ψ (Y t).2) t) := by
  have hp' : Continuous (fun t => p (max t 0)) :=
    (show ContinuousOn p (Ici 0) from fun r hr =>
      (hp.2.2.1 r hr).continuousAt.continuousWithinAt).comp_continuous
        (continuous_id.max continuous_const) (fun t => le_max_right _ _)
  have hq' : Continuous (fun t => q (max t 0)) :=
    (show ContinuousOn q (Ici 0) from fun r hr =>
      (hp.2.2.2 r hr).continuousAt.continuousWithinAt).comp_continuous
        (continuous_id.max continuous_const) (fun t => le_max_right _ _)
  let F := fun (t : ℝ) (v : ShapeSpace Ω) =>
    shapeJ (flat ν T t • (1:C(Ω,ℝ))) v +
      shapeJ (seedDerivative ν T μ k t • ζ) (shapeBase ψ p q (max t 0))
  have hc : Continuous (fun z : ℝ × ShapeSpace Ω => F z.1 z.2) := by
    have hf : Continuous (flat ν T) := continuous_iff_continuousAt.mpr fun t =>
      (flat_deriv hν hT t).continuousAt
    have hg : Continuous (seedDerivative ν T μ k) := continuous_iff_continuousAt.mpr fun t =>
      (seedDerivative_solves hν hT μ k t).continuousAt
    have hp'' := hp'.comp (continuous_fst (Y := ShapeSpace Ω))
    have hq'' := hq'.comp (continuous_fst (Y := ShapeSpace Ω))
    simp only [Function.comp_def] at hp'' hq''
    simp only [F,shapeJ,LinearMap.mk₂_apply,shapeBase]
    have h₁ := hp''.smul (continuous_const (y := ψ))
    have h₂ := hq''.smul (continuous_const (y := ψ))
    have h₃ := (hg.comp (continuous_fst (Y := ShapeSpace Ω))).smul (continuous_const (y := ζ))
    refine Continuous.add (by fun_prop) (Continuous.prodMk ?_ ?_)
    · exact h₃.mul (h₁.add h₂).neg
    · exact h₃.mul (h₁.sub ((continuous_const (y := (3:ℝ))).smul h₂))
  have hl (t : ℝ) (_ : t ∈ Icc 0 T) (u v : ShapeSpace Ω) :
      ‖F t u-F t v‖ ≤ 4*‖u-v‖ := by
    have hd := flat_denom hν hT
    have hflat : ‖flat ν T t • (1:C(Ω,ℝ))‖ ≤ 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by unfold flat; positivity : 0 < flat ν T t)]
      apply (mul_le_of_le_one_right (by unfold flat; positivity : 0 ≤ flat ν T t) unit_norm_bound).trans
      exact ((div_le_one (by positivity : 0 < 1-exp (-ν*T)+exp (ν*(t-T)))).mpr
        (by linarith))
    unfold F
    rw [add_sub_add_right_eq_sub,← map_sub]
    exact (shapeJ_bound (L := 4) le_rfl _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hflat) (norm_nonneg _))
  have hH := shapeHeat_cont h hx hy
  obtain ⟨Y,G,hY,hG,hf,heq⟩ :=
    shape_volterra hT.le x hH (shapeHeat_bound h hx hy) hc hl
  refine ⟨Y,G,hY,hG,heq,fun t ht => ?_,fun t => ?_,fun t => ?_⟩
  · simpa only [F,max_eq_left ht.1] using hf t ht
  · let L := (testCLM m ψ).comp (ContinuousLinearMap.fst ℝ C(Ω,ℝ) C(Ω,ℝ))
    have htest (s : ℝ) (z : ShapeSpace Ω) : L (shapeHeat P x y s z) = exp (-(0:ℝ)*s)*L z := by
      rw [neg_zero,zero_mul,exp_zero,one_mul]
      exact (shapeHeat_tests hx hy hs s z).1
    simpa only [zero_mul,sub_zero] using! shape_test_derivative L 0 t hH hG htest heq
  · let L := (testCLM m ψ).comp (ContinuousLinearMap.snd ℝ C(Ω,ℝ) C(Ω,ℝ))
    exact shape_test_derivative L (y-x) t hH hG (fun s z =>
      (shapeHeat_tests hx hy hs s z).2) heq

section Product
omit [MeasurableSpace Ω] [BorelSpace Ω] in
theorem shape_product_bound {z : ShapeSpace Ω} {K : ℝ} (hz : ‖z‖ ≤ K) :
    ‖z.1*z.2‖ ≤ K^2 ∧ ‖z.1*z.2 - (2:ℝ) • (z.2^2)‖ ≤ 3*K^2 := by
  have hk := (norm_nonneg z).trans hz
  rw [Prod.norm_def,max_le_iff] at hz
  have h := (norm_mul_le z.1 z.2).trans (mul_le_mul hz.1 hz.2 (norm_nonneg _) hk)
  rw [← sq] at h
  refine ⟨h, (norm_sub_le _ _).trans ?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hs := (norm_mul_le z.2 z.2).trans (mul_le_mul hz.2 hz.2 (norm_nonneg _) hk)
  rw [← sq, ← sq] at hs
  linarith

def shapeQuadratic (δ : ℝ) (f : C(Ω,ℝ)) (z : ShapeSpace Ω) : ShapeSpace Ω :=
  (f*(-δ • (z.1*z.2)),f*(δ • (z.1*z.2 - (2:ℝ) • (z.2^2))))

omit [MeasurableSpace Ω] [BorelSpace Ω] in
theorem shapeQuadratic_bound {z : ShapeSpace Ω} {K L : ℝ} (f : C(Ω,ℝ))
    (hz : ‖z‖ ≤ K) (hL : |δ| *(3*K^2) ≤ L) :
    ‖shapeQuadratic δ f z‖ ≤ L * ‖f‖ := by
  obtain ⟨h₁,h₂⟩ := shape_product_bound hz
  rw [mul_comm L,Prod.norm_def,max_le_iff]
  constructor
  · apply (norm_mul_le f (-δ • (z.1*z.2))).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [norm_smul,Real.norm_eq_abs,abs_neg]
    exact (mul_le_mul_of_nonneg_left (by nlinarith : ‖z.1*z.2‖ ≤ 3*K^2)
      (abs_nonneg _)).trans hL
  · apply (norm_mul_le f (δ • (z.1*z.2 - (2:ℝ) • (z.2^2)))).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)).trans hL

def scaledField (x : ℝ) (a b : ℝ → C(Ω,ℝ)) (t : ℝ) : ShapeSpace Ω :=
  exp (x*t) • (a t,b t)

def scaledSource (δ x : ℝ) (a b c : ℝ → C(Ω,ℝ)) (t : ℝ) : ShapeSpace Ω :=
  exp (x*t) • (c t * sourceA δ (a t) (b t), c t * sourceB δ (a t) (b t))

omit [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω] in
theorem scaledSource_eq (t : ℝ) :
    scaledSource δ x a b c t = shapeJ (c t) (scaledField x a b t) +
      exp (-x*t) • shapeQuadratic δ (c t) (scaledField x a b t) := by
  have he := (exp_pos (x*t)).ne'
  have h₃ (s : Ω) : (3:C(Ω,ℝ)) s = (3:ℝ) := by
    rw [show (3:C(Ω,ℝ)) = 1+1+1 by ring]
    simp only [ContinuousMap.add_apply,ContinuousMap.one_apply]
    norm_num
  have h₂ (s : Ω) : (2:C(Ω,ℝ)) s = (2:ℝ) := by
    rw [show (2:C(Ω,ℝ)) = 1+1 by ring]
    simp only [ContinuousMap.add_apply,ContinuousMap.one_apply]
    norm_num
  ext s <;> simp [h₃,h₂,scaledSource,scaledField,shapeJ,sourceA,sourceB,shapeQuadratic,
    neg_mul,Real.exp_neg] <;> field_simp
  ring

end Product

theorem scaled_mild (h : BiasHeat P c ζ ν T k μ η)
    (hs : SubstrateMild m (fun r v => P r v) M x y δ T ψ a b c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun r => shapeHeat P x y (t-r) (scaledSource δ x a b c r)) volume 0 t ∧
    scaledField x a b t - (ψ,0) =
      ∫ r in (0:ℝ)..t, shapeHeat P x y (t-r) (scaledSource δ x a b c r) := by
  have hF : ContinuousOn (scaledSource δ x a b c) (Icc 0 T) := by
    have ha := hs.contA
    have hb := hs.contB
    have hc := h.cont
    unfold scaledSource sourceA sourceB
    fun_prop
  let W := fun r => shapeHeat P x y (t-r) (scaledSource δ x a b c r)
  have hi : IntervalIntegrable W volume 0 t :=
    ((shapeHeat_cont h hx hy).comp_continuousOn
      ((continuousOn_const.sub continuousOn_id).prodMk
        (hF.mono (Icc_subset_Icc le_rfl ht.2)))).intervalIntegrable_of_Icc ht.1
  have he (r : ℝ) (hr : r ∈ uIcc 0 t) :
      W r = exp (x*t) • (P (x*(t-r)) (c r * sourceA δ (a r) (b r)),
        P (y*(t-r)) (c r * sourceB δ (a r) (b r))) := by
    rw [uIcc_of_le ht.1] at hr
    unfold W scaledSource
    rw [map_smul,shapeHeat_pos (sub_nonneg.mpr hr.2),smul_smul,
      ← Real.exp_add,show x*r+x*(t-r) = x*t by ring]
  refine ⟨hi,Prod.ext ?_ ?_⟩
  · have hz := (ContinuousLinearMap.fst ℝ C(Ω,ℝ) C(Ω,ℝ)).intervalIntegral_comp_comm hi
    change exp (x*t) • a t - ψ = (∫ r in (0:ℝ)..t, W r).1
    change (∫ r in (0:ℝ)..t, (W r).1) = _ at hz
    rw [show (∫ r in (0:ℝ)..t, W r).1 = _ from hz.symm,
      show exp (x*t) • a t - ψ = exp (x*t) • (a t-freeField x ψ t) by
        rw [freeField, smul_sub, smul_smul, ← Real.exp_add, add_neg_cancel, exp_zero, one_smul],
      hs.first t ht,← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr (fun r hr => congrArg Prod.fst (he r hr).symm)
  · have hz := (ContinuousLinearMap.snd ℝ C(Ω,ℝ) C(Ω,ℝ)).intervalIntegral_comp_comm hi
    change exp (x*t) • b t - 0 = (∫ r in (0:ℝ)..t, W r).2
    change (∫ r in (0:ℝ)..t, (W r).2) = _ at hz
    rw [show (∫ r in (0:ℝ)..t, W r).2 = _ from hz.symm, sub_zero,hs.second t ht,
      ← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr (fun r hr => congrArg Prod.snd (he r hr).symm)

omit [MeasurableSpace Ω] [BorelSpace Ω] in
theorem flat_shape_mild {p q : ℝ → ℝ}
    (hν : 0 < ν) (hT : 0 < T) (h : BiasHeat P c ζ ν T k μ η)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (heig : ∀ s ≥ 0, P s ψ = exp (-s) • ψ)
    (hp : Adjoint (flat ν T) p q (y-x)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let F₀ := fun r => shapeJ (flat ν T r • (1:C(Ω,ℝ))) (shapeBase ψ p q r)
    IntervalIntegrable (fun r => shapeHeat P x y (t-r) (F₀ r)) volume 0 t ∧
    shapeBase ψ p q t - (ψ,0) = ∫ r in (0:ℝ)..t, shapeHeat P x y (t-r) (F₀ r) := by
  intro F₀
  have hc : ContinuousOn F₀ (Icc 0 t) := by
    have h₁ : ContinuousOn p (Icc 0 t) :=
      fun _ hr => (hp.2.2.1 _ hr.1).continuousAt.continuousWithinAt
    have h₂ : ContinuousOn q (Icc 0 t) :=
      fun _ hr => (hp.2.2.2 _ hr.1).continuousAt.continuousWithinAt
    have h₃ : Continuous (flat ν T) :=
      continuous_iff_continuousAt.mpr fun r => (flat_deriv hν hT r).continuousAt
    simp only [F₀,shapeJ,LinearMap.mk₂_apply,shapeBase]
    fun_prop
  have hi : IntervalIntegrable (fun r => shapeHeat P x y (t-r) (F₀ r)) volume 0 t :=
    ((shapeHeat_cont h hx hy).comp_continuousOn
      ((continuousOn_const.sub continuousOn_id).prodMk hc)).intervalIntegrable_of_Icc
        (μ := volume) ht.1
  let B := fun r => (p r • ψ, (exp (-(y-x)*(t-r))*q r) • ψ)
  have hd (r : ℝ) (hr : r ∈ uIcc 0 t) :
      HasDerivAt B (shapeHeat P x y (t-r) (F₀ r)) r := by
    rw [uIcc_of_le ht.1] at hr
    have hs := sub_nonneg.mpr hr.2
    have hf : F₀ r = ((-flat ν T r*(p r+q r)) • ψ,
        (flat ν T r*(p r-3*q r)) • ψ) := by
      ext z <;> simp [F₀,shapeJ,shapeBase] <;> ring
    rw [shapeHeat_pos hs, hf]
    simp only [map_smul, heig _ (mul_nonneg hx hs), heig _ (mul_nonneg hy hs),
      Prod.smul_mk,smul_smul]
    have h₁ := hp.2.2.1 r hr.1
    have h₂ := hp.2.2.2 r hr.1
    have h₃ := (((hasDerivAt_id' r).const_sub t).const_mul (-(y-x))).exp
    convert (h₁.smul_const ψ).prodMk ((h₃.mul h₂).smul_const ψ) using 1
    apply Prod.ext
    · simp only [mul_left_comm (exp (x*(t-r))) _ (exp (-(x*(t-r)))),
        ← Real.exp_add, add_neg_cancel, exp_zero, mul_one]
    · simp only [mul_left_comm (exp (x*(t-r))) _ (exp (-(y*(t-r)))),
        ← Real.exp_add,show x*(t-r)+ -(y*(t-r)) = -(y-x)*(t-r) by ring]
      congr 1
      ring
  refine ⟨hi,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [B,shapeBase,hp.1,hp.2.1]

/-- Assemble all mild and tested identities for a slow biased run. Smoothing
and a spectral gap are not needed in this step. It uses the actual continuous
trace supplied by BiasHeat, not the zero placeholder in HeatData. -/
theorem shapeRun_of_heat {L : ℝ}
    (hν : 0 < ν) (hT : 0 < T) (hx : 0 ≤ x) (hy : x ≤ y)
    (h : BiasHeat P c ζ ν T k μ η)
    (hs : SubstrateMild m (fun r v => P r v) M x y δ T ψ a b c)
    (heig : ∀ s ≥ 0, P s ψ = exp (-s) • ψ)
    (htest : ∀ s ≥ 0, ∀ v, moment m ψ (P s v) = exp (-s)*moment m ψ v)
    (hL : |δ| * (3*(1+‖ψ‖)^2) ≤ L) :
    Nonempty (ShapeRun m ψ ζ ν x (y-x) μ k T η L (exp (x*T)*moment m ψ (a T))) := by
  have hd := sub_nonneg.mpr hy
  have hy' := hx.trans hy
  have hflat : Continuous (flat ν T) := continuous_iff_continuousAt.mpr fun t =>
    (flat_deriv hν hT t).continuousAt
  have hpos (t) : flat ν T t ∈ Icc (0:ℝ) 1 := by
    have hden := flat_denom hν hT
    unfold flat
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  obtain ⟨p,q,hp⟩ := actual_adjoint_exists hd hflat hpos
  obtain ⟨Y,G,hY,hG,hlin,hsrc,ha,hb⟩ := linear_shape_exists h hν hT hx hy' htest hp
  let F₀ := fun r => shapeJ (flat ν T r • (1:C(Ω,ℝ))) (shapeBase ψ p q r)
  let V := scaledField x a b
  have h₁ : ContinuousOn p (Icc 0 T) :=
    fun _ hr => (hp.2.2.1 _ hr.1).continuousAt.continuousWithinAt
  have h₂ : ContinuousOn q (Icc 0 T) :=
    fun _ hr => (hp.2.2.2 _ hr.1).continuousAt.continuousWithinAt
  have hbase {t : ℝ} (ht : t ∈ Icc 0 T) := flat_shape_mild hν hT h hx hy' heig hp ht
  have hfull {t : ℝ} (ht : t ∈ Icc 0 T) := scaled_mild h hs hx hy' ht
  refine ⟨⟨P,c,h,shapeHeat P x y,V,Y,fun r => shapeQuadratic δ (c r) (V r),
    scaledSource δ x a b c,F₀,G,p,q,hp,?_,?_,fun _ _ => scaledSource_eq _,
    fun _ _ => rfl,hsrc,fun t _ => ha t,fun t _ => hb t,?_⟩⟩
  · refine ⟨shapeHeat_bound h hx hy',⟨?_,?_,hY.continuousOn⟩,?_,?_,fun t _ => hlin t⟩
    · exact (show ContinuousOn (fun t => exp (x*t)) (Icc 0 T) by fun_prop).smul
        (hs.contA.prodMk hs.contB)
    · exact (h₁.smul continuousOn_const).prodMk (h₂.smul continuousOn_const)
    · intro t ht
      refine ⟨?_, ((shapeHeat_cont h hx hy').comp
        ((continuous_const.sub continuous_id).prodMk hG)).intervalIntegrable _ _⟩
      simp only [map_sub]
      exact ((hfull ht).1).sub ((hbase ht).1)
    · intro t ht
      simp only [map_sub]
      rw [intervalIntegral.integral_sub (hfull ht).1 (hbase ht).1,
        ← (hfull ht).2, ← (hbase ht).2]
      simp [V]
  · intro t ht hnear
    have hbound : ‖shapeBase ψ p q t‖ ≤ ‖ψ‖ := by
      obtain ⟨hp',hq'⟩ := row_unit hd (fun r _ => (hpos r).1) hp ht.1
      simp only [shapeBase,Prod.norm_def,norm_smul,Real.norm_eq_abs]
      exact max_le (mul_le_of_le_one_left (norm_nonneg _) hp')
        (mul_le_of_le_one_left (norm_nonneg _) hq')
    apply shapeQuadratic_bound _ _ hL
    simpa using (norm_add_le (V t-shapeBase ψ p q t) (shapeBase ψ p q t)).trans
      (add_le_add hnear hbound)
  · simp [V,scaledField]

/-- On a connected domain a continuous, normalized mean-zero first mode has
nonconstant square. This step does not require smoothing estimates. -/
theorem first_square_ne [PreconnectedSpace Ω] (hψ : moment m 1 ψ = 0) : ψ*ψ ≠ 1 := by
  intro he
  have hs (w : Ω) : ψ w * ψ w = 1 := by
    simpa using congrArg (fun f : C(Ω,ℝ) => f w) he
  have ha : ∃ w, ψ w ≤ 0 := by
    by_contra! h
    have h₁ : ψ = 1 := by
      ext w
      change ψ w = 1
      nlinarith [hs w,h w]
    rw [h₁,moment_one] at hψ
    norm_num at hψ
  have hb : ∃ w, 0 ≤ ψ w := by
    by_contra! h
    have h₁ : ψ = -1 := by
      ext w
      change ψ w = -1
      nlinarith [hs w,h w]
    rw [h₁,map_neg,moment_one] at hψ
    norm_num at hψ
  obtain ⟨w,hw⟩ := intermediate_value_univ₂ ψ.continuous
    (continuous_const (y := (0:ℝ))) ha.choose_spec hb.choose_spec
  have h := hs w
  rw [hw] at h
  norm_num at h

/-- The completeness hypothesis is injectivity of the mean and all nonconstant
spectral coefficients on continuous functions. For a complete L² basis this
uses full support to upgrade almost everywhere equality to equality. -/
theorem slow_witness [PreconnectedSpace Ω] {ι : Type*} (basis : ι → C(Ω,ℝ)) (ev : ι → ℝ)
    (hψ : moment m 1 ψ = 0) (hn : moment m ψ ψ = 1)
    (hmean : ∀ i, moment m 1 (basis i) = 0) (hev : ∀ i, 0 < ev i)
    (heig : ∀ i, ∀ s ≥ 0, P s (basis i) = exp (-(ev i)*s) • basis i)
    (hcomplete : ∀ f, moment m 1 f = 0 → (∀ i, moment m (basis i) f = 0) → f = 0) :
    ∃ (ζ : C(Ω,ℝ)) (r : ℝ), 0 < r ∧ moment m 1 ζ = 0 ∧
      (∀ s ≥ 0, P s ζ = exp (-r*s) • ζ) ∧ 0 < moment m ψ (ζ*ψ) := by
  have hne : ∃ i, moment m ψ (basis i * ψ) ≠ 0 := by
    by_contra! h
    apply first_square_ne hψ
    apply sub_eq_zero.mp
    apply hcomplete
    · rw [map_sub,moment_one]
      have h₁ : moment m 1 (ψ*ψ) = moment m ψ ψ := by simp [moment]
      rw [h₁,hn,sub_self]
    · intro i
      have h₁ : moment m (basis i) (ψ*ψ) = moment m ψ (basis i * ψ) := by
        simp only [moment,LinearMap.coe_mk,AddHom.coe_mk,ContinuousMap.mul_apply]
        apply integral_congr_ae
        exact Eventually.of_forall fun w => by ring
      have h₂ : moment m (basis i) 1 = moment m 1 (basis i) := by simp [moment]
      rw [map_sub,h₁,h₂,hmean,h,sub_self]
  obtain ⟨i,hi⟩ := hne
  rcases hi.lt_or_gt with h | h
  · refine ⟨-basis i, ev i, hev i, by rw [map_neg,hmean,neg_zero], ?_, ?_⟩
    · intro s hs
      rw [map_neg,heig i s hs,smul_neg]
    · rw [neg_mul,map_neg]
      exact neg_pos.mpr h
  · exact ⟨basis i,ev i,hev i,hmean i,heig i,h⟩

theorem biased_admissible {ε : ℝ} (hζ : moment m 1 ζ = 0)
    (hb : |η| * ‖ζ‖ ≤ 1) (he : 0 < ε) (he' : ε ≤ 1/2) :
    moment m 1 (1 + η • ζ) = 1 ∧
      ∀ w, 0 ≤ (1 + η • ζ : C(Ω,ℝ)) w ∧ (1 + η • ζ : C(Ω,ℝ)) w ≤ ε⁻¹ := by
  refine ⟨by simp [moment_one,hζ],fun w => ?_⟩
  have h : |η*ζ w| ≤ 1 := by
    rw [abs_mul,← Real.norm_eq_abs (ζ w)]
    exact (mul_le_mul_of_nonneg_left (ζ.norm_coe_le_norm w) (abs_nonneg _)).trans hb
  have hε : 2 ≤ ε⁻¹ := by
    rw [← one_div,le_div_iff₀ he]
    linarith
  simp only [ContinuousMap.add_apply,ContinuousMap.one_apply,ContinuousMap.smul_apply,smul_eq_mul]
  constructor <;> linarith [abs_le.mp h]

/-- End-to-end slow obstruction from spectral data and biased mild runs.
The contrast may vary between runs. To work at fixed contrast, use a set of
observations containing only that contrast and its corresponding solutions. -/
theorem slow_obstruction_from_heat [PreconnectedSpace Ω] {ι D : Type*}
    {time rate : ℕ → ℝ} {S : ℕ → Set D} {U : ℕ → D → ℝ} {δ₀ : ℝ}
    (hν : 0 < ν) (hx : 0 < x) (hy : x ≤ y) (hslow : x < ν)
    (ht : ∀ n, 0 < time n) (hT : Tendsto time atTop atTop) (hk : ∀ n, 0 ≤ rate n)
    (hψ : moment m 1 ψ = 0) (hn : moment m ψ ψ = 1)
    (hfirst : ∀ s ≥ 0, P s ψ = exp (-s) • ψ)
    (htest : ∀ s ≥ 0, ∀ v, moment m ψ (P s v) = exp (-s)*moment m ψ v)
    (basis : ι → C(Ω,ℝ)) (ev : ι → ℝ)
    (hmean : ∀ i, moment m 1 (basis i) = 0) (hev : ∀ i, 0 < ev i)
    (heig : ∀ i, ∀ s ≥ 0, P s (basis i) = exp (-(ev i)*s) • basis i)
    (hcomplete : ∀ f, moment m 1 f = 0 → (∀ i, moment m (basis i) f = 0) → f = 0)
    (hrun : ∀ᶠ n in atTop, ∀ (ζ : C(Ω,ℝ)) (r η : ℝ), 0 < r →
      (∀ s ≥ 0, P s ζ = exp (-r*s) • ζ) →
      moment m 1 (1+η • ζ) = 1 →
      (∀ w, 0 ≤ (1+η • ζ : C(Ω,ℝ)) w ∧ (1+η • ζ : C(Ω,ℝ)) w ≤ (exp (-ν*time n))⁻¹) →
      ∃ z ∈ S n, ∃ (a b c : ℝ → C(Ω,ℝ)) (δ : ℝ), |δ| ≤ δ₀ ∧
        BiasHeat P c ζ ν (time n) (rate n) r η ∧
        SubstrateMild m (fun s v => P s v) M x y δ (time n) ψ a b c ∧
        U n z = exp (x*time n)*moment m ψ (a (time n))) :
    BoundedMixingObstruction time rate S U (reference hν (sub_nonneg.mpr hy) 0).1 := by
  obtain ⟨ζ,r,hr,hζ,hmode,hβ⟩ := slow_witness basis ev hψ hn hmean hev heig hcomplete
  let B := max 1 ‖ζ‖
  let L := max 4 (max ‖ψ‖ (δ₀*(3*(1+‖ψ‖)^2)))
  have hB : 1 ≤ B := le_max_left _ _
  have hp : ‖ψ‖ ≤ L := le_max_of_le_right (le_max_left _ _)
  have hB' := zero_lt_one.trans_le hB
  apply slow_obstruction hν (sub_nonneg.mpr hy) hr.le hβ ht hT hk
  apply slowControl_of_runs hν (sub_nonneg.mpr hy) hx hslow ht hT hk hr.le
    (show 4 ≤ L from le_max_left _ _) hB hp hn (le_max_right _ _)
    (by positivity : 0 < 1/B)
  intro η hη hη'
  have hbound : |η| * ‖ζ‖ ≤ 1 := by
    rw [abs_of_pos hη]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hη.le).trans ((le_div_iff₀ hB').mp hη')
  have he : Tendsto (fun n => exp (-ν*time n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (hT.const_mul_atTop hν)
  filter_upwards [hrun, he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hs he'
  have hadm := biased_admissible hζ hbound (exp_pos (-ν*time n)) he'.le
  obtain ⟨z,hz,a,b,c,δ,hδ,hb,hm,hu⟩ := hs ζ r η hr hmode hadm.1 hadm.2
  refine ⟨z,hz,?_⟩
  rw [hu]
  apply shapeRun_of_heat hν (ht n) hx.le hy hb hm hfirst htest
  exact (mul_le_mul_of_nonneg_right hδ (by positivity)).trans
    (le_max_of_le_right (le_max_right _ _))

end PlacementProofs
end
