module

public import Placement.Catalyst
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

open Real Filter MeasureTheory Set
open scoped Topology

namespace PlacementProofs

variable {a b t T ν C : ℝ} {n : ℕ}

private theorem primitive_cont {f : ℝ → ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun x => ∫ r in a..x, f r) (Icc a b) := by
  have h := intervalIntegral.continuousOn_primitive_interval'
    (hf.intervalIntegrable_of_Icc (μ := volume) hab) left_mem_uIcc
  rwa [uIcc_of_le hab] at h

private theorem primitive_deriv {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (ht : t ∈ interior (Icc a b)) :
    HasDerivAt (fun x => ∫ r in a..x, f r) (f t) t := by
  have hs := interior_subset ht
  exact intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)
    ((hf.mono interior_subset).stronglyMeasurableAtFilter isOpen_interior t ht)
    (hf.continuousAt (mem_interior_iff_mem_nhds.mp ht))

/-- Integral Gronwall with a time-dependent coefficient. This keeps the cost
proportional to the integrated peak concentration, not the elapsed time. -/
theorem gronwall_variable {f g : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hp : ∀ x ∈ Icc a b, 0 ≤ g x)
    (h : ∀ x ∈ Icc a b, f x ≤ C + ∫ r in a..x, g r * f r) :
    f b ≤ C * exp (∫ r in a..b, g r) := by
  let u := fun x => C + ∫ r in a..x, g r * f r
  let v := fun x => exp (-(∫ r in a..x, g r))
  have hd (x : ℝ) (hx : x ∈ interior (Icc a b)) :
      HasDerivAt (fun y => u y * v y) ((g x*f x)*v x + u x * (v x * (-g x))) x :=
    ((primitive_deriv (hg.mul hf) hx).const_add C).mul (primitive_deriv hg hx).neg.exp
  have hm : AntitoneOn (fun x => u x * v x) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact (continuousOn_const.add (primitive_cont hab (hg.mul hf))).mul
        (continuous_exp.comp_continuousOn (primitive_cont hab hg).neg)
    · exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x hx).deriv, show g x*f x*v x + u x*(v x*(-g x)) =
        (f x-u x)*(g x*v x) by ring]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h x (interior_subset hx)))
        (mul_nonneg (hp x (interior_subset hx)) (exp_pos _).le)
  have hj := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have ha : u a * v a = C := by simp [u, v]
  change u b * v b ≤ u a * v a at hj
  rw [ha, show v b = (exp (∫ r in a..b, g r))⁻¹ by exact exp_neg _, ← div_eq_mul_inv] at hj
  exact (h b (right_mem_Icc.mpr hab)).trans ((div_le_iff₀ (exp_pos _)).mp hj)

theorem heatCap_continuousOn (n : ℕ) (C ν T : ℝ) (hb : 0 < b) (ha : 0 < a) (t : ℝ) :
    ContinuousOn (heatCap n C ν T b) (Icc a t) := by
  have hr : ContinuousOn (fun r => (b*r)^(-(n:ℝ)/2)) (Icc a t) := by
    apply ContinuousOn.rpow_const (by fun_prop)
    exact fun r hr => Or.inl (mul_pos hb (ha.trans_le hr.1)).ne'
  refine ((continuousOn_const (c := (1:ℝ))).inf (((continuousOn_const (c := C)).mul (by fun_prop :
    ContinuousOn (fun r => exp (ν*(r-T))) (Icc a t))).mul ((continuousOn_const (c := (1:ℝ))).add hr))).congr ?_
  intro r hr
  simp only [heatCap, ite_eq_left (ha.trans_le hr.1)]
  rfl


variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {z q : ℝ → X} {P : ℝ → X → X} {M : ℝ}

/-- For the normalized fluctuation z=χ/E, q is ν Q(c²)/E.
P is the heat propagator restricted to the mean-zero subspace. -/
theorem mild_decay (hat : a ≤ t) (hb : 0 < b) (hM : 0 ≤ M)
    (hz : ContinuousOn z (Icc a t))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a t)) (hp : ∀ r ∈ Icc a t, 0 ≤ g r)
    (hP : ∀ s, 0 ≤ s → ∀ v, ‖P s v‖ ≤ M * exp (-s) * ‖v‖)
    (hq : ∀ r ∈ Icc a t, ‖q r‖ ≤ g r * ‖z r‖)
    (hmild : ∀ x ∈ Icc a t, z x = P (b*(x-a)) (z a) - ∫ r in a..x, P (b*(x-r)) (q r)) :
    exp (b*t) * ‖z t‖ ≤ M * (exp (b*a) * ‖z a‖) * exp (M * ∫ r in a..t, g r) := by
  let f := fun r => exp (b*r) * ‖z r‖
  have hf : ContinuousOn f (Icc a t) :=
    (by fun_prop : ContinuousOn (fun r => exp (b*r)) (Icc a t)).mul hz.norm
  rw [← intervalIntegral.integral_const_mul]
  refine gronwall_variable hat hf (continuousOn_const.mul hg)
    (fun r hr => mul_nonneg hM (hp r hr)) ?_
  intro x hx
  have hd (r : ℝ) (hr : r ≤ x) (v : X) :
      ‖P (b*(x-r)) v‖ ≤ exp (-(b*x)) * (M * (exp (b*r) * ‖v‖)) := by
    apply (hP _ (mul_nonneg hb.le (sub_nonneg.mpr hr)) v).trans_eq
    rw [show -(b*(x-r)) = -(b*x) + b*r by ring, exp_add]
    ring
  have hi : ‖∫ r in a..x, P (b*(x-r)) (q r)‖ ≤
      ∫ r in a..x, exp (-(b*x)) * (M*g r*f r) := by
    apply intervalIntegral.norm_integral_le_of_norm_le hx.1
    · filter_upwards with r hr
      apply (hd r hr.2 _).trans
      have hr' : r ∈ Icc a t := ⟨hr.1.le, hr.2.trans hx.2⟩
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      rw [show M*g r*f r = M*(exp (b*r)*(g r*‖z r‖)) by unfold f; ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hq r hr') (exp_pos _).le) hM
    · exact ((continuousOn_const.mul ((continuousOn_const.mul hg).mul hf)).mono
        (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1
  rw [intervalIntegral.integral_const_mul] at hi
  have hu := (norm_sub_le _ _).trans (add_le_add (hd a hx.1 (z a)) hi)
  rw [← hmild x hx, ← mul_add, exp_neg, ← div_eq_inv_mul] at hu
  exact (mul_comm _ _).le.trans ((le_div_iff₀ (exp_pos _)).mp hu)


/-- Uniform prefactor using an upper bound B on integrated concentration. -/
noncomputable def fluctuationCost (C ν M B : ℝ) : ℝ :=
  2 * exp 1 + M * (exp 1 * (4*C)) * exp (M * (4*ν*B))

theorem heatCap_dominates (n : ℕ) (hC : 1 ≤ C) (hν : 0 ≤ ν) (hb : 0 < b)
    (ht : t ≤ T) : exp (ν*(t-T)) ≤ heatCap n C ν T b t := by
  have he := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hν (sub_nonpos.mpr ht))
  unfold heatCap
  split
  · refine le_min he ((le_mul_of_one_le_left (exp_pos _).le hC).trans ?_)
    exact le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hC) (exp_pos _).le)
      (le_add_of_nonneg_right (by positivity))
  · exact he

/-- From the mean-zero mild formula starting at one mixing time. The norm on X
is the spatial sup norm. The function L measures the spatial L¹ norm of χ.
The envelope assumptions come from comparison and mass preservation. -/
theorem fluctuation_bounds {B : ℝ} {L : ℝ → ℝ}
    (hC : 1 ≤ C) (hν : 0 < ν) (hb : 0 < b) (hM : 0 ≤ M)
    (hB : (∫ r in (0:ℝ)..T, heatCap n C ν T b r) ≤ B)
    (hz : ContinuousOn z (Icc (1/b) T))
    (hP : ∀ s, 0 ≤ s → ∀ v, ‖P s v‖ ≤ M * exp (-s) * ‖v‖)
    (hq : ∀ r ∈ Icc (1/b) T, ‖q r‖ ≤ 4*ν * heatCap n C ν T b r * ‖z r‖)
    (hmild : ∀ x ∈ Icc (1/b) T,
      z x = P (b*(x-1/b)) (z (1/b)) - ∫ r in (1/b)..x, P (b*(x-r)) (q r))
    (hs : ∀ r ∈ Icc 0 T, exp (ν*(r-T)) * ‖z r‖ ≤ 2 * heatCap n C ν T b r)
    (hL : ∀ r ∈ Icc 0 T, L r ≤ 2 * exp (ν*(r-T)) ∧ L r ≤ exp (ν*(r-T)) * ‖z r‖)
    (ht : t ∈ Icc 0 T) :
    exp (ν*(t-T)) * ‖z t‖ ≤ fluctuationCost C ν M B * heatDecay n C ν T b t ∧
    L t ≤ fluctuationCost C ν M B * (exp (ν*(t-T))*exp (-(b*t))) := by
  have hc := zero_le_one.trans hC
  have hg (r : ℝ) := (heatCap_range n hc ν T hb.le r).1
  have ha : 0 < 1/b := by positivity
  have hcst : 0 ≤ fluctuationCost C ν M B := by unfold fluctuationCost; positivity
  rcases le_total t (1/b) with he | he
  · have aux (d : ℝ) (hd : 0 ≤ d) :
        2*d ≤ fluctuationCost C ν M B * (d*exp (-(b*t))) := by
      rw [exp_neg, ← div_eq_mul_inv, ← mul_div_assoc, le_div_iff₀ (exp_pos _)]
      rw [mul_right_comm]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_add_of_nonneg_right (by positivity))) hd
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
        rw [mul_comm]; exact (le_div_iff₀ hb).mp he)) (by norm_num)
    exact ⟨(hs t ht).trans (aux _ (hg t)), ((hL t ht).1).trans (aux _ (exp_pos _).le)⟩
  have hstart : ‖z (1/b)‖ ≤ 4*C := by
    have h := hs (1/b) ⟨ha.le, he.trans ht.2⟩
    rw [heatCap, ite_eq_left ha, mul_one_div_cancel hb.ne', Real.one_rpow] at h
    apply (mul_le_mul_iff_right₀ (exp_pos (ν*(1/b-T)))).mp
    exact h.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans_eq
      (by ring))
  have hi : (∫ r in (1/b)..t, heatCap n C ν T b r) ≤ B :=
    (intervalIntegral.integral_mono_interval ha.le he ht.2 (Eventually.of_forall hg)
      (heatCap_integrable n hc ν T hb.le 0 T)).trans hB
  have hsub := Icc_subset_Icc (le_refl (1/b)) ht.2
  have hu := mild_decay he hb hM (hz.mono hsub)
    ((continuousOn_const (c := 4*ν)).mul (heatCap_continuousOn n C ν T hb ha t))
    (fun r _ => mul_nonneg (by positivity) (hg r)) hP
    (fun r hr => hq r (hsub hr)) (fun x hx => hmild x (hsub hx))
  simp only [Pi.mul_apply] at hu
  rw [intervalIntegral.integral_const_mul, mul_one_div_cancel hb.ne'] at hu
  have hv : ‖z t‖ ≤ fluctuationCost C ν M B * exp (-(b*t)) := by
    rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
    unfold fluctuationCost
    refine hu.trans (le_add_of_nonneg_of_le (by positivity) ?_)
    gcongr
  have hu' := mul_le_mul_of_nonneg_left hv (exp_pos (ν*(t-T))).le
  rw [mul_left_comm] at hu'
  refine ⟨hu'.trans ?_, ((hL t ht).2).trans hu'⟩
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (heatCap_dominates n hC hν.le hb ht.2) (exp_pos _).le) hcst


/-- A spatially constant mean m is in the kernel of Q, as is its square.
Subtracting that square before estimating ensures one factor is a fluctuation. -/
theorem quadratic_fluctuation {A : Type*} [NormedCommRing A] [NormedSpace ℝ A]
    (Q : A →ₗ[ℝ] A) (hQ : ∀ v, ‖Q v‖ ≤ 2 * ‖v‖)
    {c m : A} (hm : Q (m^2) = 0) {Γ E : ℝ} (hν : 0 ≤ ν) (hE : 0 < E)
    (hc : ‖c‖ ≤ Γ) (hm' : ‖m‖ ≤ Γ) :
    ‖(ν/E) • Q (c^2)‖ ≤ 4*ν*Γ * ‖(1/E) • (c-m)‖ := by
  have e : Q (c^2) = Q ((c-m)*(c+m)) := by
    rw [show (c-m)*(c+m) = c^2-m^2 by ring, map_sub, hm, sub_zero]
  have h : ‖Q (c^2)‖ ≤ 2 * (‖c-m‖ * (Γ+Γ)) := by
    rw [e]
    refine (hQ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hc hm')) (norm_nonneg _))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ν/E),
    Real.norm_of_nonneg (by positivity : 0 ≤ 1/E)]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ν/E)).trans_eq (by ring)

/-- Compare the peak against Γ using the physical cap and a unit-mass
Neumann heat estimate, with no boundedness requirement on the seed uniform in T. -/
theorem peak_le_heatCap {peak H : ℝ} (ht : 0 < t) (hcap : peak ≤ 1)
    (hcomparison : peak ≤ exp (ν*(t-T))*H)
    (hheat : H ≤ C * (1 + (b*t)^(-(n:ℝ)/2))) :
    peak ≤ heatCap n C ν T b t := by
  rw [heatCap, ite_eq_left ht]
  refine le_min hcap (hcomparison.trans ?_)
  exact (mul_le_mul_of_nonneg_left hheat (exp_pos _).le).trans_eq (by ring)


/-- The two norm estimates of Lemma 3. In the spatial application A is the
algebra of bounded functions, m is the constant mean field, L the probability
L¹ norm, and P the Neumann semigroup composed with Q. Only the comparison,
mass, heat and mild-solution inputs are required from the spatial model.
The two scalar restrictions at the end hold eventually by heatRemainder_zero
and divergent cumulative mixing. -/
theorem catalyst_fluctuation {A : Type*} [NormedCommRing A] [NormedSpace ℝ A]
    (Q : A →ₗ[ℝ] A) (P : ℝ → A → A) (L : A → ℝ) (c m : ℝ → A) (H : ℝ → ℝ)
    (hn : 0 < n) (hC : 1 ≤ C) (hν : 0 < ν) (hb : 0 < b) (hM : 0 ≤ M)
    (hQ : ∀ v, ‖Q v‖ ≤ 2 * ‖v‖)
    (hP : ∀ s, 0 ≤ s → ∀ v, ‖P s v‖ ≤ M * exp (-s) * ‖v‖)
    (hL : ∀ v, L v ≤ ‖v‖) (hsub : ∀ u v, L (u-v) ≤ L u + L v)
    (hcap : ∀ r ∈ Icc 0 T, ‖c r‖ ≤ 1)
    (hcmp : ∀ r ∈ Ioc 0 T, ‖c r‖ ≤ exp (ν*(r-T)) * H r)
    (hheat : ∀ r ∈ Ioc 0 T, H r ≤ C * (1 + (b*r)^(-(n:ℝ)/2)))
    (hmass : ∀ r ∈ Icc 0 T, L (c r) ≤ exp (ν*(r-T)) ∧ ‖m r‖ ≤ exp (ν*(r-T)))
    (hmean : ∀ r ∈ Icc 0 T, Q ((m r)^2) = 0)
    (hz : ContinuousOn (fun r => (1/exp (ν*(r-T))) • (c r-m r)) (Icc (1/b) T))
    (hmild : ∀ x ∈ Icc (1/b) T, (1/exp (ν*(x-T))) • (c x-m x) =
      P (b*(x-1/b)) ((1/exp (ν*(1/b-T))) • (c (1/b)-m (1/b))) -
        ∫ r in (1/b)..x, P (b*(x-r)) ((ν/exp (ν*(r-T))) • Q ((c r)^2)))
    (hξ : 1 ≤ b*T) (hrem : heatRemainder n C ν T ≤ 1) (ht : t ∈ Icc 0 T) :
    let K := fluctuationCost C ν M (1 + C * (1 + (1/2 : ℝ)^(-(n:ℝ)/2)) * (1/ν))
    ‖c t - m t‖ ≤ K * heatDecay n C ν T b t ∧
    L (c t - m t) ≤ K * (exp (ν*(t-T))*exp (-(b*t))) := by
  have hT : 0 < T := pos_of_mul_pos_right (zero_lt_one.trans_le hξ) hb.le
  have hB := heatExposure_le hn (zero_le_one.trans hC) hν hT hb hξ hT.le
  simp only [heatExposure, sub_self, mul_zero, exp_zero] at hB
  have hc (r : ℝ) (hr : r ∈ Icc 0 T) : ‖c r‖ ≤ heatCap n C ν T b r := by
    by_cases h : 0 < r
    · exact peak_le_heatCap h (hcap r hr) (hcmp r ⟨h,hr.2⟩) (hheat r ⟨h,hr.2⟩)
    · simpa [heatCap, h] using hcap r hr
  have hm (r : ℝ) (hr : r ∈ Icc 0 T) : ‖m r‖ ≤ heatCap n C ν T b r :=
    (hmass r hr).2.trans (heatCap_dominates n hC hν.le hb hr.2)
  have he (r : ℝ) : exp (ν*(r-T)) * ‖(1/exp (ν*(r-T))) • (c r-m r)‖ = ‖c r-m r‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1/exp (ν*(r-T))),
      ← mul_assoc, mul_one_div_cancel (exp_pos _).ne', one_mul]
  let q' := fun r => (ν/exp (ν*(r-T))) • Q ((c r)^2)
  have hq (r : ℝ) (hr : r ∈ Icc (1/b) T) :
      ‖q' r‖ ≤ 4*ν * heatCap n C ν T b r * ‖(1/exp (ν*(r-T))) • (c r-m r)‖ := by
    have hr' : r ∈ Icc 0 T := ⟨(by positivity : 0 ≤ 1/b).trans hr.1, hr.2⟩
    exact quadratic_fluctuation Q hQ (hmean r hr') hν.le (exp_pos _) (hc r hr') (hm r hr')
  have hu := fluctuation_bounds (L := fun r => L (c r-m r)) hC hν hb hM
    (hB.trans (add_le_add hrem le_rfl)) hz hP hq hmild
    (fun r hr => by
      rw [he, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hc r hr) (hm r hr)))
    (fun r hr => by
      rw [he, two_mul]
      exact ⟨(hsub _ _).trans (add_le_add (hmass r hr).1 ((hL _).trans (hmass r hr).2)), hL _⟩)
    ht
  rw [he] at hu
  exact hu

end PlacementProofs








