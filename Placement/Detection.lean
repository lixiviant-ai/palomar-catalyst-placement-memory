module

public import Placement.Sharp
public import Placement.Extrema

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace PlacementProofs
namespace Family

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : System Ω} (b : Family V) {k l : ℝ} {w : ℕ → Initial Ω}

/-- Absolute cosine-weighted coefficient in concentration units C*. -/
def absoluteReading (i : ℕ) (w : Initial Ω) :=
  w.2 * moment V.μ V.ψ ((b.fields i w).a (b.T i))

theorem absoluteReading_eq (i : ℕ) (w : Initial Ω) :
    b.absoluteReading i w = w.2 * exp (-(V.x*b.T i)) * b.output i w := by
  unfold absoluteReading output reading
  rw [Real.exp_neg]
  field_simp

/-- For fixed catalyst rate, growth of the normalized reading has a finite
positive coefficient when the placement overlap has nonzero limit. -/
theorem normalized_growth (hk : ∀ i, b.k i = k) (hfast : V.ν+k < V.x)
    (hw : ∀ᶠ i in atTop, w i ∈ b.seeds i)
    (hf : Tendsto (fun i => overlap V (w i)) atTop (𝓝 l)) :
    Tendsto (fun i => b.output i (w i) * exp (-((V.x-V.ν-k)*b.T i))) atTop
      (𝓝 (coefficient V k*l^2/(V.x-V.ν+k))) := by
  have hkp : 0 < k := (b.rate 0).trans_eq (hk 0)
  have hd : V.ν ≤ V.x := by linarith
  have hp : 0 < V.x-V.ν+k := by linarith
  have hm : Mixing b.T b.k := (b.grows.const_mul_atTop hkp).congr fun i => by rw [hk]
  have he : Tendsto (fun i => exp (-((V.x-V.ν-k)*b.T i))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (b.grows.const_mul_atTop (by linarith : 0 < V.x-V.ν-k))
  have hc : Tendsto (fun i => exp (-((V.x-V.ν+k)*b.T i))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (b.grows.const_mul_atTop hp)
  have hr : Tendsto (fun i => b.signalScale i*exp (-((V.x-V.ν-k)*b.T i))) atTop
      (𝓝 (1/(V.x-V.ν+k))) := by
    have h := (hc.const_sub 1).div_const (V.x-V.ν+k)
    rw [sub_zero] at h
    refine h.congr fun i => ?_
    unfold signalScale returnScale
    rw [hk,← sub_mul,Real.exp_neg ((V.x-V.ν-k)*b.T i)]
    field_simp
  have hres : Tendsto (fun i => (b.output i (w i)-Series.baseline V-
      coefficient V k*overlap V (w i)^2*b.signalScale i)/(1+b.signalScale i))
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hw,b.uniform_expansion hm (ε/2) (by positivity)] with i hi hu
    have h := (hu _ hi).2 (sub_nonneg.mpr hd) (by rw [hk]; linarith [V.growth])
    rw [sub_add_cancel, hk i] at h
    have hpos := add_pos zero_lt_one (returnScale_pos (sub_nonneg.mpr hd) (b.time i) (b.rate i))
    unfold coefficient signalScale
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hpos,div_lt_iff₀ hpos,hk i]
    rw [hk i] at hpos
    exact h.trans_lt (mul_lt_mul_of_pos_right (by linarith) hpos)
  have h := ((hres.mul (he.add hr)).add (he.const_mul (Series.baseline V))).add
    (((hf.pow 2).const_mul (coefficient V k)).mul hr)
  rw [zero_mul,mul_zero,zero_add,zero_add,mul_one_div] at h
  refine h.congr fun i => ?_
  have hpos : 0 < b.signalScale i :=
    returnScale_pos (sub_nonneg.mpr hd) (b.time i) (b.rate i)
  field_simp
  ring

private theorem seed_power (hν : 0 < V.ν) (T k : ℝ) :
    exp (-(V.ν*T)) ^ (1+k/V.ν) = exp (-((V.ν+k)*T)) := by
  rw [Real.rpow_def_of_pos (exp_pos _), Real.log_exp]
  congr 1
  field_simp

/-- Ratio form of the asymptotic equivalent, valid even for varying positive
contrasts tending to zero. The coefficient uses the actual trial overlap. -/
theorem absolute_equivalent (hk : ∀ i, b.k i = k) (hfast : V.ν+k < V.x)
    (hw : ∀ᶠ i in atTop, w i ∈ b.seeds i)
    (hf : Tendsto (fun i => overlap V (w i)) atTop (𝓝 l)) (hl : l ≠ 0) :
    Tendsto (fun i => b.absoluteReading i (w i) /
      ((w i).2 * coefficient V k * overlap V (w i)^2 / (V.x-V.ν+k) *
        (exp (-(V.ν*b.T i)) ^ (1+k/V.ν)))) atTop (𝓝 1) := by
  have hkp : 0 < k := (b.rate 0).trans_eq (hk 0)
  have hK : 0 < coefficient V k := forwardKernel_pos _ V.growth _ (by linarith [V.growth])
  have hp : 0 < V.x-V.ν+k := by linarith
  have hn : coefficient V k*l^2/(V.x-V.ν+k) ≠ 0 := by positivity
  have h := (b.normalized_growth hk hfast hw hf).div
    (((hf.pow 2).const_mul (coefficient V k)).div_const (V.x-V.ν+k)) hn
  rw [div_self hn] at h
  refine h.congr' ?_
  filter_upwards [hw,hf.eventually_ne hl] with i hi hi'
  have hδ := hi.2.1
  simp only [Pi.div_apply]
  rw [absoluteReading_eq,seed_power V.growth,show -((V.x-V.ν-k)*b.T i) =
      -(V.x*b.T i) - -((V.ν+k)*b.T i) by ring,Real.exp_sub]
  field_simp

theorem absolute_vanishes (hk : ∀ i, b.k i = k) (hfast : V.ν+k < V.x)
    (hw : ∀ᶠ i in atTop, w i ∈ b.seeds i)
    (hf : Tendsto (fun i => overlap V (w i)) atTop (𝓝 l)) :
    Tendsto (fun i => b.absoluteReading i (w i)) atTop (𝓝 0) := by
  have hkp : 0 < k := (b.rate 0).trans_eq (hk 0)
  have he : Tendsto (fun i => exp (-((V.ν+k)*b.T i))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (b.grows.const_mul_atTop (add_pos V.growth hkp))
  have h := (b.normalized_growth hk hfast hw hf).mul he
  rw [mul_zero] at h
  have hb : IsBoundedUnder (· ≤ ·) atTop ((‖·‖) ∘ (fun i => (w i).2)) := by
    refine ⟨V.δ₀,eventually_map.mpr ?_⟩
    filter_upwards [hw] with i hi
    simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_pos hi.2.1] using hi.2.2
  refine (h.zero_mul_isBoundedUnder_le hb).congr fun i => ?_
  rw [absoluteReading_eq,mul_assoc (b.output _ _),← Real.exp_add,
    show -((V.x-V.ν-k)*b.T i)+ -((V.ν+k)*b.T i) = -(V.x*b.T i) by ring]
  ring

theorem relative_diverges (hk : ∀ i, b.k i = k) (hfast : V.ν+k < V.x)
    (hw : ∀ᶠ i in atTop, w i ∈ b.seeds i)
    (hf : Tendsto (fun i => overlap V (w i)) atTop (𝓝 l)) (hl : l ≠ 0) :
    Tendsto (fun i => b.output i (w i) - Series.baseline V) atTop atTop := by
  have hkp : 0 < k := (b.rate 0).trans_eq (hk 0)
  have hK : 0 < coefficient V k := forwardKernel_pos _ V.growth _ (by linarith [V.growth])
  have hp : 0 < V.x-V.ν+k := by linarith
  have h := (b.normalized_growth hk hfast hw hf).pos_mul_atTop (by positivity)
    (Real.tendsto_exp_atTop.comp (b.grows.const_mul_atTop
      (by linarith : 0 < V.x-V.ν-k)))
  have h' : Tendsto (fun i => b.output i (w i)) atTop atTop := by
    refine h.congr fun i => ?_
    simp only [Function.comp_apply,mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  simp_rw [sub_eq_add_neg]
  exact h'.atTop_add tendsto_const_nhds

variable [PreconnectedSpace Ω] {ι : Type*}

/-- Diffusivities A,C and growth γ in common physical units. The common
positive reaction clock q cancels from the phase criterion. -/
theorem physical_boundary {A C γ q μ : ℝ} (h : b.Reflecting ι) (hq : 0 < q)
    (hx : V.x = μ*A/q) (hν : V.ν = γ/q) (hk : ∀ i, b.k i = μ*C/q) :
    Tendsto b.maximalExcess atTop (𝓝 0) ↔ μ*(A-C) < γ := by
  have hkp := (b.rate 0).trans_eq (hk 0)
  rw [show b.maximalExcess = discrepancy b.seeds b.output (Series.baseline V) from rfl,
    b.sharp h, show b.k = fun _ => μ*C/q from funext hk,
    sharpCondition_fixed hkp b.grows b.time, hx, hν]
  rw [← PlacementScale.fixed hq]
  constructor <;> intro h₁ <;> linarith

end Family

/-- Length inversion is strict. Equality does not give uniform forgetting. -/
theorem interval_threshold {A C γ L : ℝ} (hL : 0 < L) (hγ : 0 < γ) (hAC : C < A) :
    π^2/L^2*(A-C) < γ ↔ π*√((A-C)/γ) < L := by
  have h := div_pos (sub_pos.mpr hAC) hγ
  rw [PlacementScale.lengthSquared hL hγ,
    ← sq_lt_sq₀ (by positivity : 0 ≤ π*√((A-C)/γ)) hL.le,
    mul_pow, Real.sq_sqrt h.le,mul_div_assoc]

theorem no_length_restriction {A C γ μ : ℝ} (hγ : 0 < γ) (hm : 0 ≤ μ)
    (hAC : A ≤ C) : μ*(A-C) < γ :=
  (mul_nonpos_of_nonneg_of_nonpos hm (sub_nonpos.mpr hAC)).trans_lt hγ

theorem uncertainty_test {X : Type*} {D : Set X} {margin : X → ℝ} {l u : ℝ}
    (hb : ∀ x ∈ D, margin x ∈ Icc l u) :
    (u < 0 → ∀ x ∈ D, margin x < 0) ∧
    (0 ≤ l → ∀ x ∈ D, ¬ margin x < 0) :=
  ⟨fun hu x hx => (hb x hx).2.trans_lt hu, fun hl x hx => (hl.trans (hb x hx).1).not_gt⟩

/-- Closed error bars still intersect if their endpoints just touch. -/
theorem error_bars (a b σ : ℝ) :
    Disjoint (Icc (a-σ) (a+σ)) (Icc (b-σ) (b+σ)) ↔ 2*σ < |a-b| := by
  rw [Set.disjoint_left]
  constructor
  · intro hd
    by_contra! h
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    exact hd (a := (a+b)/2) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  · intro h t ht hu
    exact h.not_ge (abs_le.mpr ⟨by linarith [ht.2,hu.1],by linarith [ht.1,hu.2]⟩)

/-- Calibration example, treating the displayed gap as an input. -/
theorem rounded_detection {a b σ C : ℝ} (hc : 0 < C)
    (hg : |a-b| = 6.022*10^(-7:ℤ)*C) (hs : σ < 3.01*10^(-7:ℤ)*C) :
    Disjoint (Icc (a-σ) (a+σ)) (Icc (b-σ) (b+σ)) := by
  rw [error_bars,hg]
  norm_num at hs ⊢
  linarith

theorem illustrative_rates (D : ℝ) :
    π^2/(π*√5000)^2 * D / 0.01 = D/50 := by
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5000)]
  have hp := Real.pi_pos
  field_simp
  ring

/-- Arithmetic on the published rounded values only. No error enclosure for
the integration algorithm is inferred. -/
theorem ablation_table :
    |(0.471241246 : ℝ)-0.471241239| <
      |(0.485852930 : ℝ)-0.471241239| / 10^6 ∧
    (5.864 * 10^(-9 : ℤ) : ℝ) * 1000 < 6.998 * 10^(-5 : ℤ) := by norm_num

/-- Removing only the linear mean source leaves the explicitly scaled
quadratic contribution. This is an identity at the level of the forcing. -/
theorem ablate_mean (a ν k T t mass g m n δ : ℝ) :
    exp (a*t)*exp (ν*(t-T))*exp (-k*t)*g*(mass*m + δ*mass^2*n) -
      (exp (a*T)*mass*exp (-k*T))*exp (-(a+ν-k)*(T-t))*g*m =
    (exp (a*T)*mass*exp (-k*T))*exp (-(a+ν-k)*(T-t))*g*(δ*mass*n) := by
  have h : exp (a*t)*exp (ν*(t-T))*exp (-k*t) =
      exp (a*T)*exp (-k*T)*exp (-(a+ν-k)*(T-t)) := by
    simp only [← Real.exp_add]
    congr 1
    ring
  rw [h]
  ring

namespace Quadrature

def mode (k : ℕ) (x : ℝ) := cos ((k:ℝ)*π*x)
def mid (m j : ℕ) : ℝ := (2*(j:ℝ)+1)/(2*m)
def Exact (m : ℕ) (f : ℝ → ℝ) : Prop :=
  (∑ j ∈ Finset.range m, f (mid m j)) = m * ∫ x in (0:ℝ)..1, f x

theorem single {m k : ℕ} (hk : k < 2*m) : Exact m (mode k) := by
  by_cases h : k = 0
  · subst k
    simp [Exact,mode]
  have hm : 0 < m := by omega
  have hp : 0 < k := Nat.pos_of_ne_zero h
  let A : ℝ := (k:ℝ)*π/(2*m)
  have ha : 0 < sin A := by
    apply Real.sin_pos_of_pos_of_lt_pi (by unfold A; positivity)
    unfold A
    rw [div_lt_iff₀ (by positivity : 0 < 2*(m:ℝ)),mul_comm π]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hk) pi_pos
  have ht (j : ℕ) : 2*sin A * mode k (mid m j) =
      sin (2*((j+1:ℕ):ℝ)*A)-sin (2*(j:ℝ)*A) := by
    unfold mode mid
    let B := ((k:ℝ)*π*((2*(j:ℝ)+1)/(2*m)))
    rw [show 2*((j+1:ℕ):ℝ)*A = B+A by unfold B A; push_cast; ring,
      show 2*(j:ℝ)*A = B-A by unfold B A; ring,Real.sin_add,Real.sin_sub]
    unfold B
    ring
  have hs : (∑ j ∈ Finset.range m, mode k (mid m j)) = 0 := by
    apply mul_left_cancel₀ (show 2*sin A ≠ 0 by positivity)
    rw [Finset.mul_sum, mul_zero]
    simp_rw [ht]
    rw [Finset.sum_range_sub (fun j : ℕ => sin (2*(j:ℝ)*A)),
      show 2*(m:ℝ)*A = (k:ℝ)*π by unfold A; field_simp]
    simp
  unfold Exact
  rw [hs]
  unfold mode
  rw [intervalIntegral.integral_comp_mul_left cos (by positivity : (k:ℝ)*π ≠ 0),integral_cos]
  simp

private theorem step {m k l : ℕ} {f : ℝ → ℝ} (hf : Continuous f)
    (h₁ : Exact m (fun x => mode (k+l) x*f x))
    (h₂ : Exact m (fun x => mode (k-l+(l-k)) x*f x)) :
    Exact m (fun x => mode k x*(mode l x*f x)) := by
  let d := k-l+(l-k)
  have hi (j) : IntervalIntegrable (fun x => mode j x*f x) volume 0 1 :=
    Continuous.intervalIntegrable (by unfold mode; fun_prop) _ _
  have he (x) : mode k x*(mode l x*f x) =
      (mode (k+l) x*f x+mode d x*f x)/2 := by
    have hdiff : mode d x = cos ((k:ℝ)*π*x-(l:ℝ)*π*x) := by
      unfold mode d
      rcases le_total k l with h | h
      · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,
          ← Real.cos_neg ((k:ℝ)*π*x-(l:ℝ)*π*x)]
        congr 1
        ring
      · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]
        congr 1
        ring
    rw [hdiff]
    unfold mode
    rw [Nat.cast_add,add_mul,add_mul,Real.cos_add,Real.cos_sub]
    ring
  unfold Exact at *
  simp_rw [he]
  rw [← Finset.sum_div,Finset.sum_add_distrib,h₁,h₂,
    intervalIntegral.integral_div,intervalIntegral.integral_add (hi (k+l)) (hi d)]
  unfold d
  ring

private theorem two {m k l : ℕ} (h : k+l < 2*m) :
    Exact m (fun x => mode k x*mode l x) := by
  have h₁ := single h
  have h₂ := single (m := m) (k := k-l+(l-k)) (by omega)
  simpa using (step (m := m) (k := k) (l := l) (f := fun _ => 1)
    continuous_const (by simpa using h₁) (by simpa using h₂))

private theorem three {m k l n : ℕ} (h : k+l+n < 2*m) :
    Exact m (fun x => mode k x*(mode l x*mode n x)) :=
  step (by unfold mode; fun_prop) (two h) (two (by omega))

/-- Three factors in the cubic reaction and one test mode. -/
theorem midpoint_cubic {N i j k l : ℕ} (hi : i ≤ N) (hj : j ≤ N) (hk : k ≤ N) (hl : l ≤ N) :
    Exact (3*N+1) (fun x => mode i x*(mode j x*(mode k x*mode l x))) :=
  step (by unfold mode; fun_prop) (three (by omega)) (three (by omega))

end Quadrature

end PlacementProofs
end
