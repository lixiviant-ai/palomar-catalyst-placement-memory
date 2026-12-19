module
public import Placement.Slow
public import Placement.Spatial

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace PlacementProofs

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
variable {ν T k μ η B t : ℝ}

/-- The scalar factor in the shape derivative before heat attenuation. -/
def biasWeight (ν T : ℝ) := seedDerivative ν T 0 0

theorem biasWeight_eq (hν : 0 < ν) (hT : 0 < T) (t : ℝ) :
    biasWeight ν T t = exp (ν*(t-T)) / (1-exp (-ν*T)+exp (ν*(t-T)))^2 := by
  have h := flat_denom hν hT
  have hd : 0 < 1-exp (-ν*T)+exp (ν*(t-T)) := by positivity
  unfold biasWeight seedDerivative flat
  simp only [neg_zero,zero_mul,exp_zero,one_mul]
  generalize 1 - exp (-ν*T) = a at *
  generalize exp (ν*(t-T)) = z at *
  field_simp [h.ne',hd.ne']
  ring

theorem biasWeight_pos (hν : 0 < ν) (hT : 0 < T) (t : ℝ) : 0 < biasWeight ν T t := by
  rw [biasWeight_eq hν hT]
  have := flat_denom hν hT
  positivity

theorem biasWeight_le (hν : 0 < ν) (hT : 0 < T) (ht : 0 ≤ t) :
    biasWeight ν T t ≤ exp (ν*(t-T)) := by
  rw [biasWeight_eq hν hT]
  have h : exp (-ν*T) ≤ exp (ν*(t-T)) :=
    exp_le_exp.mpr (by nlinarith)
  exact div_le_self (exp_pos _).le (one_le_pow₀ (by linarith))

theorem seedDerivative_weight (ν T μ k t : ℝ) :
    seedDerivative ν T μ k t = biasWeight ν T t * exp (-μ*k*t) := by
  simp only [biasWeight,seedDerivative,neg_zero,zero_mul,exp_zero,one_mul]
  ring

/-- P is the full Neumann heat evolution. The last identity is the backward
heat test of the catalyst equation along c, with the diffusion terms canceled.
For continuous seeds use the actual continuous trace at zero. -/
structure BiasHeat (P : ℝ → C(Ω,ℝ) →ₗ[ℝ] C(Ω,ℝ)) (c : ℝ → C(Ω,ℝ))
    (ζ : C(Ω,ℝ)) (ν T k μ η : ℝ) : Prop where
  id : ∀ v, P 0 v = v
  one : ∀ u ≥ 0, P u 1 = 1
  positive : ∀ u ≥ 0, ∀ v : C(Ω,ℝ), (∀ x, 0 ≤ v x) → ∀ x, 0 ≤ P u v x
  eigen : ∀ u ≥ 0, P u ζ = exp (-μ*u) • ζ
  joint : ContinuousOn (fun z : ℝ × C(Ω,ℝ) => P z.1 z.2) (Ici 0 ×ˢ univ)
  trace : c 0 = exp (-ν*T) • ((1:C(Ω,ℝ)) + η • ζ)
  cont : Continuous c
  path : ∀ t ∈ Icc 0 T, ∀ r ∈ Ioo 0 t,
    HasDerivAt (fun s => P (k*(t-s)) (c s)) (ν • P (k*(t-r)) (c r - (c r)^2)) r

variable {P : ℝ → C(Ω,ℝ) →ₗ[ℝ] C(Ω,ℝ)} {c : ℝ → C(Ω,ℝ)} {ζ : C(Ω,ℝ)}

theorem BiasHeat.contraction (h : BiasHeat P c ζ ν T k μ η)
    {u : ℝ} (hu : 0 ≤ u) (v : C(Ω,ℝ)) : ‖P u v‖ ≤ ‖v‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg v)).mpr
  intro x
  have hv (y : Ω) := abs_le.mp (show |v y| ≤ ‖v‖ by
    rw [← Real.norm_eq_abs]; exact v.norm_coe_le_norm y)
  have hl := h.positive u hu (‖v‖ • (1:C(Ω,ℝ)) + v)
    (fun y => by simp; linarith [(hv y).1]) x
  have hr := h.positive u hu (‖v‖ • (1:C(Ω,ℝ)) - v)
    (fun y => by simp; linarith [(hv y).2]) x
  simp [h.one u hu] at hl hr
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith

private theorem path_deriv (h : BiasHeat P c ζ ν T k μ η)
    (hν : 0 < ν) (hT : 0 < T) (hk : 0 ≤ k) (ht : t ∈ Icc 0 T)
    {r : ℝ} (hr : r ∈ Ioo 0 t) :
    HasDerivAt (fun s => (biasWeight ν T s)⁻¹ •
      (P (k*(t-s)) (c s) - flat ν T s • (1:C(Ω,ℝ))))
      ((-ν / biasWeight ν T r) •
        P (k*(t-r)) ((c r - flat ν T r • (1:C(Ω,ℝ)))^2)) r := by
  have hw : HasDerivAt (biasWeight ν T)
      (ν*(1-2*flat ν T r)*biasWeight ν T r) r := by
    simpa [biasWeight] using seedDerivative_solves hν hT 0 0 r
  have hn := (biasWeight_pos hν hT r).ne'
  have hi := (hw.inv hn).smul
    ((h.path t ht r hr).sub ((flat_deriv hν hT r).smul_const (1:C(Ω,ℝ))))
  have h1 := h.one (k*(t-r)) (mul_nonneg hk (sub_nonneg.mpr hr.2.le))
  have he : (c r - flat ν T r • (1:C(Ω,ℝ)))^2 =
      (c r)^2 - (2*flat ν T r) • c r + (flat ν T r)^2 • (1:C(Ω,ℝ)) := by
    ext x
    simp
    ring
  convert hi using 1
  rw [he]
  ext x
  simp [h1]
  field_simp
  ring

private theorem duhamel_bias (h : BiasHeat P c ζ ν T k μ η)
    (hν : 0 < ν) (hT : 0 < T) (hk : 0 ≤ k) (ht : t ∈ Icc 0 T)
    (_hB : 0 ≤ B)
    (hu : ∀ r ∈ Icc 0 t, ‖c r-flat ν T r • (1:C(Ω,ℝ))‖ ≤ B*biasWeight ν T r) :
    ‖(biasWeight ν T t)⁻¹ • (c t-flat ν T t • (1:C(Ω,ℝ))) -
        (η*exp (-μ*k*t)) • ζ‖ ≤ B^2 * exp (ν*(t-T)) := by
  let E := fun r => exp (ν*(r-T))
  let u := fun r => c r-flat ν T r • (1:C(Ω,ℝ))
  let F := fun s => (biasWeight ν T s)⁻¹ •
      (P (k*(t-s)) (c s) - flat ν T s • (1:C(Ω,ℝ)))
  let G := fun r => (-ν / biasWeight ν T r) • P (k*(t-r)) ((u r)^2)
  have hw : Continuous (biasWeight ν T) := continuous_iff_continuousAt.mpr fun r =>
    (seedDerivative_solves hν hT 0 0 r).continuousAt
  have hc : Continuous (flat ν T) := continuous_iff_continuousAt.mpr fun r =>
    (flat_deriv hν hT r).continuousAt
  have hp (f : ℝ → C(Ω,ℝ)) (hf : Continuous f) :
      ContinuousOn (fun r => P (k*(t-r)) (f r)) (Icc 0 t) :=
    h.joint.comp (f := fun r => (k*(t-r), f r)) (by fun_prop)
      (fun r hr => ⟨mul_nonneg hk (sub_nonneg.mpr hr.2),trivial⟩)
  have hc' := h.cont
  have hc₁ := hp c hc'
  have hc₂ := hp (fun r => (u r)^2) (by unfold u; fun_prop)
  have hz (r : ℝ) := (biasWeight_pos hν hT r).ne'
  have hF : ContinuousOn F (Icc 0 t) := by
    unfold F
    exact (hw.inv₀ hz).continuousOn.smul (hc₁.sub (hc.smul continuous_const).continuousOn)
  have hG : ContinuousOn G (Icc 0 t) :=
    (continuous_const.div hw hz).continuousOn.smul hc₂
  have hi : ∫ r in (0:ℝ)..t, G r = F t-F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hF
      (fun _ hr => path_deriv h hν hT hk ht hr) (hG.intervalIntegrable_of_Icc ht.1)
  have h0 : F 0 = (η*exp (-μ*k*t)) • ζ := by
    unfold F biasWeight
    rw [seedDerivative_initial hν hT,flat_initial,h.trace,sub_zero,map_smul,map_add,
      map_smul,h.one _ (mul_nonneg hk ht.1),h.eigen _ (mul_nonneg hk ht.1),
      smul_add,add_sub_cancel_left,inv_smul_smul₀ (exp_pos _).ne',smul_smul,mul_assoc (-μ)]
  have ht' : F t = (biasWeight ν T t)⁻¹ • u t := by
    simp only [F,sub_self,mul_zero,h.id,u]
  rw [h0,ht'] at hi
  change ‖(biasWeight ν T t)⁻¹ • u t - _‖ ≤ _
  rw [← hi]
  have he (r : ℝ) : HasDerivAt (fun y => B^2*E y) (B^2*ν*E r) r := by
    convert ((((hasDerivAt_id' r).sub_const T).const_mul ν).exp.const_mul (B^2)) using 1
    unfold E
    ring
  have hbound : (∫ r in (0:ℝ)..t, B^2*ν*E r) ≤ B^2*E t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => he r)
      (Continuous.intervalIntegrable (by unfold E; fun_prop) _ _)]
    exact sub_le_self _ (by unfold E; positivity)
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_
    (Continuous.intervalIntegrable (by unfold E; fun_prop) _ _)) hbound
  filter_upwards with r hr
  have hpos := biasWeight_pos hν hT r
  unfold G
  rw [norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos hν,abs_of_pos hpos]
  calc
    _ ≤ ν/biasWeight ν T r * (B*biasWeight ν T r)^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (h.contraction (mul_nonneg hk (sub_nonneg.mpr hr.2)) _).trans
        ((norm_pow_le' _ (by norm_num : 0 < (2:ℕ))).trans (pow_le_pow_left₀ (norm_nonneg _) (hu r ⟨hr.1.le,hr.2⟩) _))
    _ = B^2*ν*biasWeight ν T r := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (biasWeight_le hν hT hr.1.le) (by positivity)

/-- Uniform first-order catalyst profile for either sign of a nonzero bias.
The bound is independent of the clock and the mixing rate. -/
theorem bias_shape (h : BiasHeat P c ζ ν T k μ η)
    (hν : 0 < ν) (hT : 0 < T) (hk : 0 ≤ k) (hμ : 0 ≤ μ)
    (hζ : ‖ζ‖ ≤ B) (hpos : 0 < |η| *B) (hsmall : 4*(|η| *B) < 1)
    (ht : t ∈ Icc 0 T) :
    ‖c t-flat ν T t • (1:C(Ω,ℝ))‖ ≤ 2*|η| *B*exp (ν*(t-T)) ∧
    ‖c t-flat ν T t • (1:C(Ω,ℝ)) - (η*seedDerivative ν T μ k t) • ζ‖ ≤
      4*B^2*η^2*exp (ν*(t-T))^2 := by
  let b := |η| *B
  let u := fun r => c r-flat ν T r • (1:C(Ω,ℝ))
  let w := biasWeight ν T
  have hw : Continuous w := continuous_iff_continuousAt.mpr fun r =>
    (seedDerivative_solves hν hT 0 0 r).continuousAt
  have hf : Continuous (flat ν T) := continuous_iff_continuousAt.mpr fun r =>
    (flat_deriv hν hT r).continuousAt
  have hc := h.cont
  have hu : Continuous u := by unfold u; fun_prop
  let S := {r | ‖u r‖ ≤ 2*b*w r}
  have hb : 0 < b := hpos
  have hi : Icc 0 T ⊆ S := by
    have hs : IsClosed S := isClosed_le hu.norm (continuous_const.mul hw)
    apply (hs.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    · change ‖u 0‖ ≤ 2*b*w 0
      unfold u w biasWeight
      rw [h.trace,flat_initial,seedDerivative_initial hν hT,smul_add,
        add_sub_cancel_left,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos (exp_pos _)]
      rw [mul_comm (2*b)]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hζ (abs_nonneg _)).trans (by change b ≤ _; linarith))
        (exp_pos _).le
    · intro r hr hsub
      have hn := duhamel_bias h hν hT hk (show r ∈ Icc 0 T from ⟨hr.1,hr.2.le⟩)
        (show 0 ≤ 2*b by positivity) (fun _ ht' => hsub ht')
      have he : exp (ν*(r-T)) ≤ 1 :=
        exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hν.le (sub_nonpos.mpr hr.2.le))
      have hm : ‖(η*exp (-μ*k*r)) • ζ‖ ≤ b := by
        rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
        have he' : exp (-μ*k*r) ≤ 1 := by
          rw [exp_le_one_iff,neg_mul,neg_mul]
          exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hμ hk) hr.1)
        exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) he') hζ
          (norm_nonneg _) (abs_nonneg _)
      have he' : (2*b)^2*exp (ν*(r-T)) < b :=
        (mul_le_of_le_one_right (sq_nonneg _) he).trans_lt
          (by nlinarith [mul_lt_mul_of_pos_right (show 4*b < 1 from hsmall) hb])
      have hw' : 0 < w r := biasWeight_pos hν hT r
      have hs' : ‖(w r)⁻¹ • u r‖ < 2*b := by
        have hv := norm_add_le ((w r)⁻¹ • u r - (η*exp (-μ*k*r)) • ζ)
          ((η*exp (-μ*k*r)) • ζ)
        rw [sub_add_cancel] at hv
        exact hv.trans_lt (by linarith [show ‖(w r)⁻¹ • u r - (η*exp (-μ*k*r)) • ζ‖ < b from hn.trans_lt he'])
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hw',inv_mul_lt_iff₀ hw',mul_comm] at hs'
      have hevent := (hu.norm.continuousAt.eventually_lt
        (continuous_const.mul hw).continuousAt hs').filter_mono (nhdsWithin_le_nhds (s := Ioi r))
      exact hevent.mono fun _ hx => hx.le
  have hw' := biasWeight_pos hν hT t
  have hwe := biasWeight_le hν hT ht.1
  constructor
  · rw [mul_assoc 2 |η| B]
    exact (show ‖u t‖ ≤ 2*b*w t from hi ht).trans
      (mul_le_mul_of_nonneg_left hwe (by positivity))
  · have hn := duhamel_bias h hν hT hk ht (show 0 ≤ 2*b by positivity)
      (fun _ ht' => hi ⟨ht'.1,ht'.2.trans ht.2⟩)
    have hh := mul_le_mul_of_nonneg_left hn hw'.le
    have eq : ‖w t • ((w t)⁻¹ • u t - (η*exp (-μ*k*t)) • ζ)‖ =
        ‖u t - (η*seedDerivative ν T μ k t) • ζ‖ := by
      rw [smul_sub,smul_inv_smul₀ hw'.ne',smul_smul,seedDerivative_weight]
      rw [show w t * (η*exp (-μ*k*t)) = η*(biasWeight ν T t*exp (-μ*k*t)) by unfold w; ring]
    change ‖u t - _‖ ≤ _
    rw [← eq,norm_smul,Real.norm_eq_abs,abs_of_pos hw']
    apply hh.trans
    apply (mul_le_mul_of_nonneg_right hwe (by positivity : 0 ≤ (2*b)^2*exp (ν*(t-T)))).trans
    unfold b
    rw [mul_pow,mul_pow,sq_abs]
    apply le_of_eq
    ring

/-- Projection onto the constant and the seed eigenfunction. The constant
projection loses its linear term because the eigenfunction is centered. -/
theorem bias_moments [MeasurableSpace Ω] [BorelSpace Ω] (m : Measure Ω)
    [IsProbabilityMeasure m] (h : BiasHeat P c ζ ν T k μ η)
    (hν : 0 < ν) (hT : 0 < T) (hk : 0 ≤ k) (hμ : 0 ≤ μ)
    (hζ : ‖ζ‖ ≤ B) (hpos : 0 < |η| *B) (hsmall : 4*(|η| *B) < 1)
    (ht : t ∈ Icc 0 T) (h0 : moment m 1 ζ = 0) (hz : moment m ζ 1 = 0)
    (h1 : moment m ζ ζ = 1) :
    |average m (c t)-flat ν T t| ≤ 4*B^2*η^2*exp (ν*(t-T))^2 ∧
    |moment m ζ (c t)-η*seedDerivative ν T μ k t| ≤ 4*B^3*η^2*exp (ν*(t-T))^2 := by
  have he := (bias_shape h hν hT hk hμ hζ hpos hsmall ht).2
  have hx := (average_bound m _).trans he
  have hy := (moment_bound m ζ _).trans (mul_le_mul hζ he (norm_nonneg _)
    ((norm_nonneg _).trans hζ))
  simp only [average,map_sub,map_smul,smul_eq_mul,h0,hz,h1,moment_one,mul_zero,
    mul_one,sub_zero] at hx hy ⊢
  exact ⟨hx,hy.trans_eq (by ring)⟩



/-- The backward heat test in BiasHeat follows from the catalyst PDE and
the generator identity on each fixed positive-time state. Only joint strong
continuity is needed, even for an unbounded generator. -/
theorem bias_heat_path {L : C(Ω,ℝ) → C(Ω,ℝ)} {r : ℝ} (hk : 0 < k) (hrt : r < t)
    (hjoint : ContinuousOn (fun z : ℝ × C(Ω,ℝ) => P z.1 z.2) (Ici 0 ×ˢ univ))
    (hgen : ∀ u > 0, HasDerivAt (fun v => P v (c r)) (P u (L (c r))) u)
    (hc : HasDerivAt c (k • L (c r) + ν • (c r - (c r)^2)) r) :
    HasDerivAt (fun s => P (k*(t-s)) (c s)) (ν • P (k*(t-r)) (c r - (c r)^2)) r := by
  let u := fun s => k*(t-s)
  have hp : 0 < u r := mul_pos hk (sub_pos.mpr hrt)
  have hu : Tendsto (fun h => u (r+h)) (𝓝[≠] 0) (𝓝 (u r)) := by
    have hl : Continuous (fun h => u (r+h)) := by unfold u; fun_prop
    simpa only [ContinuousWithinAt,add_zero] using hl.continuousWithinAt (s := {0}ᶜ) (x := 0)
  have hm := hu.prodMk_nhds hc.tendsto_slope_zero
  have h₁ := (hjoint _ (show (u r,k • L (c r) + ν • (c r - (c r)^2)) ∈ Ici 0 ×ˢ univ
    from ⟨hp.le,trivial⟩)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hm,(hu.eventually (lt_mem_nhds hp)).mono
        (fun _ hh => ⟨hh.le,trivial⟩)⟩)
  have h₂ := ((hgen (u r) hp).scomp r
    (((hasDerivAt_id' r).const_sub t).const_mul k)).tendsto_slope_zero
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hsum := h₁.add h₂
  rw [map_add,map_smul,map_smul,mul_neg_one,neg_smul,add_right_comm,
    add_neg_cancel,zero_add] at hsum
  apply hsum.congr'
  filter_upwards with h
  simp only [Function.comp_apply,u,map_smul,map_sub,← smul_add,sub_add_sub_cancel]

end PlacementProofs
end

