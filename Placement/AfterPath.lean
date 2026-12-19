module
public import Placement.ClassicalPath
public import Placement.AfterWindow

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]


variable {V : System Ω} {R : HeatFlow V}

structure WindowPath (R : HeatFlow V) (T U k : ℝ) (w : Initial Ω)
    (u : Trajectory Ω) : Prop where
  a₀ : u.a 0 = V.ψ
  b₀ : u.b 0 = 0
  dummy : u.c 0 = 0
  trace : SeedTrace V T w.1 u.c
  smoothTrace : ∀ f : C(Ω,ℝ), w.1 = ⇑f → ∃ v : ℝ → C(Ω,ℝ), Continuous v ∧
    v 0 = exp (-V.ν*T) • f ∧ EqOn u.c v (Ioc 0 U)
  ca : ContinuousOn u.a (Icc 0 U)
  cb : ContinuousOn u.b (Icc 0 U)
  cc : ContinuousOn u.c (Ioc 0 U)
  ra : ∀ r ∈ Ioo 0 U, R.regular (u.a r)
  rb : ∀ r ∈ Ioo 0 U, R.regular (u.b r)
  rc : ∀ r ∈ Ioo 0 U, R.regular (u.c r)
  eqn : ∀ r ∈ Ioo 0 U, Dynamics V.L V.x V.y k V.ν w.2 r u.a u.b u.c
  positiveB : ∀ t ∈ Ioo 0 U, ∀ z, 0 ≤ 1 + w.2 * u.b t z
  rangeC : ∀ t ∈ Ioc 0 U, ∀ z, u.c t z ∈ Icc (0:ℝ) 1

namespace WindowPath
variable {T U k : ℝ} {w : Initial Ω} {u : Trajectory Ω} (h : WindowPath R T U k w u)

include h in
theorem cap (t : ℝ) (ht : t ∈ Ioc 0 U) : ‖u.c t‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro z
  rw [Real.norm_eq_abs,abs_of_nonneg (h.rangeC t ht z).1]
  exact (h.rangeC t ht z).2


theorem moment_cont {f : Ω → ℝ} {c : ℝ → C(Ω,ℝ)} (h : SeedTrace V T f c) (hf : Integrable f V.μ)
    (hc : ContinuousOn c (Ioc 0 U)) (ψ : C(Ω,ℝ)) :
    ContinuousOn (seedMoment V T f c ψ) (Icc 0 U) := by
  intro r hr
  rcases hr.1.eq_or_lt with he | hp
  · subst r
    apply ContinuousWithinAt.mono (t := insert (0:ℝ) (Ioi 0))
    · rw [continuousWithinAt_insert_self,ContinuousWithinAt]
      simp only [seedMoment,ite_true]
      apply (h.moment_limit hf ψ).congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ite_eq_right (ne_of_gt hs)).symm
    · intro s hs
      exact hs.1.eq_or_lt.imp Eq.symm id
  · have hd := (testCLM V.μ ψ).continuous.continuousAt.comp_continuousWithinAt
      (hc r ⟨hp,hr.2⟩)
    rw [ContinuousWithinAt,seedMoment,ite_eq_right hp.ne']
    have hsub : 𝓝[Icc 0 U] r ≤ 𝓝[Ioc 0 U] r := by
      apply nhdsWithin_le_of_mem
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)]
        with s hs hsp
      exact ⟨hsp,hs.2⟩
    apply (hd.tendsto.mono_left hsub).congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)] with s hs
    exact (ite_eq_right (ne_of_gt hs)).symm



variable {Λ t : ℝ}

include h in
theorem restrict {B : ℝ} (hB : B ≤ U) : WindowPath R T B k w u := by
  have hi := Ioc_subset_Ioc (le_refl (0:ℝ)) hB
  have hc := Icc_subset_Icc (le_refl (0:ℝ)) hB
  have ho := Ioo_subset_Ioo (le_refl (0:ℝ)) hB
  refine ⟨h.a₀,h.b₀,h.dummy,h.trace,?_,h.ca.mono hc,h.cb.mono hc,h.cc.mono hi,
    fun r hr => h.ra r (ho hr),fun r hr => h.rb r (ho hr),fun r hr => h.rc r (ho hr),
    fun r hr => h.eqn r (ho hr),fun r hr => h.positiveB r (ho hr),
    fun r hr => h.rangeC r (hi hr)⟩
  intro f hf
  obtain ⟨v,hv,hv₀,hv'⟩ := h.smoothTrace f hf
  exact ⟨v,hv,hv₀,hv'.mono hi⟩

include h in
theorem unshifted (hU : T ≤ U) : ClassicalPath R T k w u := by
  have a := h.restrict hU
  exact ⟨a.a₀,a.b₀,a.dummy,a.trace,a.smoothTrace,a.ca,a.cb,a.cc,a.ra,a.rb,a.rc,
    a.eqn,a.positiveB,a.rangeC⟩

include h in
theorem positive (ht : t ∈ Icc 0 U) : ∀ x, 0 ≤ u.c t x := by
  rcases ht.1.eq_or_lt with he|he
  · rw [← he,h.dummy]
    exact fun _ => le_rfl
  exact fun x => (h.rangeC _ ⟨he,ht.2⟩ x).1

include h in
theorem norm_one (ht : t ∈ Icc 0 U) : ‖u.c t‖ ≤ 1 := by
  rcases ht.1.eq_or_lt with he|he
  · rw [← he,h.dummy,norm_zero]; exact zero_le_one
  exact h.cap _ ⟨he,ht.2⟩

include h in
theorem comparison (E : HeatExtension R) (hk : 0 < k) (hw : w ∈ admissible V T)
    (hΛ : 1 ≤ Λ) (hs : exp (V.ν*(U-T)) ≤ Λ) (ht : t ∈ Icc 0 U) :
    ‖u.c t‖ ≤ heatCap V.n (V.C*Λ) V.ν U k t ∧
      massNorm V.μ (u.c t) ≤ Λ*exp (V.ν*(t-U)) := by
  have hc := V.smooth
  rcases ht.1.eq_or_lt with he|he
  · rw [← he,h.dummy,norm_zero]
    exact ⟨(heatCap_range V.n (by positivity) V.ν U hk.le 0).1,
      by simp only [massNorm,ContinuousMap.zero_apply,abs_zero,integral_zero]; positivity⟩
  let H := E.act (k*t) w.1
  let B := exp (V.ν*(U-T))
  have hb : 0 < B := exp_pos _
  have hl : Tendsto (fun r => R.act (k*(t-r)) (u.c r)) (𝓝[>] 0)
      (𝓝 (exp (-V.ν*U) • B • H)) := by
    rw [smul_smul,show exp (-V.ν*U)*B = exp (-V.ν*T) by unfold B; rw [← exp_add]; congr 1; ring]
    exact E.trace hk he hw.1.1 h.trace
  obtain ⟨g,hg,hg'⟩ := R.sink hk ⟨he,ht.2⟩ h.cc h.rc (fun r hr => (h.eqn r hr).third) hl
  obtain ⟨hi,hp,hm⟩ := hw.1
  have heat : average V.μ H = 1 ∧ ∀ x, H x ≤ V.C*(1+(k*t)^(-(V.n:ℝ)/2)) := by
    unfold H HeatExtension.act
    rw [dite_eq_left hi,E.mass _ (mul_pos hk he),hm]
    exact ⟨rfl,E.smooth _ (mul_pos hk he) _ hi (hp.mono fun _ h => h.1) hm⟩
  have hb' (x) : u.c t x ≤ exp (V.ν*(t-U))*(B*H x) := by
    rw [hg' x,ContinuousMap.smul_apply,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (hg _)) (exp_pos _).le
  constructor
  · refine peak_le_heatCap he (h.norm_one ht) ?_ (le_refl (V.C*Λ*(1+(k*t)^(-(V.n:ℝ)/2))))
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (h.positive ht x)]
    refine (hb' x).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    apply (mul_le_mul_of_nonneg_left (heat.2 x) hb.le).trans
    rw [mul_left_comm,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity))
      (by positivity)
  · rw [mass_of_nonneg V.μ _ (h.positive ht),average_eq]
    have hi' := integral_mono (field_integrable V.μ (u.c t))
      (((field_integrable V.μ H).const_mul B).const_mul (exp (V.ν*(t-U)))) hb'
    rw [integral_const_mul,integral_const_mul,← average_eq V.μ H,heat.1,mul_one,mul_comm] at hi'
    exact hi'.trans (mul_le_mul_of_nonneg_right hs (exp_pos _).le)

include h in
theorem observation (E : HeatExtension R) (hk : 0 < k) (hw : w ∈ admissible V T)
    (hΛ : 1 ≤ Λ) (hs : exp (V.ν*(U-T)) ≤ Λ) :
    After.Observation V.μ V.ν V.x V.y U k w.2 Λ V.L V.ψ u.a u.b u.c
      (seedMoment V T w.1 u.c 1) (seedMoment V T w.1 u.c V.ψ) := by
  refine ⟨fun _ ht => h.norm_one ht,fun _ ht => h.positive ht,?_,h.eqn,?_,h.a₀,h.b₀,
    moment_cont h.trace hw.1.1 h.cc 1,moment_cont h.trace hw.1.1 h.cc V.ψ,?_,?_⟩
  · intro r hr
    rw [← mass_of_nonneg V.μ _ (h.positive hr)]
    exact (h.comparison E hk hw hΛ hs hr).2
  · intro r hr v hv
    rcases hv with he|he|he
    · exact he.symm ▸ R.green (h.ra r hr)
    · exact he.symm ▸ R.green (h.rb r hr)
    · have he' : v = u.c r := he
      subst v
      exact R.green (h.rc r hr)
  · intro r hr
    simp [seedMoment,hr.1.ne']
  · intro r hr
    simp [seedMoment,hr.1.ne']


def D (V : System Ω) (Λ : ℝ) := spatialCost V.n (V.C*Λ) V.ν V.M * Λ^2
def W (V : System Ω) (Λ : ℝ) := spatialCost V.n (V.C*Λ) V.ν V.M * Λ * ‖V.ψ‖

theorem spatial_pos (V : System Ω) (hΛ : 1 ≤ Λ) :
    0 ≤ spatialCost V.n (V.C*Λ) V.ν V.M := by
  have hc := V.smooth
  have hν := V.growth
  have hm := V.gap
  unfold spatialCost fluctuationCost
  positivity

include h in
theorem spatial (E : HeatExtension R) (hk : 0 < k) (hw : w ∈ admissible V T)
    (hΛ : 1 ≤ Λ) (hs : exp (V.ν*(U-T)) ≤ Λ)
    (hξ : 1 ≤ k*U) (hrem : heatRemainder V.n (V.C*Λ) V.ν U ≤ 1) (ht : t ∈ Icc 0 U) :
    ‖removeMean V.μ (u.c t)‖ ≤ D V Λ * heatDecay V.n (V.C*Λ) V.ν U k t ∧
    massNorm V.μ (removeMean V.μ (u.c t)) ≤ spatialCost V.n (V.C*Λ) V.ν V.M * Λ *
      exp (V.ν*(t-U))*exp (-(k*t)) := by
  have hU := pos_of_mul_pos_right (zero_lt_one.trans_le hξ) hk.le
  have hC := one_le_mul_of_one_le_of_one_le V.smooth hΛ
  have hB := heatExposure_le V.dim (zero_le_one.trans hC) V.growth hU hk hξ hU.le
  simp only [heatExposure,sub_self,mul_zero,exp_zero] at hB
  let m := fun r => average V.μ (u.c r) • (1:C(Ω,ℝ))
  let z := fun r => (1/exp (V.ν*(r-U))) • removeMean V.μ (u.c r)
  let q := fun r => (V.ν/exp (V.ν*(r-U))) • removeMean V.μ ((u.c r)^2)
  have hz : ContinuousOn z (Icc (1/k) U) := by
    have hc : ContinuousOn u.c (Icc (1/k) U) :=
      h.cc.mono fun _ ht => ⟨lt_of_lt_of_le (by positivity) ht.1,ht.2⟩
    exact (show ContinuousOn (fun s => 1/exp (V.ν*(s-U))) (Icc (1/k) U) by
      fun_prop (disch := intros; positivity)).smul
        ((fluctuating V.μ).continuous.comp_continuousOn hc)
  have hm (r) : ‖m r‖ ≤ ‖u.c r‖ := by
    unfold m
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) unit_norm_bound).trans (average_bound V.μ _)
  have hm' (r) (hr : r ∈ Icc 0 U) : ‖m r‖ ≤ Λ*exp (V.ν*(r-U)) := by
    unfold m
    rw [norm_smul,Real.norm_eq_abs,← mass_of_nonneg V.μ _ (h.positive hr),
      abs_of_nonneg (show 0 ≤ massNorm V.μ (u.c r) from integral_nonneg (fun _ => abs_nonneg _))]
    exact (mul_le_of_le_one_right (integral_nonneg (fun _ => abs_nonneg _))
      unit_norm_bound).trans (h.comparison E hk hw hΛ hs hr).2
  have he (r) : exp (V.ν*(r-U))*‖z r‖ = ‖removeMean V.μ (u.c r)‖ := by
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 1/exp (V.ν*(r-U))),
      ← mul_assoc,mul_one_div_cancel (exp_pos _).ne',one_mul]
  have hq (r : ℝ) (hr : r ∈ Icc (1/k) U) : ‖q r‖ ≤
      4*V.ν*heatCap V.n (V.C*Λ) V.ν U k r * ‖z r‖ := by
    have hr' : r ∈ Icc 0 U := ⟨(by positivity : 0 ≤ 1/k).trans hr.1,hr.2⟩
    have hc := (h.comparison E hk hw hΛ hs hr').1
    exact quadratic_fluctuation (removeMean V.μ) (removeMean_bound V.μ)
      (removeMean_constant V.μ (average V.μ (u.c r))) V.growth.le (exp_pos _)
      hc ((hm r).trans hc)
  have hu := fluctuation_bounds (L := fun r => massNorm V.μ (removeMean V.μ (u.c r))/Λ)
    (P := V.P) hC V.growth hk V.gap (hB.trans (add_le_add hrem le_rfl)) hz
    (fun _ hr => R.gap_full hr) hq
    (fun _ hr => R.mild hk (by positivity) hr.1 hr.2 h.cc h.rc (fun r hr => (h.eqn r hr).third))
    (fun r hr => by
      rw [he]
      exact (removeMean_bound V.μ _).trans (mul_le_mul_of_nonneg_left
        (h.comparison E hk hw hΛ hs hr).1 (by norm_num)))
    (fun r hr => by
      rw [he]
      have hx : 0 ≤ ‖removeMean V.μ (u.c r)‖ := norm_nonneg _
      constructor
      · rw [div_le_iff₀ (zero_lt_one.trans_le hΛ)]
        apply (massNorm_sub V.μ (u.c r) (m r)).trans
        apply (add_le_add (h.comparison E hk hw hΛ hs hr).2
          ((massNorm_bound V.μ _).trans (hm' r hr))).trans_eq
        ring
      · rw [div_le_iff₀ (zero_lt_one.trans_le hΛ)]
        exact (massNorm_bound V.μ _).trans (le_mul_of_one_le_right hx hΛ)) ht
  rw [he] at hu
  constructor
  · apply hu.1.trans
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg
      (heatCap_range _ (zero_le_one.trans hC) _ _ hk.le _).1 (exp_pos _).le)
    exact le_mul_of_one_le_right (spatial_pos V hΛ) (one_le_pow₀ hΛ)
  · exact ((div_le_iff₀ (zero_lt_one.trans_le hΛ)).mp hu.2).trans_eq
      (by unfold spatialCost; ring)

theorem project_window (μ : Measure Ω) [IsProbabilityMeasure μ] {S : ℝ} {L : C(Ω, ℝ) → C(Ω, ℝ)} {x y k ν δ T D P B a₀ : ℝ} {n : ℕ}
    {a b c : ℝ → C(Ω, ℝ)} {ψ : C(Ω, ℝ)} {m z : ℝ → ℝ}
    (hψ : moment μ ψ 1 = 0) (hp : ‖ψ‖ ≤ P)
    (h : ∀ r ∈ Ioo 0 (T+S), Dynamics L x y k ν δ r a b c)
    (hgreen : ∀ r ∈ Ioo 0 (T+S), moment μ 1 (L (c r)) = 0 ∧
      moment μ ψ (L (c r)) = -moment μ ψ (c r))
    (hc : ContinuousOn m (Icc 0 (T+S))) (hz : ContinuousOn z (Icc 0 (T+S)))
    (hm : ∀ r ∈ Ioo 0 (T+S), m r = moment μ 1 (c r))
    (hz' : ∀ r ∈ Ioo 0 (T+S), z r = moment μ ψ (c r))
    (h0 : m 0 = exp (-ν*T)) (h1 : z 0 = exp (-ν*T)*a₀)
    (hn : ∀ r ∈ Ioo 0 (T+S), ∀ u, 0 ≤ c r u)
    (hu : ∀ r ∈ Ioo 0 (T+S), ‖c r - m r • (1 : C(Ω, ℝ))‖ ≤ D * heatDecay n B ν T k r)
    (hl : ∀ r ∈ Ioo 0 (T+S), ∫ u, |c r u - m r| ∂μ ≤ D * exp (ν*(r-T)) * exp (-(k*r))) :
    After.WindowCatalyst μ n B ν D P T k a₀ S m z (fun r u => c r u - m r) ψ := by
  refine ⟨hc,hz,?_,h0,h1,?_,?_,ψ.continuous.aestronglyMeasurable,?_,?_,?_,hl⟩
  · intro r hr
    rw [hm r hr]
    simp only [moment,LinearMap.coe_mk,AddHom.coe_mk,ContinuousMap.one_apply,mul_one]
    exact integral_nonneg (hn r hr)
  · intro r hr
    have ht := test_deriv μ 1 (h r hr).third
    have eq : (fun t => moment μ 1 (c t)) =ᶠ[𝓝 r] m := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht'
      exact (hm t ht').symm
    have hh := ht.congr_of_eventuallyEq eq.symm
    rw [map_add,map_smul,map_smul,(hgreen r hr).1,smul_eq_mul,smul_eq_mul,mul_zero,zero_add] at hh
    have he : (c r - m r • (1 : C(Ω, ℝ)))^2 =
        (c r)^2 - m r • c r - m r • c r + m r • (m r • (1:C(Ω,ℝ))) := by
      simp only [Algebra.smul_def]
      ring
    have hv : (∫ u, (c r u - m r)^2 ∂μ) =
        moment μ 1 ((c r - m r • (1:C(Ω,ℝ)))^2) := by simp [moment]
    rw [hv,he,map_add,map_sub,map_sub,map_smul,map_smul,map_smul,moment_one,← hm r hr]
    rw [map_sub,← hm r hr] at hh
    convert hh using 1
    simp only [smul_eq_mul]
    ring
  · intro r hr
    have ht := test_deriv μ ψ (h r hr).third
    have eq : (fun t => moment μ ψ (c t)) =ᶠ[𝓝 r] z := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht'
      exact (hz' t ht').symm
    have hh := ht.congr_of_eventuallyEq eq.symm
    rw [map_add,map_smul,map_smul,(hgreen r hr).2,smul_eq_mul,smul_eq_mul,map_sub,← hz' r hr] at hh
    have he : (c r - m r • (1 : C(Ω, ℝ)))^2 =
        (c r)^2 - m r • c r - m r • c r + m r • (m r • (1:C(Ω,ℝ))) := by
      simp only [Algebra.smul_def]
      ring
    have hv : (∫ u, (c r u - m r)^2 * ψ u ∂μ) =
        moment μ ψ ((c r - m r • (1:C(Ω,ℝ)))^2) := by simp [moment]
    rw [hv,he,map_add,map_sub,map_sub,map_smul,map_smul,map_smul,hψ,← hz' r hr]
    convert hh using 1
    simp only [smul_eq_mul]
    ring
  · exact Eventually.of_forall fun u => (Real.norm_eq_abs _ ▸ ψ.norm_coe_le_norm u : |ψ u| ≤ ‖ψ‖).trans hp
  · intro r _
    exact (field_integrable μ (c r)).sub (integrable_const (m r))
  · intro r hr
    apply Eventually.of_forall
    intro u
    simpa using ((c r - m r • (1:C(Ω,ℝ))).norm_coe_le_norm u).trans (hu r hr)


include h in
theorem tests (E : HeatExtension R) (hk : 0 < k) (hw : w ∈ admissible V T)
    (hΛ : 1 ≤ Λ) (hs : exp (V.ν*(U-T)) ≤ Λ) (hs' : exp (V.ν*(T-U)) ≤ Λ)
    (hξ : 1 ≤ k*U) (hrem : heatRemainder V.n (V.C*Λ) V.ν U ≤ 1) :
    let m := seedMoment V T w.1 u.c 1
    let z := seedMoment V T w.1 u.c V.ψ
    After.WindowCatalyst V.μ V.n ((V.C*Λ)/exp (V.ν*(U-T))) V.ν (D V Λ)
      ‖V.ψ‖ T k (overlap V w) (U-T) m z (fun r x => u.c r x - m r) V.ψ := by
  intro m z
  have obs := h.observation E hk hw hΛ hs
  have he : T+(U-T) = U := by ring
  have hd : heatDecay V.n (V.C*Λ/exp (V.ν*(U-T))) V.ν T k =
      heatDecay V.n (V.C*Λ) V.ν U k := by
    rw [← After.decay_shift (S := U-T),div_mul_cancel₀ _ (exp_pos _).ne',he]
  apply project_window V.μ (L := V.L) (a := u.a) (b := u.b) (c := u.c) (x := V.x)
    (y := V.y) (δ := w.2) V.centered le_rfl
  · rw [he]; exact h.eqn
  · rw [he]; exact fun r hr => obs.green r hr _ (by simp)
  · rw [he]; exact obs.meanCont
  · rw [he]; exact obs.modeCont
  · rw [he]; exact obs.mean
  · rw [he]; exact obs.mode
  · simp [m,seedMoment,hw.1.2.2]
  · simp [z,seedMoment,overlap]
  · rw [he]; exact fun _ hr => h.positive (Ioo_subset_Icc_self hr)
  · rw [he,hd]
    intro r hr
    unfold m
    rw [obs.mean r hr]
    exact (h.spatial E hk hw hΛ hs hξ hrem (Ioo_subset_Icc_self hr)).1
  · rw [he]
    intro r hr
    unfold m
    rw [obs.mean r hr]
    have hb := (h.spatial E hk hw hΛ hs hξ hrem (Ioo_subset_Icc_self hr)).2
    have hi : exp (V.ν*(r-U)) ≤ Λ*exp (V.ν*(r-T)) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right hs' (exp_pos _).le)
      rw [← exp_add,show V.ν*(T-U)+V.ν*(r-T) = V.ν*(r-U) by ring]
    have hc := spatial_pos V hΛ
    have ha := hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi
      (mul_nonneg hc (zero_le_one.trans hΛ))) (exp_pos _).le)
    rw [← mul_assoc,mul_assoc (spatialCost _ _ _ _),← sq] at ha
    simpa only [massNorm,removeMean,LinearMap.coe_mk,AddHom.coe_mk,ContinuousMap.sub_apply,
      ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one,D] using ha

include h in
theorem mode (E : HeatExtension R) (hk : 0 < k) (hw : w ∈ admissible V T)
    (hΛ : 1 ≤ Λ) (hs : exp (V.ν*(U-T)) ≤ Λ)
    (hξ : 1 ≤ k*U) (hrem : heatRemainder V.n (V.C*Λ) V.ν U ≤ 1) (ht : t ∈ Ioo 0 U) :
    |scaleMode V.ν U k t*seedMoment V T w.1 u.c V.ψ t| ≤ W V Λ := by
  have hi := (h.spatial E hk hw hΛ hs hξ hrem (Ioo_subset_Icc_self ht)).2
  have obs := h.observation E hk hw hΛ hs
  let v := removeMean V.μ (u.c t)
  have hz : seedMoment V T w.1 u.c V.ψ t = moment V.μ V.ψ v := by
    rw [obs.mode t ht]
    change _ = moment V.μ V.ψ (u.c t - _)
    rw [map_sub,map_smul,V.centered,smul_zero,sub_zero]
  have hv : |moment V.μ V.ψ v| ≤ massNorm V.μ v * ‖V.ψ‖ := by
    rw [moment, ← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    rw [massNorm,← integral_mul_const]
    exact integral_mono (field_integrable V.μ (v*V.ψ)).norm ((field_integrable V.μ v).abs.mul_const _)
      (fun r => by rw [norm_mul,Real.norm_eq_abs]
                   exact mul_le_mul_of_nonneg_left (V.ψ.norm_coe_le_norm r) (abs_nonneg _))
  rw [abs_mul,scaleMode,abs_of_pos (by positivity : 0 < exp (k*t)/exp (V.ν*(t-U))), hz]
  apply (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_right hi
    (norm_nonneg _))) (by positivity : 0 ≤ exp (k*t)/exp (V.ν*(t-U)))).trans_eq
  rw [exp_neg]
  unfold W
  field_simp




def enlarged (V : System Ω) (hΛ : 1 ≤ Λ) (lag : ℝ) : After.System Ω where
  toSystem := { V with C := V.C*Λ, smooth := one_le_mul_of_one_le_of_one_le V.smooth hΛ }
  Λ := Λ
  D := D V Λ
  W := W V Λ
  lag := lag
  bound := hΛ
  fluct := mul_nonneg (spatial_pos V hΛ) (sq_nonneg _)
  mode := mul_nonneg (mul_nonneg (spatial_pos V hΛ) (zero_le_one.trans hΛ)) (norm_nonneg _)

variable {time stop rate : ℕ → ℝ} {seed : ℕ → Initial Ω} {path : ℕ → Trajectory Ω}
  {lag : ℝ}

def runs (E : HeatExtension R)
    (h : ∀ i, WindowPath R (time i) (stop i) (rate i) (seed i) (path i))
    (hk : ∀ i, 0 < rate i) (hw : ∀ i, seed i ∈ admissible V (time i))
    (ht : ∀ i, 0 < time i) (hu : ∀ i, 0 < stop i) (hΛ : 1 ≤ Λ)
    (hs : ∀ i, exp (V.ν*(stop i-time i)) ≤ Λ)
    (hs' : ∀ i, exp (V.ν*(time i-stop i)) ≤ Λ)
    (hξ : ∀ i, 1 ≤ rate i*stop i)
    (hrem : ∀ i, heatRemainder V.n (V.C*Λ) V.ν (stop i) ≤ 1)
    (hg : Tendsto stop atTop atTop) (hl : Tendsto (fun i => stop i - time i) atTop (𝓝 lag))
    (hm : Tendsto (fun i => rate i*stop i) atTop atTop) :
    After.Run (enlarged V hΛ lag) where
  T := stop
  shift i := stop i - time i
  k := rate
  δ i := (seed i).2
  f i := overlap V (seed i)
  a i := (path i).a
  b i := (path i).b
  c i := (path i).c
  m i := seedMoment V (time i) (seed i).1 (path i).c 1
  z i := seedMoment V (time i) (seed i).1 (path i).c V.ψ
  time := hu
  start i := by rw [sub_sub_cancel]; exact ht i
  rate := hk
  size i := by rw [abs_of_pos (hw i).2.1]; exact (hw i).2.2
  overlap i := overlap_bound (hw i)
  grows := hg
  hshift := hs
  shifts := hl
  mixing := hm
  experiment i := (h i).observation E (hk i) (hw i) hΛ (hs i)
  mild i := R.substrates (h i).ca (h i).cb (h i).cc (h i).cap
    (h i).a₀ (h i).b₀ (h i).ra (h i).rb (h i).eqn
  regular i := (h i).cc
  peak i _ hr := ((h i).comparison E (hk i) (hw i) hΛ (hs i) hr).1
  deviation i _ hr := ((h i).spatial E (hk i) (hw i) hΛ (hs i) (hξ i) (hrem i) hr).1
  modeBound i _ hr := (h i).mode E (hk i) (hw i) hΛ (hs i) (hξ i) (hrem i) hr
  tests i := by
    rw [sub_sub_cancel]
    exact (h i).tests E (hk i) (hw i) hΛ (hs i) (hs' i) (hξ i) (hrem i)

end WindowPath
end PlacementProofs
end
