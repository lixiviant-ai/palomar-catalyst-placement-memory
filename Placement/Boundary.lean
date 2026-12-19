module

public import Placement.Threshold
public import Placement.Adjoint

@[expose] public section

open Filter Real Set
open scoped Topology

namespace PlacementProofs
noncomputable section

/-- The positive Lambert root, only used for positive times. -/
def clockRoot (t : ℝ) := if ht : 0 < t then (lambert_exists_unique ht).exists.choose else 0

theorem clockRoot_spec {t : ℝ} (ht : 0 < t) :
    0 < clockRoot t ∧ clockRoot t * exp (clockRoot t) = t := by
  rw [clockRoot, dite_eq_left ht]
  exact (lambert_exists_unique ht).exists.choose_spec

def Mixing (T κ : ℕ → ℝ) := Tendsto (fun n => κ n * T n) atTop atTop

/-- The three rows of Theorem 1, with Δ = κA - ν. -/
def SharpCondition (Δ : ℝ) (T κ : ℕ → ℝ) :=
  if Δ < 0 then Mixing T κ else
  if Δ = 0 then Tendsto (fun n => κ n*T n - clockRoot (T n)) atTop atTop else
  Tendsto (fun n => κ n*T n - Δ*T n) atTop atTop

variable {T κ : ℕ → ℝ} {ν Δ d Φ : ℝ}

theorem sharpCondition_iff_return (hΔ : 0 ≤ Δ) (hT : Tendsto T atTop atTop)
    (ht : ∀ n, 0 < T n) (hk : ∀ n, 0 < κ n) :
    SharpCondition Δ T κ ↔ Tendsto (fun n => returnScale Δ (T n) (κ n)) atTop (𝓝 0) := by
  rw [SharpCondition, ite_eq_right hΔ.not_gt]
  split
  · subst Δ
    exact (critical_iff (w := fun n => clockRoot (T n)) hT ht hk
      (fun n => (clockRoot_spec (ht n)).1) (fun n => (clockRoot_spec (ht n)).2)).symm
  · exact (supercritical_iff (by positivity) hT ht hk).symm

theorem sharpCondition_mixing (ht : ∀ n, 0 < T n) (h : SharpCondition Δ T κ) :
    Mixing T κ := by
  unfold SharpCondition at h
  split at h
  · exact h
  · split at h
    · exact tendsto_atTop_mono (fun n => sub_le_self _ (clockRoot_spec (ht n)).1.le) h
    · exact tendsto_atTop_mono (fun n => sub_le_self _ (mul_nonneg
        (show 0 ≤ Δ by linarith) (ht n).le)) h

/-- For a fixed positive catalyst rate the three conditions collapse to Δ < k. -/
theorem sharpCondition_fixed {k : ℝ} (hk : 0 < k) (hT : Tendsto T atTop atTop)
    (ht : ∀ n, 0 < T n) : SharpCondition Δ T (fun _ => k) ↔ Δ < k := by
  unfold SharpCondition
  split
  · exact iff_of_true (hT.const_mul_atTop hk) (by linarith)
  · split
    · subst Δ
      refine iff_of_true ?_ hk
      let w := fun n => clockRoot (T n)
      have hw : Tendsto w atTop atTop := lambert_diverges hT
        (fun n => (clockRoot_spec (ht n)).1) (fun n => (clockRoot_spec (ht n)).2)
      apply tendsto_atTop_mono' atTop _ hw
      filter_upwards [(Real.tendsto_exp_atTop.comp hw).eventually
        (eventually_ge_atTop (2/k))] with n hn
      change 2/k ≤ exp (w n) at hn
      have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hk).mp hn)
        (show 0 ≤ w n from (clockRoot_spec (ht n)).1.le)
      have he : w n * exp (w n) = T n := (clockRoot_spec (ht n)).2
      change w n ≤ k * T n - w n
      rw [← he]
      linarith
    · constructor
      · intro h
        obtain ⟨n,hn⟩ := (h.eventually (eventually_gt_atTop 0)).exists
        exact lt_of_mul_lt_mul_right (sub_pos.mp hn) (ht n).le
      · intro h
        simp_rw [← sub_mul]
        exact hT.const_mul_atTop (sub_pos.mpr h)

variable {Y : Type*} {S W : ℕ → Set Y} {U : ℕ → Y → ℝ} {b : Y → ℝ}

/-- Y may include both a seed and a contrast. The admissible set may change
with the clock, as the seed cap does. -/
def Forgets (S : ℕ → Set Y) (U : ℕ → Y → ℝ) (Φ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ S n, |U n y - Φ| < ε

def discrepancy (S : ℕ → Set Y) (U : ℕ → Y → ℝ) (Φ : ℝ) (n : ℕ) :=
  sSup ((fun y => |U n y - Φ|) '' S n)

theorem forgets_iff_discrepancy (hne : ∀ᶠ n in atTop, (S n).Nonempty)
    (hb : ∀ᶠ n in atTop, BddAbove ((fun y => |U n y - Φ|) '' S n)) :
    Forgets S U Φ ↔ Tendsto (discrepancy S U Φ) atTop (𝓝 0) := by
  constructor
  · intro h
    refine tendsto_order.2 ⟨fun a ha => ?_, fun c hc => ?_⟩
    · filter_upwards [hne,hb] with n hn hbn
      obtain ⟨y,hy⟩ := hn
      exact (ha.trans_le (abs_nonneg (U n y - Φ))).trans_le
        (le_csSup hbn ⟨y,hy,rfl⟩)
    · filter_upwards [hne,h (c/2) (by positivity)] with n hn hsmall
      exact (csSup_le (hn.image _) (forall_mem_image.mpr
        (fun y hy => (hsmall y hy).le))).trans_lt (by linarith)
  · intro h ε he
    filter_upwards [hb,h.eventually (gt_mem_nhds he)] with n hn hε
    exact fun y hy => (le_csSup hn ⟨y,hy,rfl⟩).trans_lt hε

/-- Section 7 input. Even on a prescribed contrast slice W, bounded mixing
along a subsequence permits a sequence of seeds with a nonvanishing deviation. -/
def BoundedMixingObstruction (T κ : ℕ → ℝ) (W : ℕ → Set Y)
    (U : ℕ → Y → ℝ) (Φ : ℝ) : Prop :=
  ∀ (M : ℝ) (φ : ℕ → ℕ), StrictMono φ → (∀ n, κ (φ n)*T (φ n) ≤ M) →
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n in atTop, ∃ y ∈ W (φ n), ε ≤ |U (φ n) y - Φ|

theorem mixing_of_obstruction (ho : BoundedMixingObstruction T κ W U Φ)
    (hf : Forgets W U Φ) : Mixing T κ := by
  refine tendsto_atTop.2 fun M => ?_
  by_contra h
  have hfreq : ∃ᶠ n in atTop, ¬ M ≤ κ n*T n := not_eventually.mp h
  obtain ⟨φ,hφ,hb⟩ := extraction_forall_of_frequently
    (P := fun _ n => ¬ M ≤ κ n*T n) (fun _ => hfreq)
  obtain ⟨ε,he,hbad⟩ := ho M φ hφ (fun n => le_of_not_ge (hb n))
  obtain ⟨n,⟨y,hy,hlarge⟩,hsmall⟩ := (hbad.and_eventually
    (hφ.tendsto_atTop.eventually (hf ε he))).exists
  exact hlarge.not_gt (hsmall y hy)

/-- The two branches of Theorem 2. No eventual choice of a branch is imposed. -/
def WindowExpansion (ν Δ : ℝ) {d : ℝ} (hd : 0 ≤ d) (T κ : ℕ → ℝ)
    (S : ℕ → Set Y) (U : ℕ → Y → ℝ) (Φ : ℝ) (b : Y → ℝ) : Prop :=
  Mixing T κ → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ S n,
    ((Δ < 0 ∨ Δ+ν/2 < κ n) → |U n y - Φ| ≤ ε) ∧
    (0 ≤ Δ → κ n ≤ Δ+ν/2 →
      |U n y - Φ - forwardKernel ν 0 (Δ+ν) (κ n) hd * b y ^ 2 *
        returnScale Δ (T n) (κ n)| ≤ ε * (1 + returnScale Δ (T n) (κ n)))

/-- A positive lower bound for the actual forward kernel on the entire cutoff
interval is essential when the catalyst rate does not have a limit. -/
theorem kernel_interval_bounds (hν : 0 < ν) (hΔ : 0 ≤ Δ) (hd : 0 ≤ d) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ k ∈ Icc (0 : ℝ) (Δ+ν/2),
      forwardKernel ν 0 (Δ+ν) k hd ∈ Icc m M := by
  let K := fun k => forwardKernel ν 0 (Δ+ν) k hd
  have hh {k : ℝ} (hk : k ∈ Icc 0 (Δ+ν/2)) : k < Δ+ν := by linarith [hk.2]
  have hc : ContinuousOn K (Icc 0 (Δ+ν/2)) :=
    fun _ hk => (forwardKernel_continuousAt 0 hν hd (hh hk)).continuousWithinAt
  have hne : (Icc 0 (Δ+ν/2)).Nonempty := ⟨0, le_rfl, by positivity⟩
  obtain ⟨l,hl,hmin⟩ := isCompact_Icc.exists_isMinOn hne hc
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc
  exact ⟨K l, K u, forwardKernel_pos 0 hν hd (hh hl), forwardKernel_pos 0 hν hd (hh hu),
    fun _ hk => ⟨hmin hk, hmax hk⟩⟩

theorem above_cutoff_small (hν : 0 < ν) (hΔ : 0 ≤ Δ) (hT : Tendsto T atTop atTop)
    (ht : ∀ n, 0 < T n) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k : ℝ, Δ+ν/2 ≤ k → returnScale Δ (T n) k < ε := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hT.const_mul_atTop (by positivity : 0 < ν/2))).div_const (Δ+(Δ+ν/2))
  rw [zero_div] at h
  filter_upwards [h.eventually (gt_mem_nhds he)] with n hn
  intro k hk
  refine lt_of_le_of_lt (returnScale_antitone hΔ (ht n) (by positivity : 0 < Δ+ν/2) hk) ?_
  unfold returnScale
  rw [show Δ*T n-(Δ+ν/2)*T n = -(ν/2*T n) by ring]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (exp_pos _).le (sub_le_self _ (exp_pos _).le))
    (by positivity)) hn

theorem forgets_of_sharp {hd : 0 ≤ d} (hν : 0 < ν) (hT : Tendsto T atTop atTop)
    (ht : ∀ n, 0 < T n) (hk : ∀ n, 0 < κ n)
    (hex : WindowExpansion ν Δ hd T κ S U Φ b)
    (hb : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ y ∈ S n, b y ^ 2 ≤ B)
    (hc : SharpCondition Δ T κ) : Forgets S U Φ := by
  have hm := sharpCondition_mixing ht hc
  intro ε he
  have hsmall := hex hm (ε/4) (by positivity)
  by_cases hΔ : Δ < 0
  · filter_upwards [hsmall] with n hn
    exact fun y hy => ((hn y hy).1 (Or.inl hΔ)).trans_lt (by linarith)
  have hnΔ := le_of_not_gt hΔ
  obtain ⟨B,hB,hb'⟩ := hb
  obtain ⟨m,M,_,hM,hbounds⟩ := kernel_interval_bounds hν hnΔ hd
  have hr := (sharpCondition_iff_return hnΔ hT ht hk).mp hc
  have hr' := hr.const_mul (M*B)
  rw [mul_zero] at hr'
  filter_upwards [hsmall, hb', hr.eventually (gt_mem_nhds zero_lt_one),
    hr'.eventually (gt_mem_nhds (by positivity : 0 < ε/4))] with n hn hbn hrn hprod
  intro y hy
  rcases lt_or_ge (Δ+ν/2) (κ n) with hhigh | hlow
  · exact ((hn y hy).1 (Or.inr hhigh)).trans_lt (by linarith)
  have hp := returnScale_pos hnΔ (ht n) (hk n)
  have hK := hbounds _ ⟨(hk n).le,hlow⟩
  have hkpos := forwardKernel_pos 0 hν hd (show κ n < Δ+ν by linarith)
  have hcoef := mul_le_mul hK.2 (hbn y hy) (sq_nonneg _) hM.le
  have hret := (mul_le_mul_of_nonneg_right hcoef hp.le).trans_lt hprod
  have herr := (hn y hy).2 hnΔ hlow
  have hpos := mul_nonneg (mul_nonneg hkpos.le (sq_nonneg (b y))) hp.le
  rw [abs_le] at herr
  rw [abs_lt]
  have hh := mul_lt_mul_of_pos_left hrn he
  constructor <;> linarith

/-- Necessity on any subfamily W, in particular one prescribed nonzero contrast.
The seed witnessing the nonzero first mode need only be eventually admissible. -/
theorem sharp_of_forgets {hd : 0 ≤ d} (hν : 0 < ν) (hT : Tendsto T atTop atTop)
    (ht : ∀ n, 0 < T n) (hk : ∀ n, 0 < κ n)
    (hex : WindowExpansion ν Δ hd T κ S U Φ b)
    (ho : BoundedMixingObstruction T κ W U Φ)
    (hw : 0 ≤ Δ → ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, ∃ y ∈ W n ∩ S n, a ≤ b y ^ 2)
    (hf : Forgets W U Φ) : SharpCondition Δ T κ := by
  have hm := mixing_of_obstruction ho hf
  rcases lt_or_ge Δ 0 with hΔ | hΔ
  · simpa [SharpCondition,hΔ] using hm
  apply (sharpCondition_iff_return hΔ hT ht hk).mpr
  obtain ⟨a,ha,hseed⟩ := hw hΔ
  obtain ⟨m,M,hmin,_,hbounds⟩ := kernel_interval_bounds hν hΔ hd
  refine tendsto_order.2 ⟨fun z hz => Eventually.of_forall fun n =>
    hz.trans (returnScale_pos hΔ (ht n) (hk n)), fun ε he => ?_⟩
  let e := m*a*ε/(2+ε)
  have he' : 0 < e := by unfold e; positivity
  have hsmall : e < m*a := by
    unfold e
    rw [div_lt_iff₀ (by positivity : 0 < 2+ε)]
    linarith [mul_pos hmin ha]
  filter_upwards [hseed, hf e he', hex hm e he', above_cutoff_small hν hΔ hT ht ε he]
    with n hn hf' hex' hcut
  rcases le_total (κ n) (Δ+ν/2) with hlow | hhigh
  · obtain ⟨y,⟨hy,hy'⟩,ha'⟩ := hn
    have h₁ := (abs_lt.mp (hf' y hy)).2
    have h₂ := (abs_le.mp ((hex' y hy').2 hΔ hlow)).1
    have hkmin := (hbounds _ ⟨(hk n).le, hlow⟩).1
    have h₃ := mul_le_mul_of_nonneg_right
      (mul_le_mul hkmin ha' ha.le (hmin.le.trans hkmin))
      (returnScale_pos hΔ (ht n) (hk n)).le
    have heq : e * (2+ε) = m*a*ε := div_mul_cancel₀ _ (by positivity)
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hsmall).le
    linarith
  · exact hcut _ hhigh

private theorem uniform_of_sequences {P : ℕ → Y → Prop}
    (h : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ y : ℕ → Y, (∀ n, y n ∈ S (φ n)) →
      ∀ᶠ n in atTop, P (φ n) (y n)) :
    ∀ᶠ n in atTop, ∀ y ∈ S n, P n y := by
  by_contra hn
  obtain ⟨φ,hφ,hh⟩ := extraction_forall_of_frequently
    (P := fun _ n => ¬ ∀ y ∈ S n, P n y) (fun _ => not_eventually.mp hn)
  push Not at hh
  choose y hy hbad using hh
  obtain ⟨n,hn'⟩ := (h φ hφ y hy).exists
  exact hbad n hn'

/-- Sequence-by-sequence asymptotics on each branch give the required uniform
estimates, even if the clock crosses the cutoff infinitely often. -/
theorem windowExpansion_of_sequences {hd : 0 ≤ d} (ht : ∀ n, 0 < T n)
    (hk : ∀ n, 0 < κ n)
    (hflat : Mixing T κ → ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ y : ℕ → Y,
      (∀ n, y n ∈ S (φ n)) → (∀ n, Δ < 0 ∨ Δ+ν/2 < κ (φ n)) →
      Tendsto (fun n => U (φ n) (y n) - Φ) atTop (𝓝 0))
    (hreturn : Mixing T κ → 0 ≤ Δ → ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ y : ℕ → Y,
      (∀ n, y n ∈ S (φ n)) → (∀ n, κ (φ n) ≤ Δ+ν/2) →
      Tendsto (fun n => (U (φ n) (y n) - Φ -
        forwardKernel ν 0 (Δ+ν) (κ (φ n)) hd * b (y n) ^ 2 *
        returnScale Δ (T (φ n)) (κ (φ n))) / (1+returnScale Δ (T (φ n)) (κ (φ n))))
        atTop (𝓝 0)) : WindowExpansion ν Δ hd T κ S U Φ b := by
  intro hm ε he
  have h₁ : ∀ᶠ n in atTop, ∀ y ∈ {y ∈ S n | Δ < 0 ∨ Δ+ν/2 < κ n},
      |U n y - Φ| ≤ ε := by
    apply uniform_of_sequences
    intro φ hφ y hy
    have h := hflat hm φ hφ y (fun n => (hy n).1) (fun n => (hy n).2)
    filter_upwards [Metric.tendsto_nhds.mp h ε he] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact hn.le
  have h₂ : ∀ᶠ n in atTop, ∀ y ∈ {y ∈ S n | 0 ≤ Δ ∧ κ n ≤ Δ+ν/2},
      |U n y - Φ - forwardKernel ν 0 (Δ+ν) (κ n) hd * b y ^ 2 *
        returnScale Δ (T n) (κ n)| ≤ ε * (1 + returnScale Δ (T n) (κ n)) := by
    apply uniform_of_sequences
    intro φ hφ y hy
    have hΔ := (hy 0).2.1
    have h := hreturn hm hΔ φ hφ y (fun n => (hy n).1) (fun n => (hy n).2.2)
    filter_upwards [Metric.tendsto_nhds.mp h ε he] with n hn
    have hp := add_pos zero_lt_one (returnScale_pos hΔ (ht (φ n)) (hk (φ n)))
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hp, div_lt_iff₀ hp] at hn
    exact hn.le
  filter_upwards [h₁,h₂] with n ha hb
  exact fun y hy => ⟨fun h => ha y ⟨hy,h⟩, fun h h' => hb y ⟨hy,h,h'⟩⟩

/-- Theorem 1 as a deduction from Sections 3–7. The obstruction and the
nonzero mode need only come from one subfamily W of admissible data. -/
theorem sharp_boundary {hd : 0 ≤ d} (hν : 0 < ν) (hT : Tendsto T atTop atTop)
    (ht : ∀ n, 0 < T n) (hk : ∀ n, 0 < κ n)
    (hex : WindowExpansion ν Δ hd T κ S U Φ b)
    (hb : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ y ∈ S n, b y ^ 2 ≤ B)
    (ho : BoundedMixingObstruction T κ W U Φ)
    (hsub : ∀ᶠ n in atTop, W n ⊆ S n)
    (hw : 0 ≤ Δ → ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, ∃ y ∈ W n, a ≤ b y ^ 2) :
    Forgets S U Φ ↔ SharpCondition Δ T κ := by
  refine ⟨fun hf => ?_, forgets_of_sharp hν hT ht hk hex hb⟩
  apply sharp_of_forgets hν hT ht hk hex ho
  · intro hΔ
    obtain ⟨a,ha,hseed⟩ := hw hΔ
    refine ⟨a,ha,?_⟩
    filter_upwards [hseed,hsub] with n hn hs
    obtain ⟨y,hy,hy'⟩ := hn
    exact ⟨y,⟨hy,hs hy⟩,hy'⟩
  · intro ε he
    filter_upwards [hf ε he,hsub] with n hn hs
    exact fun y hy => hn y (hs hy)

theorem sharp_boundary_sup {hd : 0 ≤ d} (hν : 0 < ν) (hT : Tendsto T atTop atTop)
    (ht : ∀ n, 0 < T n) (hk : ∀ n, 0 < κ n)
    (hex : WindowExpansion ν Δ hd T κ S U Φ b)
    (hb : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ y ∈ S n, b y ^ 2 ≤ B)
    (ho : BoundedMixingObstruction T κ W U Φ)
    (hsub : ∀ᶠ n in atTop, W n ⊆ S n)
    (hw : 0 ≤ Δ → ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, ∃ y ∈ W n, a ≤ b y ^ 2)
    (hne : ∀ᶠ n in atTop, (S n).Nonempty)
    (hbd : ∀ᶠ n in atTop, BddAbove ((fun y => |U n y - Φ|) '' S n)) :
    Tendsto (discrepancy S U Φ) atTop (𝓝 0) ↔ SharpCondition Δ T κ :=
  (forgets_iff_discrepancy hne hbd).symm.trans (sharp_boundary hν hT ht hk hex hb ho hsub hw)

end
end PlacementProofs
