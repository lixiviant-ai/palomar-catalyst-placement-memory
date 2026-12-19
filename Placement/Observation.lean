module
public import Placement.PublicUnique
public import Placement.Claims

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs

/-- The two estimates are combined pointwise because a schedule can cross
the rate cutoff infinitely many times. -/
private theorem both_branches {A B : ℕ → ℝ} {P : ℕ → Prop} [DecidablePred P]
    (ha : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → (∀ i, P (φ i)) → Tendsto (A ∘ φ) atTop (𝓝 0))
    (hb : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → (∀ i, ¬P (φ i)) → Tendsto (B ∘ φ) atTop (𝓝 0)) :
    Tendsto (fun i => if P i then A i else B i) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  by_cases h : ∃ᶠ i in atTop, P (φ i)
  · obtain ⟨j,hj,hp⟩ := extraction_of_frequently_atTop h
    refine ⟨j,(ha (φ ∘ j) (hφ.comp hj.tendsto_atTop) hp).congr fun i => ?_⟩
    simp only [Function.comp_apply,ite_eq_left (hp i)]
  · obtain ⟨j,hj,hp⟩ := extraction_of_frequently_atTop (not_frequently.mp h).frequently
    refine ⟨j,(hb (φ ∘ j) (hφ.comp hj.tendsto_atTop) hp).congr fun i => ?_⟩
    simp only [Function.comp_apply,ite_eq_right (hp i)]

namespace Tracks
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : System Ω} {R : HeatFlow V} (s : Tracks R)

theorem mixed {τ : ℕ → ℝ} {z : ℝ}
    (ht : Tendsto (fun i => τ i-s.T i) atTop (𝓝 z)) :
    Tendsto (fun i => if V.ν ≤ V.x ∧ s.k i ≤ V.x-V.ν+V.ν/2 then
      (s.U i (τ i) - (base V z+s.shiftReturn i z))/(1+s.rho i)
      else s.U i (τ i)-base V z) atTop (𝓝 0) ∧
    Tendsto (fun i => if V.ν ≤ V.x ∧ s.k i ≤ V.x-V.ν+V.ν/2 then
      (s.fixedReading i (τ i) - exp (-V.x*z)*(base V z+s.shiftReturn i z))/(1+s.rho i)
      else s.fixedReading i (τ i)-exp (-V.x*z)*base V z) atTop (𝓝 0) := by
  constructor
  · apply both_branches
    · intro φ hφ hk
      have hh := ((s.pick φ hφ).laws (stop := τ ∘ φ)
        (ht.comp hφ)).2.1 (hk 0).1 (fun i => (hk i).2)
      simpa only [sub_add_eq_sub_sub] using! hh
    · intro φ hφ hk
      exact ((s.pick φ hφ).laws (stop := τ ∘ φ)
        (ht.comp hφ)).2.2.1 (fun i => by
          simpa only [not_and_or,not_le] using! hk i)
  · apply both_branches
    · intro φ hφ hk
      exact (s.pick φ hφ).fixed_return (stop := τ ∘ φ)
        (ht.comp hφ) (hk 0).1 (fun i => (hk i).2)
    · intro φ hφ hk
      exact (s.pick φ hφ).fixed_flat (stop := τ ∘ φ)
        (ht.comp hφ) (fun i => by
          simpa only [not_and_or,not_le] using! hk i)

end Tracks

open CatalystPlacement
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {V : Vessel Ω} {H : Heat V}

/-- A continuation retains the original seed time and agrees with the
supplied trial throughout its recorded interval. Values after that interval
are constrained by the very same evolution equations. -/
structure Continuation (b : Trials H) (w : ℕ → (Ω → ℝ) × ℝ) (u : ℕ → CatalystPlacement.Fields Ω) :
    Prop where
  agrees : ∀ i t, t ∈ Icc 0 (b.T i) →
    (u i).a t = (b.u i (w i)).a t ∧ (u i).b t = (b.u i (w i)).b t ∧
    (u i).c t = (b.u i (w i)).c t
  path : ∀ i U, 0 < U → WindowPath (flow H) (b.T i) U (b.k i) (w i)
    ⟨(u i).a,(u i).b,(u i).c⟩

variable {b : Trials H} {w : ℕ → (Ω → ℝ) × ℝ} {u : ℕ → CatalystPlacement.Fields Ω}

theorem continuation_exists [NormalSpace Ω] [V.μ.WeaklyRegular]
    (b : Trials H) (w : ℕ → (Ω → ℝ) × ℝ)
    (hL : ∀ v w, HasDerivWithinAt (fun r => H.S r v) w (Ici 0) 0 → H.L v = w)
    {D : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)} {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ r > 0, HasDerivAt H.S (D r) r) (hD : ∀ r > 0, ‖D r‖ ≤ K/r)
    (hw : ∀ i, w i ∈ seeds V (b.T i)) :
    ∃ u, Continuation b w u := by
  let : (system H).μ.WeaklyRegular := inferInstanceAs (V.μ.WeaklyRegular)
  let : Measure.IsOpenPosMeasure (system H).μ := V.support
  have hi (i : ℕ) (z : Ω) : 0 ≤ 1+(w i).2*V.ψ z := by
    rcases le_total 0 (V.ψ z) with he|he
    · exact add_nonneg zero_le_one (mul_nonneg (hw i).2.1.le he)
    exact (V.initial z).trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right (hw i).2.2 he))
  let hs : HeatSmooth (flow H) := ⟨D,K,hK,hd,hD⟩
  choose f hf using fun i => LocalMild.global_window hs (extensionOp H) (w := w i)
    hL (b.rate i) (hw i) (hi i)
  refine ⟨fun i => ⟨(f i).a,(f i).b,(f i).c⟩,?_,hf⟩
  intro i t ht
  have h := (hf i _ (b.time i)).unique
    (solution_classical (b.rate i) (hw i) (b.solves i _ (hw i))).window
    (extensionOp H) (b.rate i) (hw i) ht
  exact ⟨h.2.1,h.2.2,h.1⟩

namespace Continuation

theorem unique {v : ℕ → CatalystPlacement.Fields Ω}
    (h : Continuation b w u) (h' : Continuation b w v) (hw : ∀ i, w i ∈ seeds V (b.T i))
    (i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (u i).a t = (v i).a t ∧ (u i).b t = (v i).b t ∧ (u i).c t = (v i).c t := by
  have hp : 0 < t+1 := by linarith
  have he := (h.path i _ hp).unique (h'.path i _ hp) (extensionOp H) (b.rate i) (hw i)
    (show t ∈ Icc 0 (t+1) from ⟨ht,by linarith⟩)
  exact ⟨he.2.1,he.2.2,he.1⟩

def tracks (h : Continuation b w u) (hw : ∀ i, w i ∈ seeds V (b.T i))
    (hm : Tendsto (fun i => b.k i*b.T i) atTop atTop) : Tracks (flow H) where
  E := extensionOp H
  T := b.T
  k := b.k
  w := w
  u i := ⟨(u i).a,(u i).b,(u i).c⟩
  seed := hw
  time := b.time
  rate := b.rate
  grows := b.grows
  mixing := hm
  path := h.path


end Continuation

namespace Observation

/-- A detector takes the minimum or the average of the measured field. -/
def minimum (u : ℕ → CatalystPlacement.Fields Ω) (i : ℕ) (t : ℝ) :=
  ⨅ x, (u i).c t x

def mean (V : Vessel Ω) (u : ℕ → CatalystPlacement.Fields Ω) (i : ℕ) (t : ℝ) :=
  ∫ x, (u i).c t x ∂V.μ

/-- Both readings use the same measured field at time t. The exponential
factor uses either the detection time t or the prescribed center b.T i. -/
def read (V : Vessel Ω) (u : ℕ → CatalystPlacement.Fields Ω) (i : ℕ) (t d : ℝ) :=
  exp (V.x*d) * ∫ x, (u i).a t x * V.ψ x ∂V.μ

def correction (b : Trials H) (w : ℕ → (Ω → ℝ) × ℝ) (i : ℕ) (z : ℝ) :=
  exp ((V.x-b.k i)*z) * forwardKernel V.ν z V.x (b.k i) (sub_nonneg.mpr V.order) *
    (∫ x, (w i).1 x * V.ψ x ∂V.μ)^2 * scale (V.x-V.ν) (b.T i) (b.k i)

def prediction (b : Trials H) (w : ℕ → (Ω → ℝ) × ℝ) (f : ℝ → ℝ × ℝ) (i : ℕ) (z : ℝ) :=
  if V.ν ≤ V.x ∧ b.k i ≤ V.x-V.ν+V.ν/2 then (f z).1+correction b w i z else (f z).1

def normalizer (b : Trials H) (i : ℕ) :=
  if V.ν ≤ V.x ∧ b.k i ≤ V.x-V.ν+V.ν/2 then 1+scale (V.x-V.ν) (b.T i) (b.k i) else 1

def Readings (b : Trials H) (w : ℕ → (Ω → ℝ) × ℝ) (u : ℕ → CatalystPlacement.Fields Ω)
    (f : ℝ → ℝ × ℝ) (τ : ℕ → ℝ) (z : ℝ) : Prop :=
  Tendsto (fun i => (read V u i (τ i) (τ i) - prediction b w f i z)/normalizer b i)
    atTop (𝓝 0) ∧
  Tendsto (fun i => (read V u i (τ i) (b.T i) - exp (-V.x*z)*prediction b w f i z)/
    normalizer b i) atTop (𝓝 0)

def Crossing (b : Trials H) (w : ℕ → (Ω → ℝ) × ℝ) (u : ℕ → CatalystPlacement.Fields Ω)
    (f : ℝ → ℝ × ℝ) (θ : ℝ) (d : ℕ → ℝ → ℝ) : Prop :=
  let τ := fun i => crossingTime θ (d i)
  let z := thresholdShift V.ν θ
  (∀ᶠ i in atTop, IsLeast {t ∈ Ici (0:ℝ) | θ ≤ d i t} (τ i) ∧ d i (τ i) = θ) ∧
  Tendsto (fun i => τ i - b.T i) atTop (𝓝 z) ∧
  TendstoUniformly (fun i => ⇑((u i).c (τ i))) (fun _ => θ) atTop ∧
  Readings b w u f τ z

variable {f : ℝ → ℝ × ℝ} {θ : ℝ}

theorem scheduled (h : Continuation b w u) (hw : ∀ i, w i ∈ seeds V (b.T i))
    (hm : Tendsto (fun i => b.k i*b.T i) atTop atTop)
    (hf : Reference V.ν (V.y-V.x) f) {τ : ℕ → ℝ} {z : ℝ}
    (ht : Tendsto (fun i => τ i-b.T i) atTop (𝓝 z)) :
    Readings b w u f τ z := by
  rw [reference_unique V.growth (sub_nonneg.mpr V.order) hf.2 hf.1]
  have hh := (h.tracks hw hm).mixed (τ := τ) ht
  constructor
  · refine hh.1.congr fun i => ?_
    change (if V.ν ≤ V.x ∧ b.k i ≤ V.x-V.ν+V.ν/2 then _ else _) = _
    unfold prediction normalizer
    split
    · rfl
    rw [div_one]
    rfl
  · refine hh.2.congr fun i => ?_
    change (if V.ν ≤ V.x ∧ b.k i ≤ V.x-V.ν+V.ν/2 then _ else _) = _
    unfold prediction normalizer
    split
    · rfl
    rw [div_one]
    rfl

theorem crossing (h : Continuation b w u) (hw : ∀ i, w i ∈ seeds V (b.T i))
    (hm : Tendsto (fun i => b.k i*b.T i) atTop atTop)
    (hf : Reference V.ν (V.y-V.x) f) (hθ : θ ∈ Ioo 0 1)
    {d : ℕ → ℝ → ℝ} (hd : d = minimum u ∨ d = mean V u) :
    Crossing b w u f θ d := by
  let s := h.tracks hw hm
  have hc : d = s.minimum ∨ d = s.mean := by
    rcases hd with hh|hh
    · exact Or.inl hh
    right
    rw [hh]
    funext i t
    unfold Tracks.mean
    rw [average_eq]
    rfl
  obtain ⟨hh,hτ,hl⟩ := s.threshold hθ hc
  refine ⟨hh,hτ,?_,scheduled h hw hm hf hτ⟩
  have hx := hl.2.2.2
  rw [gate_inverse (system H).growth hθ] at hx
  exact hx

/-- At half activation the two normalizations give the same leading
terms as the original observation, on each branch of the error scale. -/
theorem half (h : Continuation b w u) (hw : ∀ i, w i ∈ seeds V (b.T i))
    (hm : Tendsto (fun i => b.k i*b.T i) atTop atTop)
    {d : ℕ → ℝ → ℝ} (hd : d = minimum u ∨ d = mean V u) :
    let τ := fun i => crossingTime (1/2) (d i)
    Tendsto (fun i => (read V u i (τ i) (τ i) - output b i (w i))/normalizer b i)
      atTop (𝓝 0) ∧
    Tendsto (fun i => (read V u i (τ i) (b.T i) - output b i (w i))/normalizer b i)
      atTop (𝓝 0) := by
  intro τ
  obtain ⟨g,hg,_⟩ := reference_exists V.growth (sub_nonneg.mpr V.order)
  have hx : Readings b w u g τ 0 := by
    have hy := (crossing h hw hm hg (by norm_num : (1/2:ℝ) ∈ Ioo 0 1) hd).2.2.2
    simpa only [half_shift] using hy
  have hy := scheduled h hw hm hg (τ := b.T) (z := 0) (by simp)
  have he (i) : read V u i (b.T i) (b.T i) = output b i (w i) := by
    unfold read output
    rw [(h.agrees i _ (right_mem_Icc.mpr (b.time i).le)).1]
  have h₁ := hx.1.sub hy.1
  have h₂ := hx.2.sub hy.2
  simp only [he,sub_self,← sub_div,sub_sub_sub_cancel_right] at h₁ h₂
  exact ⟨h₁,h₂⟩

end Observation

/-- Both first crossing asymptotics on the same continuation of the
recorded trials, without restricting how rates vary along the sequence. -/
theorem observation_result [NormalSpace Ω] [V.μ.WeaklyRegular]
    (b : Trials H) (w : ℕ → (Ω → ℝ) × ℝ)
    (hL : ∀ v w, HasDerivWithinAt (fun r => H.S r v) w (Ici 0) 0 → H.L v = w)
    {D : ℝ → C(Ω,ℝ) →L[ℝ] C(Ω,ℝ)} {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ r > 0, HasDerivAt H.S (D r) r) (hD : ∀ r > 0, ‖D r‖ ≤ K/r)
    (hw : ∀ i, w i ∈ seeds V (b.T i))
    (hm : Tendsto (fun i => b.k i*b.T i) atTop atTop)
    {f : ℝ → ℝ × ℝ} (hf : Reference V.ν (V.y-V.x) f)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    ∃ u, Continuation b w u ∧
      Observation.Crossing b w u f θ (Observation.minimum u) ∧
      Observation.Crossing b w u f θ (Observation.mean V u) := by
  obtain ⟨u,h⟩ := continuation_exists b w hL hK hd hD hw
  exact ⟨u,h,Observation.crossing h hw hm hf hθ (Or.inl rfl),
    Observation.crossing h hw hm hf hθ (Or.inr rfl)⟩

end PlacementProofs
end
