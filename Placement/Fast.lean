module
public import Placement.Return
public import Placement.Boundary

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology

noncomputable section
namespace PlacementProofs

/-- A single lower bound covers both Δ=0 and Δ>0. -/
theorem bounded_scale_lower {Δ T k L : ℝ} (hd : 0 ≤ Δ) (ht : 0 < T)
    (hk : 0 < k) (hl : k*T ≤ L) :
    T*exp (-2*L) ≤ returnScale Δ T k := by
  have hp : 0 < Δ+k := by positivity
  unfold returnScale
  rw [le_div_iff₀ hp, mul_sub, mul_one, ← exp_add,
    show Δ*T-k*T + -((Δ+k)*T) = -2*(k*T) by ring]
  have h₁ := mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (show -2*L ≤ -2*(k*T) by linarith)) (mul_nonneg ht.le hp.le)
  have h₂ := mul_le_mul_of_nonneg_right (add_one_le_exp ((Δ+k)*T))
    (exp_pos (-2*(k*T))).le
  rw [← exp_add, show (Δ+k)*T + -2*(k*T) = Δ*T-k*T by ring] at h₂
  linarith

theorem bounded_scale_diverges {Δ L : ℝ} {T k : ℕ → ℝ} (hd : 0 ≤ Δ)
    (hT : Tendsto T atTop atTop) (ht : ∀ n, 0 < T n) (hk : ∀ n, 0 < k n)
    (hl : ∀ n, k n*T n ≤ L) :
    Tendsto (fun n => returnScale Δ (T n) (k n)) atTop atTop :=
  tendsto_atTop_mono (fun n => bounded_scale_lower hd (ht n) (hk n) (hl n))
    (hT.atTop_mul_const (exp_pos _))

theorem bounded_rate_zero {L : ℝ} {T k : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (ht : ∀ n, 0 < T n) (hk : ∀ n, 0 < k n) (hl : ∀ n, k n*T n ≤ L) :
    Tendsto k atTop (𝓝 0) :=
  squeeze_zero (fun n => (hk n).le) (fun n => (le_div_iff₀ (ht n)).mpr (hl n))
    (tendsto_const_nhds.div_atTop hT)

theorem finiteReturn_scale (x b T η : ℝ) (Z p q : ℝ → ℝ) (M : ℝ → ℝ × ℝ) :
    finiteReturn x b T (fun r => η*Z r) p q (fun r => η • M r) =
      η^2*finiteReturn x b T Z p q M := by
  unfold finiteReturn
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun r => by
    simp [returnTerm,reaction]
    ring

/-- Local estimates needed from the bounded-mixing PDE. Time r is counted
backward from observation. Z and M are the first catalyst harmonic after
removing diffusion, and the deposited mean after division by m_T, both
further divided by η. Thus the two linear profile errors allowed here are
quadratic before division by η. The observation residual is cubic at the
return scale, up to ε which can be made arbitrarily small at each fixed η. -/
structure FastSample (ν Δ d T k η C H ε excess : ℝ) where
  A : ℝ → ℝ
  Z : ℝ → ℝ
  M : ℝ → ℝ × ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  acont : Continuous A
  arange : ∀ r ≥ 0, A r ∈ Icc 0 1
  adj : Adjoint A p q d
  cont : ContinuousOn Z (Ioc 0 T) ∧ ContinuousOn M (Ioc 0 T)
  bound : ∀ r ∈ Ioc 0 T, |Z r| ≤ C ∧ amplitude (M r) ≤ C
  catalyst : ∀ r ∈ Ioc 0 H, |A r-gate ν (0-r)| ≤ C*η^2+ε
  harmonic : ∀ r ∈ Ioc 0 H, |Z r-gate ν (0-r)*(1-gate ν (0-r))| ≤ C*η+ε
  mean : ∀ r ∈ Ioc 0 H,
    dist (M r) (reactionFlow (exposure ν (0-r)) (reaction (1,0))) ≤ C*η+ε
  residual : |excess / returnScale Δ T k -
    finiteReturn (ν+Δ) k T (fun r => η*Z r) p q (fun r => η • M r)| ≤ C*η^3+ε*η^2

/-- On a diagonal where η and ε vanish and the final windows grow, the
rescaled excess has the strictly positive second-order coefficient K(0).
The sequence can be taken arbitrarily far out at each fixed bias. -/
theorem fast_diagonal {ν Δ d C : ℝ} {T k η H ε U : ℕ → ℝ}
    (hν : 0 < ν) (hd : 0 ≤ d) (hΔ : 0 ≤ Δ) (hC : 1 ≤ C)
    (hT : Tendsto T atTop atTop) (hk : Tendsto k atTop (𝓝 0))
    (hb : ∀ n, k n ∈ Icc 0 (ν+Δ-ν/2)) (hp : ∀ n, 0 < η n)
    (hη : Tendsto η atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (hH : Tendsto H atTop atTop)
    (S : ∀ n, FastSample ν Δ d (T n) (k n) (η n) C (H n) (ε n) (U n)) :
    Tendsto (fun n => U n / returnScale Δ (T n) (k n) / (η n)^2)
      atTop (𝓝 (forwardKernel ν 0 (ν+Δ) 0 hd)) := by
  have herr : Tendsto (fun n => C*η n+ε n) atTop (𝓝 0) := by
    simpa using (hη.const_mul C).add hε
  have herr' : Tendsto (fun n => C*η n^2+ε n) atTop (𝓝 0) := by
    simpa using ((hη.pow 2).const_mul C).add hε
  let F := fun n => finiteReturn (ν+Δ) (k n) (T n) (S n).Z (S n).p (S n).q (S n).M
  have ha (r : ℝ) (hr : 0 < r) :
      Tendsto (fun n => (S n).A r) atTop (𝓝 (gate ν (0-r))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ herr'
    filter_upwards [hH.eventually (eventually_ge_atTop r)] with n hn
    rw [Real.dist_eq]
    exact (S n).catalyst r ⟨hr,hn⟩
  have hz (r : ℝ) (hr : 0 < r) :
      Tendsto (fun n => (S n).Z r - 1*(gate ν (0-r)*(1-gate ν (0-r)))) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ herr
    filter_upwards [hH.eventually (eventually_ge_atTop r)] with n hn
    rw [Real.dist_eq,sub_zero,one_mul]
    exact (S n).harmonic r ⟨hr,hn⟩
  have hm (r : ℝ) (hr : 0 < r) :
      Tendsto (fun n => (S n).M r - (1:ℝ) • reactionFlow
        (exposure ν (0-r)) (reaction (1,0))) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ herr
    filter_upwards [hH.eventually (eventually_ge_atTop r)] with n hn
    rw [one_smul,dist_zero_right,← dist_eq_norm]
    exact (S n).mean r ⟨hr,hn⟩
  have hl := return_limit (f := fun _ => 1) (g := fun _ => 1)
    (Z := fun n => (S n).Z) (M := fun n => (S n).M) (A := fun n => (S n).A)
    (p := fun n => (S n).p) (q := fun n => (S n).q) (s := 0)
    hν hd (half_pos hν) hT hb (fun _ => by simpa using hC)
    (fun n => (S n).acont) (fun n => (S n).arange) ha
    (fun n => (S n).adj) (fun n => (S n).cont) (fun n => (S n).bound) hz hm
  have hK := (forwardKernel_continuousAt (x := ν+Δ) 0 hν hd (by linarith : (0:ℝ)<ν+Δ)
    ).tendsto.comp hk
  have hF : Tendsto F atTop (𝓝 (forwardKernel ν 0 (ν+Δ) 0 hd)) := by
    simpa [F,Function.comp_def] using hl.add hK
  have hf : Tendsto (fun n => U n / returnScale Δ (T n) (k n) / η n^2 - F n)
      atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) herr
    have he := (S n).residual
    rw [finiteReturn_scale] at he
    rw [Real.dist_eq,sub_zero,div_sub' (pow_ne_zero 2 (hp n).ne'),abs_div,
      abs_of_pos (pow_pos (hp n) 2), div_le_iff₀ (pow_pos (hp n) 2)]
    unfold F
    convert he using 1
    ring
  simpa using hf.add hF

/-- Order of quantifiers for the forcing and remainder estimates. For each
fixed positive bias and final window the error tolerance is arbitrary. The
constant C multiplying the powers of η is independent of the window. -/
def FastInputs (ν Δ d C : ℝ) (T k : ℕ → ℝ) (U : ℝ → ℕ → ℝ) : Prop :=
  ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ H > 0, ∀ ε > 0, ∀ᶠ n in atTop,
    Nonempty (FastSample ν Δ d (T n) (k n) η C H ε (U η n))

variable {ν Δ d C L : ℝ} {T k : ℕ → ℝ} {U : ℝ → ℕ → ℝ}

/-- The second-order coefficient in the iterated limit. A diagonal argument
permits the starting index in each estimate to depend on the fixed bias. -/
theorem fast_quadratic (hν : 0 < ν) (hd : 0 ≤ d) (hΔ : 0 ≤ Δ) (hC : 1 ≤ C)
    (hT : Tendsto T atTop atTop) (ht : ∀ n, 0 < T n) (hk : ∀ n, 0 < k n)
    (hl : ∀ n, k n*T n ≤ L) (h : FastInputs ν Δ d C T k U) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      |U η n / returnScale Δ (T n) (k n) / η^2 - forwardKernel ν 0 (ν+Δ) 0 hd| < δ := by
  have hk0 := bounded_rate_zero hT ht hk hl
  have hb := hk0.eventually (gt_mem_nhds (show 0 < ν+Δ-ν/2 by linarith))
  by_contra hbad
  obtain ⟨η,hη,hbad'⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp hbad).and_eventually (h.and self_mem_nhdsWithin))
  have hp (j : ℕ) : 0 < η j := (hbad' j).2.2
  have choose_bad (j : ℕ) : ∃ n : ℕ, j ≤ n ∧ k n ∈ Icc 0 (ν+Δ-ν/2) ∧
      Nonempty (FastSample ν Δ d (T n) (k n) (η j) C (j+1) (η j) (U (η j) n)) ∧
      ¬ |U (η j) n / returnScale Δ (T n) (k n) / η j^2 - forwardKernel ν 0 (ν+Δ) 0 hd| < δ := by
    have hs := (hbad' j).2.1 (j+1) (by positivity) (η j) (hp j)
    obtain ⟨n,hfail,hjn,hbn,hsn⟩ := ((not_eventually.mp (hbad' j).1).and_eventually
      ((eventually_ge_atTop j).and (hb.and hs))).exists
    exact ⟨n,hjn,⟨(hk n).le,hbn.le⟩,hsn,hfail⟩
  choose m hm using choose_bad
  have hm' : Tendsto m atTop atTop := tendsto_atTop_mono (fun j => (hm j).1) tendsto_id
  have hη' : Tendsto η atTop (𝓝 0) := hη.mono_right nhdsWithin_le_nhds
  have H := fast_diagonal (U := fun j => U (η j) (m j)) (H := fun j => (j:ℝ)+1)
    hν hd hΔ hC (hT.comp hm') (hk0.comp hm') (fun j => (hm j).2.1) hp hη' hη'
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    (fun j => (hm j).2.2.1.some)
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp H δ hδ).exists
  exact (hm j).2.2.2 (by rw [Real.dist_eq] at hj; exact hj)

/-- Every sufficiently small fixed positive bias gives diverging excess.
The bias is fixed before the large-time limit is taken. -/
theorem fast_separation (hν : 0 < ν) (hd : 0 ≤ d) (hΔ : 0 ≤ Δ) (hC : 1 ≤ C)
    (hT : Tendsto T atTop atTop) (ht : ∀ n, 0 < T n) (hk : ∀ n, 0 < k n)
    (hl : ∀ n, k n*T n ≤ L) (h : FastInputs ν Δ d C T k U) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), Tendsto (U η) atTop atTop := by
  let K := forwardKernel ν 0 (ν+Δ) 0 hd
  have hK : 0 < K := forwardKernel_pos 0 hν hd (by linarith)
  filter_upwards [fast_quadratic hν hd hΔ hC hT ht hk hl h (half_pos hK),
    self_mem_nhdsWithin] with η he hp
  have hη : 0 < η := hp
  have hscale := bounded_scale_diverges hΔ hT ht hk hl
  apply tendsto_atTop_mono' atTop _ (hscale.const_mul_atTop (show 0 < K/2*η^2 by positivity))
  filter_upwards [he] with n hn
  have hn' : K/2 ≤ U η n / returnScale Δ (T n) (k n) / η^2 := by
    unfold K at *
    linarith [(abs_lt.mp hn).1]
  exact (le_div_iff₀ (returnScale_pos hΔ (ht n) (hk n))).mp
    ((le_div_iff₀ (pow_pos hη 2)).mp hn')

/-- Interface to the bounded-mixing obstruction in the sharp boundary theorem. -/
theorem fast_obstruction {Y : Type*} {W : ℕ → Set Y} {V : ℕ → Y → ℝ} {Φ : ℝ}
    (hν : 0 < ν) (hd : 0 ≤ d) (hΔ : 0 ≤ Δ)
    (hT : Tendsto T atTop atTop) (ht : ∀ n, 0 < T n) (hk : ∀ n, 0 < k n)
    (h : ∀ (M : ℝ) (φ : ℕ → ℕ), StrictMono φ → (∀ n, k (φ n)*T (φ n) ≤ M) →
      ∃ C : ℝ, 1 ≤ C ∧ ∃ y : ℝ → ℕ → Y,
      (∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, y η n ∈ W (φ n)) ∧
      FastInputs ν Δ d C (T ∘ φ) (k ∘ φ) (fun η n => V (φ n) (y η n)-Φ)) :
    BoundedMixingObstruction T k W V Φ := by
  intro M φ hφ hM
  obtain ⟨C,hC,y,hy,hs⟩ := h M φ hφ hM
  have hsep := fast_separation hν hd hΔ hC (hT.comp hφ.tendsto_atTop)
    (fun n => ht (φ n)) (fun n => hk (φ n)) hM hs
  obtain ⟨η,hη,hm⟩ := (hsep.and hy).exists
  refine ⟨1,zero_lt_one,Eventually.frequently ?_⟩
  filter_upwards [hm,hη.eventually (eventually_ge_atTop 1)] with n hn he
  exact ⟨y η n,hn,he.trans (le_abs_self _)⟩

end PlacementProofs
end

