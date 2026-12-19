module
public import Placement.Kernel
public import Mathlib.Analysis.ODE.ExistUnique

@[expose] public section

open Real MeasureTheory Set Filter Metric
open scoped Topology NNReal

noncomputable section
namespace PlacementProofs

private abbrev PairR := ℝ × ℝ

/-- A time-uniform Lipschitz bound and a zero equilibrium give a common
existence time for all initial data by scaling the Picard ball. -/
private theorem local_pair {F : ℝ → PairR → PairR} {K : ℝ≥0}
    (hk : 0 < (K : ℝ)) (hl : ∀ t, LipschitzWith K (F t))
    (hc : ∀ x, Continuous (fun t => F t x)) (hz : ∀ t, F t 0 = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s : ℝ) (w : PairR), ∃ f : ℝ → PairR,
      f s = w ∧ ∀ t ∈ Icc (s-δ) (s+δ), HasDerivAt f (F t (f t)) t := by
  let δ := 1/(4*(K : ℝ))
  have hp : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hp, fun s w => ?_⟩
  let t₀ : Icc (s-2*δ) (s+2*δ) := ⟨s, by constructor <;> linarith⟩
  have pl : IsPicardLindelof F t₀ w ‖w‖₊ 0 (K*(2*‖w‖₊)) K := by
    refine ⟨fun t _ => (hl t).lipschitzOnWith, fun x _ => (hc x).continuousOn, ?_, ?_⟩
    · intro t _ x hx
      have h := (hl t).dist_le_mul x 0
      rw [hz, dist_zero_right, dist_zero_right] at h
      have h' : ‖x‖ ≤ 2*‖w‖ := by
        have he : dist x w ≤ ‖w‖ := hx
        linarith [dist_triangle x w 0, dist_zero_right x, dist_zero_right w]
      simp only [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnnorm]
      exact h.trans (mul_le_mul_of_nonneg_left h' hk.le)
    · simp only [t₀, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnnorm, NNReal.coe_zero, sub_zero]
      rw [show s+2*δ-s = 2*δ by ring, show s-(s-2*δ) = 2*δ by ring, max_self]
      unfold δ
      apply le_of_eq
      field_simp
      ring
  obtain ⟨f,hf,hd⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨f,hf,fun t ht => ?_⟩
  rcases ht with ⟨ht,hu⟩
  exact (hd t ⟨by linarith, by linarith⟩).hasDerivAt
    (Icc_mem_nhds (by linarith) (by linarith))

private theorem glue_pair {F : ℝ → PairR → PairR} {f g : ℝ → PairR}
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (F t (f t)) t)
    (hg : ∀ t ∈ Icc b c, HasDerivAt g (F t (g t)) t) (he : f b = g b) :
    ∀ t ∈ Icc a c, HasDerivAt (fun u => if u ≤ b then f u else g u)
      (F t (if t ≤ b then f t else g t)) t := by
  let h := fun u => if u ≤ b then f u else g u
  intro t ht
  rcases lt_trichotomy t b with e|e|e
  · rw [ite_eq_left e.le]
    apply (hf t ⟨ht.1,e.le⟩).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds e] with u hu using ite_eq_left hu.le
  · subst t
    rw [ite_eq_left le_rfl]
    have hl : HasDerivWithinAt h (F b (f b)) (Iic b) b :=
      (hf b ⟨hab,le_rfl⟩).hasDerivWithinAt.congr_of_mem (fun _ hu => ite_eq_left hu) le_rfl
    have hr : HasDerivWithinAt h (F b (f b)) (Ici b) b := by
      rw [he]
      apply (hg b ⟨le_rfl,hbc⟩).hasDerivWithinAt.congr_of_mem _ le_rfl
      intro u hu
      rcases (show b ≤ u from hu).eq_or_lt with rfl|hu
      · exact (ite_eq_left le_rfl).trans he
      · exact ite_eq_right hu.not_ge
    exact (hl.union hr).hasDerivAt (by simp)
  · rw [ite_eq_right e.not_ge]
    apply (hg t ⟨e.le,ht.2⟩).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds e] with u hu using ite_eq_right hu.not_ge

private theorem global_pair {F : ℝ → PairR → PairR} {K : ℝ≥0}
    (hk : 0 < (K : ℝ)) (hl : ∀ t, LipschitzWith K (F t))
    (hc : ∀ x, Continuous (fun t => F t x)) (hz : ∀ t, F t 0 = 0) (w : PairR) :
    ∃ f : ℝ → PairR, f 0 = w ∧ ∀ t ≥ 0, HasDerivAt f (F t (f t)) t := by
  obtain ⟨δ,hδ,hsol⟩ := local_pair hk hl hc hz
  have finiteSol (n : ℕ) : ∃ f : ℝ → PairR, f 0 = w ∧
      ∀ t ∈ Icc (-δ) (n*δ), HasDerivAt f (F t (f t)) t := by
    induction n with
    | zero =>
      obtain ⟨f,hf,hd⟩ := hsol 0 w
      refine ⟨f,hf, fun t ht => hd t ?_⟩
      simp at ht ⊢
      exact ⟨ht.1, ht.2.trans hδ.le⟩
    | succ n ih =>
      obtain ⟨f,hf,hd⟩ := ih
      obtain ⟨g,hg,hd'⟩ := hsol (n*δ) (f (n*δ))
      have hn : 0 ≤ n*δ := by positivity
      refine ⟨fun u => if u ≤ n*δ then f u else g u, (ite_eq_left hn).trans hf, ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      exact glue_pair (by linarith) (by linarith) hd
        (fun t ht => hd' t ⟨by linarith [ht.1], ht.2⟩) hg.symm
  choose f hf hd using finiteSol
  have N (t : ℝ) : ∃ n : ℕ, max t 0 < n * δ := by
    obtain ⟨n,hn⟩ := exists_nat_gt (max t 0 / δ)
    exact ⟨n,(div_lt_iff₀ hδ).mp hn⟩
  choose n hn using N
  let g := fun t => f (n t) t
  refine ⟨g,hf _,fun t ht => ?_⟩
  have hnt := max_lt_iff.mp (hn t)
  have heq : g =ᶠ[𝓝 t] f (n t) := by
    filter_upwards [Ioo_mem_nhds (show -δ < t by linarith) hnt.1] with r hr
    have hnr := max_lt_iff.mp (hn r)
    have h0 : (0:ℝ) ∈ Ioo (-δ) (min (n r * δ) (n t * δ)) :=
      ⟨by linarith, lt_min hnr.2 hnt.2⟩
    exact ODE_solution_unique_of_mem_Ioo (s := fun _ => univ)
      (fun u _ => (hl u).lipschitzOnWith) h0
      (fun u hu => ⟨hd (n r) u ⟨hu.1.le,(lt_min_iff.mp hu.2).1.le⟩, trivial⟩)
      (fun u hu => ⟨hd (n t) u ⟨hu.1.le,(lt_min_iff.mp hu.2).2.le⟩, trivial⟩)
      ((hf _).trans (hf _).symm) ⟨hr.1,lt_min hnr.1 hr.2⟩
  rw [heq.eq_of_nhds]
  exact (hd (n t) t ⟨by linarith,hnt.1.le⟩).congr_of_eventuallyEq heq

/-- The common two-component equation. The forward variable uses the physical
second component. In the backward row its sign is reversed. -/
def ModeSolution (a : ℝ → ℝ) (d : ℝ) (w : ℝ × ℝ) (f : ℝ → ℝ × ℝ) : Prop :=
  f 0 = w ∧ ∀ t ≥ 0, HasDerivAt f
    (-a t*((f t).1+(f t).2), a t*((f t).1-3*(f t).2)-d*(f t).2) t

private def rhs (a : ℝ → ℝ) (d t : ℝ) (x : PairR) : PairR :=
  (-a t*(x.1+x.2), a t*(x.1-3*x.2)-d*x.2)

private theorem rhs_lip {a : ℝ → ℝ} {d : ℝ} (ha : ∀ t, 0 ≤ a t ∧ a t ≤ 1)
    (hd : 0 ≤ d) (t : ℝ) : LipschitzWith ⟨4+d, by linarith⟩ (rhs a d t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let r := dist x y
  have h₁ : |x.1-y.1| ≤ r := by simp [r, Prod.dist_eq, Real.dist_eq]
  have h₂ : |x.2-y.2| ≤ r := by simp [r, Prod.dist_eq, Real.dist_eq]
  have hr : 0 ≤ r := dist_nonneg
  have hb (z : ℝ) (hz : |z| ≤ r) : |a t*z| ≤ r := by
    rw [abs_mul, abs_of_nonneg (ha t).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha t).2).trans hz
  have hu := abs_le.mp (hb _ h₁)
  have hv := abs_le.mp (hb _ h₂)
  have hw : |d*(x.2-y.2)| ≤ d*r := by
    rw [abs_mul,abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left h₂ hd
  change dist (rhs a d t x) (rhs a d t y) ≤ (4+d)*r
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  unfold rhs
  dsimp
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith [mul_nonneg hd hr, (abs_le.mp hw).1, (abs_le.mp hw).2]

theorem mode_exists {a : ℝ → ℝ} {d : ℝ} (ha : ∀ t, 0 ≤ a t ∧ a t ≤ 1)
    (hc : Continuous a) (hd : 0 ≤ d) (w : ℝ × ℝ) :
    ∃ f, ModeSolution a d w f := by
  exact global_pair (K := ⟨4+d, by linarith⟩) (by change (0:ℝ) < 4+d; linarith)
    (rhs_lip ha hd) (fun x => by unfold rhs; fun_prop) (fun t => by simp [rhs]) w

theorem mode_unique {a : ℝ → ℝ} {d : ℝ} {w : ℝ × ℝ} {f g : ℝ → ℝ × ℝ}
    (ha : ∀ t, 0 ≤ a t ∧ a t ≤ 1) (hd : 0 ≤ d)
    (hf : ModeSolution a d w f) (hg : ModeSolution a d w g) :
    EqOn f g (Ici 0) := by
  intro t ht
  exact ODE_solution_unique (rhs_lip ha hd)
    (HasDerivAt.continuousOn fun u hu => hf.2 u hu.1)
    (fun u hu => (hf.2 u hu.1).hasDerivWithinAt)
    (HasDerivAt.continuousOn fun u hu => hg.2 u hu.1)
    (fun u hu => (hg.2 u hu.1).hasDerivWithinAt)
    (hf.1.trans hg.1.symm) (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)

private theorem components {f : ℝ → PairR} {t : ℝ} {v : PairR}
    (h : HasDerivAt f v t) :
    HasDerivAt (fun u => (f u).1) v.1 t ∧ HasDerivAt (fun u => (f u).2) v.2 t := by
  constructor
  · simpa using h.hasFDerivAt.fst.hasDerivAt
  · simpa using h.hasFDerivAt.snd.hasDerivAt

theorem adjoint_exists (ν s : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ∃ p q, Adjoint (fun t => gate ν (s-t)) p q d := by
  obtain ⟨f,hf⟩ := mode_exists (a := fun t => gate ν (s-t))
    (fun t => ⟨(gate_bounds _ _).1.le,(gate_bounds _ _).2.le⟩)
    (by unfold gate; fun_prop (disch := intros; positivity)) hd (1,0)
  exact ⟨fun t => (f t).1, fun t => (f t).2, congrArg Prod.fst hf.1, congrArg Prod.snd hf.1,
    fun t ht => (components (hf.2 t ht)).1, fun t ht => (components (hf.2 t ht)).2⟩

theorem adjoint_unique {ν s d : ℝ} {p q P Q : ℝ → ℝ} (hd : 0 ≤ d)
    (h : Adjoint (fun t => gate ν (s-t)) p q d)
    (H : Adjoint (fun t => gate ν (s-t)) P Q d) :
    EqOn p P (Ici 0) ∧ EqOn q Q (Ici 0) := by
  have heq := mode_unique (a := fun t => gate ν (s-t)) (w := (1,0))
    (f := fun t => (p t,q t)) (g := fun t => (P t,Q t))
    (fun t => ⟨(gate_bounds _ _).1.le,(gate_bounds _ _).2.le⟩) hd
    ⟨Prod.ext h.1 h.2.1, fun t ht => (h.2.2.1 t ht).prodMk (h.2.2.2 t ht)⟩
    ⟨Prod.ext H.1 H.2.1, fun t ht => (H.2.2.1 t ht).prodMk (H.2.2.2 t ht)⟩
  exact ⟨fun _ ht => congrArg Prod.fst (heq ht), fun _ ht => congrArg Prod.snd (heq ht)⟩

/-- Starting at time s-r, the forward solution at elapsed time r pairs with
the terminal coordinate vector exactly as the initial datum pairs with the
backward row. The product is constant at every intermediate time. -/
theorem adjoint_pairing {ν s r d : ℝ} {w : ℝ × ℝ} {p q : ℝ → ℝ} {f : ℝ → ℝ × ℝ}
    (hr : 0 ≤ r) (h : Adjoint (fun t => gate ν (s-t)) p q d)
    (hf : ModeSolution (fun t => gate ν (s-r+t)) d w f) :
    (f r).1 = p r*w.1 - q r*w.2 := by
  let B := fun t => p (r-t)*(f t).1 - q (r-t)*(f t).2
  have hb : ∀ t ∈ uIcc 0 r, HasDerivAt B ((fun _ => (0 : ℝ)) t) t := by
    rw [uIcc_of_le hr]
    intro t ht
    have hrt := sub_nonneg.mpr ht.2
    have hp := (h.2.2.1 (r-t) hrt).comp t ((hasDerivAt_id' t).const_sub r)
    have hq := (h.2.2.2 (r-t) hrt).comp t ((hasDerivAt_id' t).const_sub r)
    obtain ⟨hx,hy⟩ := components (hf.2 t ht.1)
    convert (hp.mul hx).sub (hq.mul hy) using 1
    · rfl
    simp only [Function.comp_apply]
    rw [show s-(r-t) = s-r+t by ring]
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hb intervalIntegrable_const
  simp [B,h.1,h.2.1,hf.1] at eq
  linarith

theorem forward_exists (ν τ : ℝ) {d : ℝ} (hd : 0 ≤ d) (w : ℝ × ℝ) :
    ∃ f, ModeSolution (fun t => gate ν (τ+t)) d w f :=
  mode_exists (fun t => ⟨(gate_bounds _ _).1.le,(gate_bounds _ _).2.le⟩)
    (by unfold gate; fun_prop (disch := intros; positivity)) hd w

/-- Forward first-mode evolution from time τ for an elapsed time r.
The solution is unique for nonnegative elapsed time. -/
def propagate (ν τ : ℝ) {d : ℝ} (hd : 0 ≤ d) (w : ℝ × ℝ) (r : ℝ) : ℝ × ℝ :=
  (forward_exists ν τ hd w).choose r

theorem propagate_solves (ν τ : ℝ) {d : ℝ} (hd : 0 ≤ d) (w : ℝ × ℝ) :
    ModeSolution (fun t => gate ν (τ+t)) d w (propagate ν τ hd w) :=
  (forward_exists ν τ hd w).choose_spec

/-- Equation (3) stated using only the forward propagator. -/
def forwardKernel (ν s x b : ℝ) {d : ℝ} (hd : 0 ≤ d) :=
  ∫ r in Ioi (0 : ℝ), exp (-(x-b)*r) * gate ν (s-r) * (1-gate ν (s-r)) *
    (propagate ν (s-r) hd
      (reaction (reactionFlow (exposure ν (s-r)) (reaction (1,0)))) r).1

theorem forwardKernel_eq {ν s d : ℝ} {p q : ℝ → ℝ}
    (hd : 0 ≤ d) (h : Adjoint (fun t => gate ν (s-t)) p q d) (x b : ℝ) :
    forwardKernel ν s x b hd = returnKernel ν s x b p q := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact congrArg (fun y => exp (-(x-b)*r) * gate ν (s-r) * (1-gate ν (s-r)) * y)
    (adjoint_pairing (le_of_lt hr) h (propagate_solves ν (s-r) hd
      (reaction (reactionFlow (exposure ν (s-r)) (reaction (1,0))))))

/-- The return coefficient in the physical parameter range. -/
theorem forwardKernel_pos {ν d x b : ℝ} (s : ℝ) (hν : 0 < ν) (hd : 0 ≤ d)
    (hb : b < x) : 0 < forwardKernel ν s x b hd := by
  obtain ⟨p,q,h⟩ := adjoint_exists ν s hd
  rw [forwardKernel_eq hd h]
  exact returnKernel_pos hν hd h hb

theorem forwardKernel_continuousAt {ν d x b : ℝ} (s : ℝ) (hν : 0 < ν) (hd : 0 ≤ d)
    (hb : b < x) : ContinuousAt (fun c => forwardKernel ν s x c hd) b := by
  obtain ⟨p,q,h⟩ := adjoint_exists ν s hd
  simp_rw [forwardKernel_eq hd h]
  exact returnKernel_continuousAt hν hd h hb

end PlacementProofs
end

