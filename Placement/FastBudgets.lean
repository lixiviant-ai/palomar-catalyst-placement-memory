module
public import Placement.FastBridge

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace PlacementProofs.FastTrial

variable {ν x y T k η B L N δ₀ Φ p M : ℝ}

theorem peak_primitive (hν : 0 < ν) (ht : 0 ≤ T) :
    (∫ r in (0:ℝ)..T, peak ν T r) ≤ 2/ν := by
  simpa using bias_mass (G := peak ν T) hν ht (η := 1) (N := 2)
    zero_le_one (by norm_num) (by unfold peak;fun_prop)
    (fun r _ => by simp [peak])

theorem peak_discount (_hν : 0 < ν) (hx : ν ≤ x) (ht : 0 ≤ T) :
    (∫ r in (0:ℝ)..T, peak ν T r * exp (-(x*r))) ≤ 2*T*exp (-ν*T) := by
  have hb : ∀ r ∈ Icc 0 T, peak ν T r * exp (-(x*r)) ≤ 2*exp (-ν*T) := by
    intro r hr
    unfold peak
    rw [mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by nlinarith [mul_le_mul_of_nonneg_right hx hr.1])) (by norm_num)
  have hi := intervalIntegral.integral_mono_on (μ := volume) ht
    (Continuous.intervalIntegrable (by unfold peak;fun_prop) _ _)
    intervalIntegrable_const hb
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hi
  exact hi.trans_eq (by ring)

/-- Replacing the catalyst decay inside the forcing by one costs at
most exp L when kT ≤ L. The decreasing weight gives the remaining 1/T. -/
theorem peak_deposit (hν : 0 < ν) (hx : ν ≤ x) (ht : 0 < T) (hk : 0 < k)
    (hl : k*T ≤ L) :
    depositError (peak ν T) ν x T ≤ (2/ν*exp L)*(2/ν/T)*meanMass ν (x-ν+k) T := by
  have hi (r : ℝ) (hr : r ∈ Icc 0 T) :
      exp (-((x-ν)*r)) * (∫ s in (0:ℝ)..r, peak ν T s) ≤
        (2/ν*exp L)*(exp (-((x-ν+k)*r))*exp (ν*(r-T))) := by
    have he (s : ℝ) : HasDerivAt (fun u => 2/ν*exp (ν*(u-T))) (peak ν T s) s := by
      convert ((((hasDerivAt_id' s).sub_const T).const_mul ν).exp.const_mul (2/ν)) using 1
      unfold peak
      field_simp
    have h₁ : (∫ s in (0:ℝ)..r, peak ν T s) ≤ 2/ν*exp (ν*(r-T)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => he s)
        (Continuous.intervalIntegrable (by unfold peak;fun_prop) _ _)]
      exact sub_le_self _ (by positivity)
    have h₂ : exp (-((x-ν)*r)) ≤ exp L * exp (-((x-ν+k)*r)) := by
      rw [← exp_add,exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left hr.2 hk.le]
    exact ((mul_le_mul_of_nonneg_left h₁ (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right h₂ (by positivity))).trans_eq (by ring)
  have hc : Continuous (peak ν T) := by unfold peak;fun_prop
  have hf : Continuous (fun r => ∫ s in (0:ℝ)..r, peak ν T s) :=
    continuous_iff_continuousAt.mpr fun r =>
      (hc.integral_hasStrictDerivAt 0 r).hasDerivAt.continuousAt
  have H := intervalIntegral.integral_mono_on (μ := volume) ht.le
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) hi
  rw [intervalIntegral.integral_const_mul] at H
  apply (mul_le_mul_of_nonneg_left (H.trans (mul_le_mul_of_nonneg_left
    (early_injection (add_nonneg (sub_nonneg.mpr hx) hk.le) ht hν) (by positivity)))
    (exp_pos (-(ν*T))).le).trans_eq
  unfold meanMass
  ring

theorem peak_vanish {time : ℕ → ℝ} (hν : 0 < ν) (hx : ν ≤ x)
    (ht : ∀ n, 0 < time n) (hT : Tendsto time atTop atTop) (δ₀ p : ℝ) :
    Tendsto (fun n => freeCost (peak ν (time n)) x (freeConstant δ₀ p) (2/ν) (time n))
      atTop (𝓝 0) ∧
    Tendsto (fun n => physicalBudget (peak ν (time n)) δ₀ p (2/ν) x (time n))
      atTop (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ => t * exp (-ν*t)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 ν hν
  have hi : Tendsto (fun n => ∫ r in (0:ℝ)..time n, peak ν (time n) r * exp (-(x*r)))
      atTop (𝓝 0) := by
    have hl : Tendsto (fun n => 2*time n*exp (-ν*time n)) atTop (𝓝 0) := by
      simpa [mul_assoc,Function.comp_def] using (h0.comp hT).const_mul 2
    exact squeeze_zero (fun n => intervalIntegral.integral_nonneg (ht n).le
      (fun _ _ => by unfold peak;positivity)) (fun n => peak_discount hν hx (ht n).le) hl
  have hf := (hi.const_mul (freeConstant δ₀ p)).mul_const (exp (freeConstant δ₀ p*(2/ν)))
  simp only [mul_zero,zero_mul] at hf
  exact ⟨hf,by simpa [physicalBudget,freeCost] using
    (hi.add (hf.const_mul (2/ν))).const_mul (freeConstant δ₀ p)⟩

def biasK (p M δ₀ : ℝ) := p + M*(2+1)*sourceCost δ₀ (1+p)
def biasD (ν p M δ₀ : ℝ) := reinsertionCost (biasK p M δ₀) (2/ν)
def biasF (ν B p M δ₀ : ℝ) := biasD ν p M δ₀*(2/ν)*(4*B/ν)+1
def biasA (ν B L p M δ₀ : ℝ) := max (4*B/ν)
  (2*((1+2*(1/ν))*(biasCost B L + 3) + meanCost ν δ₀ p*biasD ν p M δ₀))
def biasN (ν B L p M δ₀ : ℝ) :=
  let A := biasA ν B L p M δ₀
  let K := biasK p M δ₀
  max 1 (max A (max (meanCost ν δ₀ p * (biasD ν p M δ₀ + A*biasF ν B p M δ₀))
    (K*(1+A^2*exp L)*exp (K*(2/ν)))))

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {m : Measure Ω} [IsProbabilityMeasure m]

theorem biasN_ge (ν B L p M δ₀ : ℝ) : 4*B/ν ≤ biasN ν B L p M δ₀ :=
  (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

/-- The two controls on the mean and the weighted fluctuation follow from
the mild substrate equations when the clock is large and the bias small. -/
theorem budgets_of_small (w : FastTrial m ν x y T k η B L δ₀)
    (hM : 0 ≤ w.M) (hη : η ≤ 1)
    (htube : freeCost (peak ν T) x (freeConstant δ₀ ‖w.ψ‖) (2/ν) T < 1)
    (hphys : physicalBudget (peak ν T) δ₀ ‖w.ψ‖ (2/ν) x T ≤ η)
    (hdep : (2/ν*exp L)*(2/ν/T) ≤ η^2)
    (hsmall : meanCost ν δ₀ ‖w.ψ‖*biasF ν B ‖w.ψ‖ w.M δ₀*η ≤ 1/2)
    (hmass : meanMass ν (x-ν+k) T ≤ 1)
    (hscale : 1 ≤ η^2 * returnScale (x-ν) T k) :
    w.Budgets (biasN ν B L ‖w.ψ‖ w.M δ₀) := by
  let p := ‖w.ψ‖
  let N := biasN ν B L p w.M δ₀
  let K := biasK p w.M δ₀
  let A := biasA ν B L p w.M δ₀
  let D := biasD ν p w.M δ₀
  let F := biasF ν B p w.M δ₀
  let H := meanCost ν δ₀ p
  let g := peak ν T
  let G := osc B η ν T
  let W := (biasCost B L + 3)*η
  let M₀ := meanSup m w.a w.b T
  let mass := meanMass ν (x-ν+k) T
  let R := returnScale (x-ν) T k
  have hν := w.run.nu
  have hB := zero_lt_one.trans_le w.run.large
  have ht := w.run.time
  have hp := w.run.bias
  have hx := hν.le.trans w.fast
  have hδ := (abs_nonneg _).trans w.contrast
  have hp' : 0 ≤ p := norm_nonneg _
  have hK : 0 ≤ K := by unfold K biasK sourceCost;positivity
  have hD : 0 ≤ D := by unfold D biasD reinsertionCost biasK sourceCost;positivity
  have hH : 0 ≤ H := by unfold H meanCost;positivity
  have hF : 0 ≤ F := by
    change 0 ≤ D*(2/ν)*(4*B/ν)+1
    positivity
  have ha : 4*B/ν ≤ A := le_max_left _ _
  have hA := lt_of_lt_of_le (by positivity : 0 < 4*B/ν) ha
  have hmass' : 0 < mass := w.mass_pos
  have hR : 0 < R := returnScale_pos (sub_nonneg.mpr w.fast) ht w.kpos
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans
    (w.mild.meanMajorizes (left_mem_Icc.mpr ht.le)).1
  have hn : 1 ≤ N ∧ A ≤ N ∧ H*(D+A*F) ≤ N ∧ K*(1+A^2*exp L)*exp (K*(2/ν)) ≤ N := by
    simpa only [biasN,max_le_iff] using! (le_refl (biasN ν B L p w.M δ₀))
  have hg : ContinuousOn g (Icc 0 T) := by unfold g peak;fun_prop
  have hG : ContinuousOn G (Icc 0 T) := by unfold G osc;fun_prop
  have hG' (r : ℝ) (_ : r ∈ Icc 0 T) : 0 ≤ G r := by unfold G osc;positivity
  have hc (r : ℝ) (hr : r ∈ Icc 0 T) : ‖w.c r‖ ≤ g r := (w.cap hr).1
  have hχ (r : ℝ) (hr : r ∈ Icc 0 T) : ‖removeMean m (w.c r)‖ ≤ 1 * G r := by
    rw [one_mul];exact (w.cap hr).2
  have hg' (r : ℝ) (_ : r ∈ Icc 0 T) : exp (ν*(r-T)) ≤ g r := by
    unfold g peak; linarith [exp_pos (ν*(r-T))]
  have hi := peak_primitive hν ht.le
  have hi' : (∫ r in (0:ℝ)..T, G r) ≤ (4*B/ν)*η :=
    bias_mass hν ht.le hp.le (by positivity : 0 ≤ 4*B) hG (fun _ _ => le_rfl)
  have hfeedback : D*(2/ν)*(∫ r in (0:ℝ)..T, G r) +
      physicalBudget g δ₀ p (2/ν) x T ≤ F*η := by
    exact (add_le_add (mul_le_mul_of_nonneg_left hi' (by positivity : 0 ≤ D*(2/ν)))
      hphys).trans_eq (by change _ = (D*(2/ν)*(4*B/ν)+1)*η;ring)
  have hhs := (mul_le_mul_of_nonneg_left hfeedback hH).trans
    ((mul_assoc H F η).symm.trans_le hsmall)
  have hz (r : ℝ) (hr : r ∈ Ioo 0 T) :
      |scaleMode ν T k r * moment m w.ψ (w.c₁ r)| ≤ W := by
    have he := w.run.early (Ioo_subset_Icc_self hr)
    have hE : exp (ν*(r-T)) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hν.le (sub_nonpos.mpr hr.2.le))
    have hh : 0 ≤ biasCost B L := by unfold biasCost;positivity
    have h₁ := he.trans (mul_le_of_le_one_right (by positivity) hE)
    have h₂ := mul_le_mul_of_nonneg_left (by nlinarith : η^2 ≤ η) hh
    unfold W
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2]
  have hW : 0 ≤ W := by unfold W biasCost;positivity
  obtain ⟨herr,hm⟩ := w.experiment.absorb_of_peak w.mild w.heatConst hν w.kpos hM hx
    w.diff w.contrast ht hW hz hg hc hg' hG hG' zero_le_one hχ w.run.orth
    w.cost_cont.1 w.cost_cont.2 hi htube hhs
  have hj : depositError g ν x T ≤ η^2*mass :=
    (peak_deposit hν w.fast ht w.kpos w.run.mix).trans
      (mul_le_mul_of_nonneg_right hdep hmass'.le)
  have hmean : M₀ ≤ A*η*mass := by
    have hle : 2*((1+2*(1/ν))*(biasCost B L+3)+H*D) ≤ A := le_max_right _ _
    apply hm.trans
    have hj' := hj.trans (mul_le_mul_of_nonneg_right (by nlinarith : η^2 ≤ η) hmass'.le)
    have hmul := mul_le_mul_of_nonneg_left hj' (mul_nonneg hH hD)
    change 2*((1+2*(1/ν))*W*mass + H*D*depositError g ν x T) ≤ A*η*mass
    unfold W
    linarith only [hmul,mul_le_mul_of_nonneg_right hle (mul_nonneg hp.le hmass'.le)]
  have phys := w.mild.physical_of_peak hg hc hx w.diff w.contrast ht.le hi htube
  refine ⟨hmean.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hn.2.1 hp.le) hmass'.le),?_,?_,?_⟩
  · apply herr.trans
    have hmul := (mul_le_mul_of_nonneg_left hfeedback hM₀).trans
      (mul_le_mul_of_nonneg_right hmean (mul_nonneg hF hp.le))
    apply (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hj hD) hmul) hH).trans
    change H*(D*(η^2*mass)+A*η*mass*(F*η)) ≤ N*η^2*mass
    linarith only [mul_le_mul_of_nonneg_right hn.2.2.1 (by positivity : 0 ≤ η^2*mass)]
  · intro t ht'
    have hu (r : ℝ) (hr : r ∈ Icc 0 T) : fieldSize (w.a r) (w.b r) ≤ 1+‖w.ψ‖ :=
      (field_size_free x w.ψ w.a w.b r).trans (add_le_add
        ((phys.1 r hr).trans htube.le) (mul_le_of_le_one_left (norm_nonneg _)
          (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx hr.1)))))
    have hh := (w.mild.weighted_of_peak hg hc hG hG' zero_le_one hχ hM hx w.diff
      w.contrast w.run.center hM₀ hi (fun _ hr => w.mild.meanMajorizes hr) hu
      (Ioo_subset_Icc_self ht')).1
    have hs := (bias_history hν w.fast ht w.kpos w.run.mix hp hA.le hG hG'
      (hi'.trans (mul_le_mul_of_nonneg_right ha hp.le)) hM₀ hmean hmass).1
    have hF' := (mul_le_mul_of_nonneg_left
      (history_mono hG hG' x (Ioo_subset_Icc_self ht') (right_mem_Icc.mpr ht.le) ht'.2.le)
      hM₀).trans hs
    apply hh.trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add hscale hF') hK) (exp_pos _).le).trans
    change K*(η^2*R+A^2*exp L*η^2*R)*exp (K*(2/ν)) ≤ N*η^2*R
    linarith only [mul_le_mul_of_nonneg_right hn.2.2.2 (by positivity : 0 ≤ η^2*R)]
  · exact phys.2.trans (hphys.trans (le_mul_of_one_le_left hp.le hn.1))

/-- A family of actual experiments with common eigenfunction norm and heat
bound supplies all fixed-bias inputs. Neither a substrate budget nor a
first-order asymptotic estimate is required as a hypothesis. -/
theorem inputs_of_trials {time rate : ℕ → ℝ} {U : ℝ → ℕ → ℝ}
    (hν : 0 < ν) (hx : ν ≤ x) (hM : 0 ≤ M)
    (hT : Tendsto time atTop atTop) (ht : ∀ n, 0 < time n) (hk : ∀ n, 0 < rate n)
    (hl : ∀ n, rate n*time n ≤ L)
    (hs : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      ∃ w : FastTrial m ν x y (time n) (rate n) η B L δ₀,
        w.M = M ∧ ‖w.ψ‖ = p ∧ U η n = w.value-Φ) :
    FastInputs ν (x-ν) (y-x) (sampleCost ν B L (biasN ν B L p M δ₀) δ₀) time rate U := by
  apply inputs (m := m) (Φ := Φ) hν hx (biasN_ge ν B L p M δ₀) hT ht hk hl
  have hR := bounded_scale_diverges (sub_nonneg.mpr hx) hT ht hk hl
  have htube := peak_vanish hν hx ht hT δ₀ p
  have hj : Tendsto (fun n => (2/ν*exp L)*(2/ν/time n)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := 2/ν)).div_atTop hT).const_mul (2/ν*exp L)
  have hs' : Tendsto (fun η => meanCost ν δ₀ p*biasF ν B p M δ₀*η)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).const_mul
      (meanCost ν δ₀ p*biasF ν B p M δ₀)
  filter_upwards [hs,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one),
    hs'.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with η hη hp hb hsmall
  have hp' : 0 < η := hp
  have hr := hR.const_mul_atTop (pow_pos hp' 2)
  filter_upwards [hη,htube.1.eventually (gt_mem_nhds zero_lt_one),
    htube.2.eventually (ge_mem_nhds hp'),hj.eventually (ge_mem_nhds (pow_pos hp' 2)),
    mass_small hν hx hT ht hk,hr.eventually (eventually_ge_atTop 1)]
    with n hn hf hg hd hm hsR
  obtain ⟨w,hw,hwp,hU⟩ := hn
  refine ⟨w,?_,hU⟩
  rw [← hw] at hM
  rw [← hwp] at hf hg
  rw [← hw,← hwp] at hsmall ⊢
  exact budgets_of_small w hM hb hf hg hd hsmall hm hsR

/-- Obstruction to uniform forgetting for bounded mixing at and above the
critical substrate rate. The remaining input is realizability of the biased
experiments in the chosen admissible family. -/
theorem obstruction {Y : Type*} {W : ℕ → Set Y} {V : ℕ → Y → ℝ}
    {time rate : ℕ → ℝ} (hν : 0 < ν) (hx : ν ≤ x) (hy : x ≤ y) (hM : 0 ≤ M)
    (hT : Tendsto time atTop atTop) (ht : ∀ n, 0 < time n) (hk : ∀ n, 0 < rate n)
    (hs : ∀ (L : ℝ) (φ : ℕ → ℕ), StrictMono φ → (∀ n, rate (φ n)*time (φ n) ≤ L) →
      ∃ z : ℝ → ℕ → Y, ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, z η n ∈ W (φ n) ∧
      ∃ w : FastTrial m ν x y (time (φ n)) (rate (φ n)) η B L δ₀,
        w.M = M ∧ ‖w.ψ‖ = p ∧ V (φ n) (z η n) = w.value) :
    BoundedMixingObstruction time rate W V Φ := by
  refine fast_obstruction hν (sub_nonneg.mpr hy) (sub_nonneg.mpr hx) hT ht hk ?_
  intro L φ hφ hl
  obtain ⟨z,hz⟩ := hs L φ hφ hl
  refine ⟨sampleCost ν B L (biasN ν B L p M δ₀) δ₀,le_max_left _ _,z,
    hz.mono (fun _ h => h.mono (fun _ ha => ha.1)),?_⟩
  apply inputs_of_trials (m := m) (Φ := Φ) hν hx hM (hT.comp hφ.tendsto_atTop)
    (fun n => ht (φ n)) (fun n => hk (φ n)) hl
  filter_upwards [hz] with η hη
  filter_upwards [hη] with n hn
  obtain ⟨w,hm,hp,hv⟩ := hn.2
  exact ⟨w,hm,hp,congrArg (fun t => t-Φ) hv⟩

end PlacementProofs.FastTrial
end

