module
public import Placement.HeatSmooth
public import Placement.MildGenerator
public import Placement.MildDifferentiation

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]


variable {V : System Ω} {R : HeatFlow V} {k T t : ℝ} (H : HeatSmooth R)
namespace LocalMild
variable {u : ℝ → State Ω}

include H in
theorem Mild.component (m : Mild R k T u) (hL : R.GeneratorLaw)
    {x : ℝ} (hx : 0 < x) (ht : t ∈ Ioo 0 T)
    (P : State Ω → C(Ω,ℝ)) (hP : Continuous P)
    (hp : ∀ v w, ‖P v - P w‖ ≤ ‖v-w‖)
    (he : ∀ d > 0, ∀ r ≥ 0, d+r ≤ T → P (u (d+r)) = R.act (x*r) (P (u d)) +
      ∫ s in (0:ℝ)..r, R.act (x*(r-s)) (P (force V.ν (u (d+s))))) :
    R.regular (P (u t)) ∧
    HasDerivAt (fun r => P (u r)) (x • V.L (P (u t)) + P (force V.ν (u t))) t := by
  let a := t/2
  have ha : 0 < a := half_pos ht.1
  have hat : a < t := half_lt_self ht.1
  let g := fun r => P (force V.ν (u r))
  have hf : Continuous (force (Ω := Ω) V.ν) := by unfold force; fun_prop
  have hg : ContinuousOn g (Icc a T) :=
    (hP.comp hf).comp_continuousOn (m.cont.mono (fun _ h => ⟨ha.trans_le h.1,h.2⟩))
  obtain ⟨D,hD,hb⟩ := m.time_bound H ha (hat.trans ht.2).le
  obtain ⟨B,hB⟩ := m.bounded
  have hl : ∃ L : ℝ, ∀ r ∈ Icc a T, ‖g r-g t‖ ≤ L*|r-t| := by
    refine ⟨lip V.ν B*D,?_⟩
    intro r hr
    have htr : t ∈ Ioc 0 T := ⟨ht.1,ht.2.le⟩
    have hn := (norm_nonneg _).trans (hB _ htr)
    rw [mul_assoc]
    exact (hp _ _).trans ((force_lip _ (hB r ⟨ha.trans_le hr.1,hr.2⟩) _ (hB t htr)).trans
      (mul_le_mul_of_nonneg_left (hb t ⟨hat.le,ht.2.le⟩ r hr) (by unfold lip; positivity)))
  let S := fun r => R.act (x*r)
  have hs (v : C(Ω,ℝ)) : ContinuousOn (fun r => S r v) (Ici 0) :=
    R.joint.comp (f := fun r => (x*r,v)) (by fun_prop) (fun r hr => ⟨mul_nonneg hx.le hr,trivial⟩)
  have hz : S 0 = ContinuousLinearMap.id ℝ _ := by
    ext v z
    simp [S,R.zero]
  have hm : ∀ r ≥ 0, ‖S r‖ ≤ 1 := by
    intro r hr
    exact (S r).opNorm_le_bound zero_le_one (fun v => by
      rw [one_mul]; exact R.contraction (mul_nonneg hx.le hr) v)
  have hd (r : ℝ) (hr : 0 < r) : HasDerivAt S (x • H.D (x*r)) r := by
    simpa only [mul_one,Function.comp_def] using!
      HasDerivAt.scomp r (g₁ := R.act) (h := fun s => x*s) (H.deriv _ (mul_pos hx hr)) ((hasDerivAt_id' r).const_mul x)
  have hc (r : ℝ) (hr : 0 < r) : ‖x • H.D (x*r)‖ ≤ H.K/r := by
    apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg H.pos hr.le)
    intro v
    rw [smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hx]
    have he := (H.D (x*r)).le_opNorm v
    exact (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right
      (H.estimate _ (mul_pos hx hr)) (norm_nonneg _))) hx.le).trans_eq (by field_simp)
  have hdiff := mild_differentiableAt (P (u a)) hat ht.2 hs hz hm
    (S' := fun r => x • H.D (x*r)) hd hc hg hl
  apply hL.from_restart (u := fun r => P (u r)) (g := g) hx ht.2 _
    (hg.mono (Icc_subset_Icc hat.le le_rfl))
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (sub_pos.mpr ht.2))] with r hr hrt
    exact he t ht.1 r (le_of_lt hr) (by linarith [show r < T-t from hrt])
  apply hdiff.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hat ht.2] with s hst
  have hh := he a ha (s-a) (sub_nonneg.mpr hst.1.le) (by linarith [hst.2])
  rw [show a+(s-a) = s by ring] at hh
  rw [hh]
  congr 1
  have heq := intervalIntegral.integral_comp_add_left (f := fun r => S (s-r) (g r))
    (a := 0) (b := s-a) a
  rw [add_zero,show a+(s-a) = s by ring] at heq
  rw [← heq]
  apply intervalIntegral.integral_congr
  intro r _
  simp only [S,g,show s-(a+r) = s-a-r by ring]

end LocalMild
end PlacementProofs

