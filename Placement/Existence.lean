module
public import Placement.PathConstruction
public import Placement.StartedTrace
public import Placement.PartialBound
public import Placement.Glue

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

variable {V : System Ω} {R : HeatFlow V} {k T t : ℝ} (H : HeatSmooth R)
namespace LocalMild
variable {u : ℝ → State Ω} {w : Initial Ω} {c : ℝ → C(Ω,ℝ)}



include H in
theorem Started.range [Measure.IsOpenPosMeasure V.μ] {U : ℝ}
    (m : Started R k U (1+w.2 • V.ψ) 1 c u)
    (hL : R.GeneratorLaw) (hk : 0 < k) (hw : w ∈ admissible V T)
    (htr : SeedTrace V T w.1 (fieldsOf w.2 u).c) :
    ∀ r ∈ Ioc 0 U, ∀ z, (fieldsOf w.2 u).c r z ∈ Icc 0 1 := by
  let p := fieldsOf w.2 u
  have he : EqOn p.c (fun r => (u r).2.2) (Ioc 0 U) := by
    intro r hr
    simp [p,fieldsOf,hr.1.ne']
  have hcc := m.cont.snd.snd.congr he
  obtain ⟨B,hB⟩ := m.bounded
  have hc : ∀ t ∈ Ioc 0 U, ‖p.c t‖ ≤ B := by
    intro r hr
    rw [he hr]
    have hl := hB r hr
    simp only [Prod.norm_def,max_le_iff] at hl
    exact hl.2.2
  have h := fun r hr => m.equations H hL hk hw.2.1 (t := r) hr
  exact R.invariant_until hk.le hw.1 htr hcc hc (fun r hr => (h r hr).2.2.1)
    (fun r hr => (h r hr).2.2.2.third)

include H in
theorem Started.classical [Measure.IsOpenPosMeasure V.μ]
    (m : Started R k T (1+w.2 • V.ψ) 1 c u)
    (hL : R.GeneratorLaw) (hk : 0 < k) (hw : w ∈ admissible V T)
    (htr : SeedTrace V T w.1 (fieldsOf w.2 u).c)
    (hs : ∀ f : C(Ω,ℝ), w.1 = ⇑f → ∃ v : ℝ → C(Ω,ℝ), Continuous v ∧
      v 0 = exp (-V.ν*T) • f ∧ EqOn (fieldsOf w.2 u).c v (Ioc 0 T)) :
    ClassicalPath R T k w (fieldsOf w.2 u) := by
  let p := fieldsOf w.2 u
  have hδ := hw.2.1
  have h := fun t ht => m.equations H hL hk hδ (t := t) ht
  obtain ⟨ha,hb⟩ := rescale_initial (A := fun r => (u r).1) (B := fun r => (u r).2.1)
    (V := V) hδ m.initialA m.initialB
  have hca : ContinuousOn p.a (Icc 0 T) := rescale_continuous w.2 m.ca
  have hcb : ContinuousOn p.b (Icc 0 T) := rescale_continuous w.2 m.cb
  have he : EqOn p.c (fun r => (u r).2.2) (Ioc 0 T) := by
    intro r hr
    simp [p,fieldsOf,hr.1.ne']
  have hcc := m.cont.snd.snd.congr he
  have hC := m.range H hL hk hw htr
  have hB' := R.positiveB hb hca hcb (fun r hr => (h r hr).2.1)
    (fun r hr => (h r hr).2.2.2) hC
  exact ⟨ha,hb,by simp [fieldsOf],htr,hs,hca,hcb,hcc,
    fun r hr => (h r hr).1,fun r hr => (h r hr).2.1,fun r hr => (h r hr).2.2.1,
    fun r hr => (h r hr).2.2.2,fun r hr => hB' r (Ioo_subset_Icc_self hr),hC⟩



variable [NormalSpace Ω] [V.μ.WeaklyRegular] [Measure.IsOpenPosMeasure V.μ]
    (E : HeatExtension R)

include H E in
theorem exists_path (hL : R.GeneratorLaw) (hk : 0 < k) (hT : 0 < T)
    (hw : w ∈ admissible V T) (hi : ∀ z, 0 ≤ 1+w.2*V.ψ z) :
    ∃ p, ClassicalPath R T k w p := by
  let K := 1+w.2*‖V.ψ‖+T
  have hδ := hw.2.1
  have hK : 1 ≤ K := (le_add_of_nonneg_right (mul_nonneg hδ.le (norm_nonneg _))).trans
    (le_add_of_nonneg_right hT.le)
  have ha : ‖(1:C(Ω,ℝ))+w.2 • V.ψ‖ ≤ K := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    exact (add_le_add unit_norm_bound le_rfl).trans (le_add_of_nonneg_right hT.le)
  have hb : ‖(1:C(Ω,ℝ))‖ ≤ K := unit_norm_bound.trans hK
  have hap (t : ℝ) (ht : t ∈ Ioc 0 T) (u : ℝ → State Ω)
      (m : Started R k t (1+w.2 • V.ψ) 1 (heatInput E k hw) u) :
      ‖u t‖ ≤ K := by
    have hC := m.range H hL hk hw (m.traces ht.1 hk).1
    let p := fieldsOf w.2 u
    have hca : ContinuousOn p.a (Icc 0 t) := rescale_continuous w.2 m.ca
    have hcb : ContinuousOn p.b (Icc 0 t) := rescale_continuous w.2 m.cb
    have he := fun r hr => m.equations H hL hk hδ (t := r) hr
    obtain ⟨ha₀,hb₀⟩ := rescale_initial (A := fun r => (u r).1) (B := fun r => (u r).2.1)
      (V := V) hδ m.initialA m.initialB
    obtain ⟨hA,hB⟩ := R.partial_bound ht.2 hδ hi ha₀ hb₀ hca hcb
      (fun r hr => (he r hr).1) (fun r hr => (he r hr).2.1)
      (fun r hr => (he r hr).2.2.2) hC t ⟨ht.1.le,le_rfl⟩
    change ‖1+w.2 • rescale w.2 (fun r => (u r).1) t‖ ≤ K at hA
    change ‖1+w.2 • rescale w.2 (fun r => (u r).2.1) t‖ ≤ K at hB
    rw [recover hδ] at hA hB
    simp only [Prod.norm_def,max_le_iff]
    refine ⟨hA,hB,?_⟩
    apply (ContinuousMap.norm_le _ (zero_le_one.trans hK)).mpr
    intro z
    have hc : (u t).2.2 z ∈ Icc 0 1 := by
      simpa [fieldsOf,ht.1.ne'] using hC t ⟨ht.1,le_rfl⟩ z
    rw [Real.norm_eq_abs,abs_of_nonneg hc.1]
    exact hc.2.trans hK
  obtain ⟨u,m,_⟩ := global_rough E hT.le hk hK ha hb (seed_integrable hw) (seed_range hw) hap
  have hm : Started R k T (1+w.2 • V.ψ) 1 (heatInput E k hw) u := m
  obtain ⟨htr,hs⟩ := hm.traces hT hk
  exact ⟨fieldsOf w.2 u,hm.classical H hL hk hw htr hs⟩

end LocalMild
end PlacementProofs
