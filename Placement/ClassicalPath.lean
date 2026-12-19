module
public import Placement.SubstrateFlow
public import Placement.CatalystFlow
public import Placement.SeedTrace

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]


structure Trajectory (Ω : Type*) [TopologicalSpace Ω] where
  a : ℝ → C(Ω,ℝ)
  b : ℝ → C(Ω,ℝ)
  c : ℝ → C(Ω,ℝ)

variable {V : System Ω} {R : HeatFlow V}

structure ClassicalPath (R : HeatFlow V) (T k : ℝ) (w : Initial Ω)
    (u : Trajectory Ω) : Prop where
  a₀ : u.a 0 = V.ψ
  b₀ : u.b 0 = 0
  dummy : u.c 0 = 0
  trace : SeedTrace V T w.1 u.c
  smoothTrace : ∀ f : C(Ω,ℝ), w.1 = ⇑f → ∃ v : ℝ → C(Ω,ℝ), Continuous v ∧
    v 0 = exp (-V.ν*T) • f ∧ EqOn u.c v (Ioc 0 T)
  ca : ContinuousOn u.a (Icc 0 T)
  cb : ContinuousOn u.b (Icc 0 T)
  cc : ContinuousOn u.c (Ioc 0 T)
  ra : ∀ r ∈ Ioo 0 T, R.regular (u.a r)
  rb : ∀ r ∈ Ioo 0 T, R.regular (u.b r)
  rc : ∀ r ∈ Ioo 0 T, R.regular (u.c r)
  eqn : ∀ r ∈ Ioo 0 T, Dynamics V.L V.x V.y k V.ν w.2 r u.a u.b u.c
  positiveB : ∀ t ∈ Ioo 0 T, ∀ z, 0 ≤ 1 + w.2 * u.b t z
  rangeC : ∀ t ∈ Ioc 0 T, ∀ z, u.c t z ∈ Icc (0:ℝ) 1

namespace ClassicalPath
variable {T k : ℝ} {w : Initial Ω} {u : Trajectory Ω} (h : ClassicalPath R T k w u)

include h in
theorem cap (t : ℝ) (ht : t ∈ Ioc 0 T) : ‖u.c t‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro z
  rw [Real.norm_eq_abs,abs_of_nonneg (h.rangeC t ht z).1]
  exact (h.rangeC t ht z).2

def fields (E : HeatExtension R) (T k : ℝ) (w : Initial Ω) (u : Trajectory Ω) : Fields Ω :=
  ⟨u.a,u.b,u.c,fun r => ⇑(E.act (k*r) w.1), seedMoment V T w.1 u.c 1,
    seedMoment V T w.1 u.c V.ψ⟩

include h in
theorem experiment (E : HeatExtension R) (hk : 0 < k) (hw : w ∈ admissible V T) :
    let p := fields E T k w u
    Experiment V.μ V.n V.C V.M V.ν V.x V.y T k w.2 (overlap V w)
      V.L V.P V.ψ p.a p.b p.c p.H p.m p.z := by
  have hf := hw.1.1
  refine ⟨?_,h.eqn,?_,h.a₀,h.b₀,h.trace.continuous hf h.cc 1,
    h.trace.continuous hf h.cc V.ψ,?_,?_,?_,?_⟩
  · refine ⟨fun _ hs => R.gap_full hs,?_,?_,h.dummy,E.heat hk hw.1,?_,?_,?_⟩
    · intro t ht
      rcases ht.1.eq_or_lt with he|he
      · change ‖u.c t‖ ≤ 1
        rw [← he,h.dummy,norm_zero]
        exact zero_le_one
      exact h.cap t ⟨he,ht.2⟩
    · intro t ht z
      rcases ht.1.eq_or_lt with he|he
      · change 0 ≤ u.c t z
        rw [← he,h.dummy]
        exact le_rfl
      exact (h.rangeC t ⟨he,ht.2⟩ z).1
    · intro t ht
      exact R.sink hk ht h.cc h.rc (fun r hr => (h.eqn r hr).third)
        (E.trace hk ht.1 hf h.trace)
    · have hc : ContinuousOn u.c (Icc (1/k) T) :=
        h.cc.mono fun _ ht => ⟨lt_of_lt_of_le (by positivity) ht.1,ht.2⟩
      exact (show ContinuousOn (fun s => 1/exp (V.ν*(s-T))) (Icc (1/k) T) by
        fun_prop (disch := intros; positivity)).smul
          ((fluctuating V.μ).continuous.comp_continuousOn hc)
    · exact fun _ ht => R.mild hk (by positivity) ht.1 ht.2 h.cc h.rc
        (fun r hr => (h.eqn r hr).third)
  · intro r hr v hv
    rcases hv with he|he|he
    · exact he.symm ▸ R.green (h.ra r hr)
    · exact he.symm ▸ R.green (h.rb r hr)
    · have he' : v = u.c r := he
      subst v
      exact R.green (h.rc r hr)
  · intro r hr
    simp [fields,seedMoment,hr.1.ne']
  · intro r hr
    simp [fields,seedMoment,hr.1.ne']
  · simp [fields,seedMoment,hw.1.2.2]
  · simp [fields,seedMoment,overlap]

end ClassicalPath
end PlacementProofs

