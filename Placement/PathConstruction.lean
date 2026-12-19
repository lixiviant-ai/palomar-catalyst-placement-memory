module
public import Placement.Component
public import Placement.Rescale
public import Placement.Start
public import Placement.Invariant
public import Placement.Continuation
public import Placement.ClassicalPath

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
theorem Mild.dynamics (m : Mild R k T u) (hL : R.GeneratorLaw)
    (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ) (ht : t ∈ Ioo 0 T) :
    let a := rescale δ (fun r => (u r).1)
    let b := rescale δ (fun r => (u r).2.1)
    let c := fun r => (u r).2.2
    R.regular (a t) ∧ R.regular (b t) ∧ R.regular (c t) ∧
      Dynamics V.L V.x V.y k V.ν δ t a b c := by
  have h₁ := m.component H hL V.slow ht Prod.fst continuous_fst
    (fun v w => le_max_left _ _) m.first
  have h₂ := m.component H hL (V.slow.trans_le V.order) ht (fun x => x.2.1)
    (continuous_fst.comp continuous_snd)
    (fun v w => (le_max_left _ _).trans (le_max_right _ _)) m.second
  have h₃ := m.component H hL hk ht (fun x => x.2.2)
    (continuous_snd.comp continuous_snd)
    (fun v w => (le_max_right _ _).trans (le_max_right _ _)) m.third
  exact rescale_dynamics (A := fun r => (u r).1) (B := fun r => (u r).2.1)
    (C := fun r => (u r).2.2) hL hδ h₁.1 h₂.1 h₃.1 h₁.2 h₂.2 h₃.2


/-- The value at time zero is used only as a placeholder. -/
def fieldsOf (δ : ℝ) (u : ℝ → State Ω) : Trajectory Ω :=
  ⟨rescale δ (fun r => (u r).1),rescale δ (fun r => (u r).2.1),
    fun r => if r = 0 then 0 else (u r).2.2⟩

variable {w : Initial Ω} {c : ℝ → C(Ω,ℝ)}

include H in
theorem Started.equations (m : Started R k T (1+w.2 • V.ψ) 1 c u)
    (hL : R.GeneratorLaw) (hk : 0 < k) (hδ : 0 < w.2) (ht : t ∈ Ioo 0 T) :
    let p := fieldsOf w.2 u
    R.regular (p.a t) ∧ R.regular (p.b t) ∧ R.regular (p.c t) ∧
      Dynamics V.L V.x V.y k V.ν w.2 t p.a p.b p.c := by
  obtain ⟨ha,hb,hc,h⟩ := m.toMild.dynamics H hL hk hδ ht
  have he : (fieldsOf w.2 u).c t = (u t).2.2 := by simp [fieldsOf,ht.1.ne']
  intro p
  refine ⟨ha,hb,?_,?_,?_,?_⟩
  · exact he.symm ▸ hc
  · dsimp only [p]
    rw [he]
    exact h.first
  · dsimp only [p]
    rw [he]
    exact h.second
  · dsimp only [p]
    rw [he]
    apply h.third.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht.1] with r hr
    simp [fieldsOf,show r ≠ 0 from (show 0 < r from hr).ne']


end LocalMild
end PlacementProofs
