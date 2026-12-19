module
public import Placement.Projection
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.ProductBasis

structure Basis {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (ι : Type*) where
  mode : ι → C(Ω,ℝ)
  rate : ι → ℝ
  base : ι
  constant : mode base = 1
  zero : rate base = 0
  gap : ∀ i, i ≠ base → 1 ≤ rate i
  orthogonal : ∀ i j, i ≠ j → moment μ (mode i) (mode j) = 0
  unit : ∀ i, moment μ (mode i) (mode i) = 1
  dense : Dense (Submodule.span ℝ (range mode) : Set C(Ω,ℝ))

variable {X Y ι κ : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def tensor (f : C(X,ℝ)) (g : C(Y,ℝ)) : C(X × Y,ℝ) :=
  f.comp ContinuousMap.fst * g.comp ContinuousMap.snd

theorem tensor_apply (f : C(X,ℝ)) (g : C(Y,ℝ)) (p : X × Y) :
    tensor f g p = f p.1 * g p.2 := rfl

def simple (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :=
  Submodule.span ℝ (range (fun z : C(X,ℝ) × C(Y,ℝ) => tensor z.1 z.2))

theorem simple_mem (f : C(X,ℝ)) (g : C(Y,ℝ)) : tensor f g ∈ simple X Y :=
  Submodule.subset_span ⟨(f,g),rfl⟩

theorem simple_one : (1 : C(X × Y,ℝ)) ∈ simple X Y := by
  have e : tensor (1 : C(X,ℝ)) (1 : C(Y,ℝ)) = 1 := by ext p; simp [tensor_apply]
  rw [← e]
  exact simple_mem _ _

theorem simple_mul {f g : C(X × Y,ℝ)} (hf : f ∈ simple X Y) (hg : g ∈ simple X Y) :
    f*g ∈ simple X Y := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => x*y ∈ simple X Y)
    ?_ (by simp) (by simp) ?_ ?_ ?_ ?_ hf hg
  · rintro _ _ ⟨⟨a,b⟩,rfl⟩ ⟨⟨c,d⟩,rfl⟩
    have e : tensor a b * tensor c d = tensor (a*c) (b*d) := by
      ext p; simp only [tensor_apply,ContinuousMap.mul_apply]; ring
    exact e.symm ▸ simple_mem _ _
  · exact fun x y z _ _ _ a b => by simpa [add_mul] using (simple X Y).add_mem a b
  · exact fun x y z _ _ _ a b => by simpa [mul_add] using (simple X Y).add_mem a b
  · exact fun r x y _ _ a => by simpa [smul_mul_assoc] using (simple X Y).smul_mem r a
  · exact fun r x y _ _ a => by simpa [mul_smul_comm] using (simple X Y).smul_mem r a

def algebra (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Subalgebra ℝ C(X × Y,ℝ) where
  carrier := simple X Y
  zero_mem' := (simple X Y).zero_mem
  add_mem' := (simple X Y).add_mem
  mul_mem' := simple_mul
  one_mem' := simple_one
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (simple X Y).smul_mem r simple_one

variable [CompactSpace X] [CompactSpace Y]

theorem separate [T2Space X] {x y : X} (h : x ≠ y) : ∃ f : C(X,ℝ), f x ≠ f y := by
  obtain ⟨f,hx,hy,_⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
    isClosed_singleton (disjoint_singleton.mpr h)
  exact ⟨f,by rw [hx (mem_singleton _),hy (mem_singleton _)]; exact zero_ne_one⟩

theorem simple_dense [T2Space X] [T2Space Y] : Dense (simple X Y : Set C(X × Y,ℝ)) := by
  have h : (algebra X Y).SeparatesPoints := by
    intro x y hxy
    by_cases e : x.1 = y.1
    · obtain ⟨g,hg⟩ := separate (show x.2 ≠ y.2 from fun z => hxy (Prod.ext e z))
      exact ⟨_,⟨tensor (1 : C(X,ℝ)) g,simple_mem _ _,rfl⟩,by simpa [tensor_apply] using hg⟩
    obtain ⟨f,hf⟩ := separate e
    exact ⟨_,⟨tensor f (1 : C(Y,ℝ)),simple_mem _ _,rfl⟩,by simpa [tensor_apply] using hf⟩
  exact fun f => ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints
    (algebra X Y) h f

theorem tensor_dense [T2Space X] [T2Space Y] {f : ι → C(X,ℝ)} {g : κ → C(Y,ℝ)}
    (hf : Dense (Submodule.span ℝ (range f) : Set C(X,ℝ)))
    (hg : Dense (Submodule.span ℝ (range g) : Set C(Y,ℝ))) :
    Dense (Submodule.span ℝ (range (fun i : ι × κ => tensor (f i.1) (g i.2))) :
      Set C(X × Y,ℝ)) := by
  let E := (Submodule.span ℝ (range (fun i : ι × κ => tensor (f i.1) (g i.2)))).topologicalClosure
  have hE : IsClosed (E : Set C(X × Y,ℝ)) := isClosed_closure
  have hi (i : ι) (j : κ) : tensor (f i) (g j) ∈ E :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(i,j),rfl⟩)
  have hj (i : ι) (b : C(Y,ℝ)) : tensor (f i) b ∈ E := by
    have hc : Continuous (tensor (f i) : C(Y,ℝ) → C(X × Y,ℝ)) :=
      (continuous_const (y := (f i).comp (ContinuousMap.fst : C(X × Y,X)))).mul
        (ContinuousMap.compCLM ℝ ℝ (ContinuousMap.snd : C(X × Y,Y))).continuous
    refine closure_minimal ?_ (hE.preimage hc) (hg b)
    intro v hv
    change tensor (f i) v ∈ E
    change v ∈ Submodule.span ℝ (range g) at hv
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨j,rfl⟩ := hx; exact hi _ j
    | zero => simp [tensor]
    | add x y _ _ hx hy => simpa [tensor,mul_add] using E.add_mem hx hy
    | smul r x _ hx => simpa [tensor,mul_smul_comm] using E.smul_mem r hx
  have hk (a : C(X,ℝ)) (b : C(Y,ℝ)) : tensor a b ∈ E := by
    have hc : Continuous (fun x : C(X,ℝ) => tensor x b) :=
      (ContinuousMap.compCLM ℝ ℝ (ContinuousMap.fst : C(X × Y,X))).continuous.mul
        (continuous_const (y := b.comp ContinuousMap.snd))
    refine closure_minimal ?_ (hE.preimage hc) (hf a)
    intro v hv
    change tensor v b ∈ E
    change v ∈ Submodule.span ℝ (range f) at hv
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact hj i _
    | zero => simp [tensor]
    | add x y _ _ hx hy => simpa [tensor,add_mul] using E.add_mem hx hy
    | smul r x _ hx => simpa [tensor,smul_mul_assoc] using E.smul_mem r hx
  have he : simple X Y ≤ E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact hk _ _
  intro v
  exact closure_minimal he hE (simple_dense v)

variable [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem Basis.nonneg (A : Basis μ ι) (i : ι) : 0 ≤ A.rate i := by
  by_cases h : i = A.base
  · rw [h,A.zero]
  exact zero_le_one.trans (A.gap i h)

variable [BorelSpace (X × Y)]

theorem tensor_moment (f f' : C(X,ℝ)) (g g' : C(Y,ℝ)) :
    moment (μ.prod ν) (tensor f g) (tensor f' g') = moment μ f f' * moment ν g g' := by
  simp only [moment,LinearMap.coe_mk,AddHom.coe_mk,tensor_apply,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with z
  ring

def Basis.prod [T2Space X] [T2Space Y] (A : Basis μ ι) (B : Basis ν κ)
    {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) : Basis (μ.prod ν) (ι × κ) where
  mode p := tensor (A.mode p.1) (B.mode p.2)
  rate p := α*A.rate p.1 + β*B.rate p.2
  base := (A.base,B.base)
  constant := by ext; simp [A.constant,B.constant,tensor_apply]
  zero := by simp [A.zero,B.zero]
  gap p h := by
    have ha : A.rate p.1 ≤ α*A.rate p.1 := le_mul_of_one_le_left (A.nonneg _) hα
    have hb : B.rate p.2 ≤ β*B.rate p.2 := le_mul_of_one_le_left (B.nonneg _) hβ
    by_cases e : p.1 = A.base
    · have he : p.2 ≠ B.base := fun hh => h (Prod.ext e hh)
      linarith [A.nonneg p.1,B.gap p.2 he]
    linarith [A.gap p.1 e,B.nonneg p.2]
  orthogonal p q h := by
    rw [tensor_moment]
    by_cases e : p.1 = q.1
    · rw [B.orthogonal _ _ (fun he => h (Prod.ext e he)),mul_zero]
    rw [A.orthogonal _ _ e,zero_mul]
  unit p := by rw [tensor_moment,A.unit,B.unit,one_mul]
  dense := tensor_dense A.dense B.dense

end PlacementProofs.ProductBasis
end
