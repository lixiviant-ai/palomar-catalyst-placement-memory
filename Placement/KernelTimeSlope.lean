module
public import Placement.SmoothKernel
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace PlacementProofs.SmoothVessel

/-- A scalar heat correlation and every forward drop are decreasing
and convex. The second-difference inequality comes from the square
of a difference of two heat profiles. -/
structure Correlation (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Ioi 0)
  pos : ∀ t > 0, 0 ≤ f t
  drop : ∀ t > 0, ∀ h > 0, f (t+h) ≤ f t
  square : ∀ t > 0, ∀ h > 0, 0 ≤ f t - 2*f (t+h) + f (t+h+h)
  dec : ∀ t > 0, ∀ h > 0, ∀ k > 0,
    f (t+k) - 2*f (t+h+k) + f (t+h+h+k) ≤ f t - 2*f (t+h) + f (t+h+h)

namespace Correlation
variable {f : ℝ → ℝ}

private lemma convex (hc : ContinuousOn f (Ioi 0))
    (he : ∀ t > 0, ∀ h > 0, 0 ≤ f t - 2*f (t+h) + f (t+h+h)) :
    ConvexOn ℝ (Ioi 0) f := by
  have hm {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
      2*f ((x+y)/2) ≤ f x+f y := by
    rcases lt_trichotomy x y with hl|hl|hl
    · have h := he x hx ((y-x)/2) (by linarith)
      rw [show x+(y-x)/2+(y-x)/2 = y by ring,show x+(y-x)/2 = (x+y)/2 by ring] at h
      linarith
    · rw [hl,add_self_div_two]; linarith
    · have h := he y hy ((x-y)/2) (by linarith)
      rw [show y+(x-y)/2+(x-y)/2 = x by ring,show y+(x-y)/2 = (x+y)/2 by ring] at h
      linarith
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb hab
  let p := fun u : ℝ => u*x+(1-u)*y
  have hp (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : 0 < p u := by
    exact (convex_Ioi (0:ℝ)) hx hy hu.1 (sub_nonneg.mpr hu.2) (by ring)
  let q := fun u => f (p u) - (u*f x+(1-u)*f y)
  have hq : ContinuousOn q (Icc 0 1) :=
    (hc.comp (by unfold p; fun_prop) hp).sub (by fun_prop)
  obtain ⟨u,hu,hu'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hq
  have hi : q u ≤ 0 := by
    rcases le_total u (1/2) with h|h
    · have hv : 2*u ∈ Icc (0:ℝ) 1 := ⟨by linarith [hu.1],by linarith⟩
      have hh := hm (hp _ hv) (show 0 < y from hy)
      rw [show (p (2*u)+y)/2 = p u by unfold p; ring] at hh
      have hs : q (2*u) ≤ q u := hu' hv
      unfold q at *
      linarith
    · have hv : 2*u-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith [hu.2]⟩
      have hh := hm (hp _ hv) (show 0 < x from hx)
      rw [show (p (2*u-1)+x)/2 = p u by unfold p; ring] at hh
      have hs : q (2*u-1) ≤ q u := hu' hv
      unfold q at *
      linarith
  have hv := (hu' (show a ∈ Icc (0:ℝ) 1 from ⟨ha,by linarith⟩)).trans hi
  unfold q p at hv
  rw [show 1-a=b by linarith] at hv
  exact sub_nonpos.mp hv

private lemma drop_le (hc : ConvexOn ℝ (Ioi 0) f) (hp : ∀ t > 0, 0 ≤ f t)
    {t s h : ℝ} (hs : 0 < s) (hst : s < t) (hh : 0 < h) :
    f t - f (t+h) ≤ h * f s / (t-s) := by
  have he := hc.slope_mono_adjacent (show s ∈ Ioi (0:ℝ) from hs)
    (show t+h ∈ Ioi (0:ℝ) by exact hs.trans (by linarith)) hst (by linarith)
  rw [add_sub_cancel_left] at he
  rw [div_le_div_iff₀ (sub_pos.mpr hst) hh] at he
  apply (le_div_iff₀ (sub_pos.mpr hst)).mpr
  linarith [mul_nonneg (hp t (hs.trans hst)) hh.le]

theorem delta (H : Correlation f) {s t h : ℝ} (hs : 0 < s) (hst : s < t) (hh : 0 < h) :
    f t - 2*f (t+h) + f (t+h+h) ≤ 4*h^2*f s/(t-s)^2 := by
  let g := fun r => f r - f (r+h)
  have hc : ConvexOn ℝ (Ioi 0) g := by
    apply convex (f := g) (H.cont.sub (H.cont.comp (by fun_prop) (fun r hr => add_pos hr hh)))
    intro r hr k hk
    unfold g
    linarith [H.dec r hr k hk h hh]
  have hs' : 0 < (s+t)/2 := by linarith
  have he := drop_le hc (fun r hr => sub_nonneg.mpr (H.drop r hr h hh)) hs'
    (show (s+t)/2 < t by linarith) hh
  have hl := drop_le (convex H.cont H.square) H.pos hs (show s < (s+t)/2 by linarith) hh
  have hl' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl hh.le)
    (show 0 ≤ t-(s+t)/2 by linarith)
  apply le_trans _ ((he.trans hl').trans_eq (show h * (h*f s/((s+t)/2-s))/(t-(s+t)/2) =
      4*h^2*f s/(t-s)^2 by
    rw [show (s+t)/2-s=(t-s)/2 by ring,show t-(s+t)/2=(t-s)/2 by ring]
    have hh₀ := (sub_pos.mpr hst).ne'
    field_simp
    ring))
  unfold g
  linarith

theorem slopes (H : Correlation f) {s t h u v : ℝ} (hs : 0 < s) (hst : s < t-h) (hh : 0 < h)
    (hu : |u-t| ≤ h) (hu' : u ≠ t) (hv : |v-t| ≤ h) (hv' : v ≠ t) :
    |slope f t u - slope f t v| ≤ 4*h*f s/(t-h-s)^2 := by
  have hm := (convex H.cont H.square).slope_mono (show t ∈ Ioi (0:ℝ) by
    exact hs.trans (by linarith))
  have hx {x : ℝ} (h₁ : |x-t| ≤ h) (h₂ : x ≠ t) :
      slope f t (t-h) ≤ slope f t x ∧ slope f t x ≤ slope f t (t+h) := by
    obtain ⟨ha,hb⟩ := abs_le.mp h₁
    have hx : x ∈ Ioi 0 \ {t} := ⟨show 0 < x by linarith,h₂⟩
    exact ⟨hm ⟨hs.trans hst,show t-h ≠ t by linarith⟩ hx (by linarith),
      hm hx ⟨show 0 < t+h by linarith,show t+h ≠ t by linarith⟩ (by linarith)⟩
  have he : slope f t (t+h) - slope f t (t-h) ≤ 4*h*f s/(t-h-s)^2 := by
    have hl := H.delta hs hst hh
    rw [sub_add_cancel] at hl
    rw [slope_def_field,slope_def_field,add_sub_cancel_left,sub_right_comm,sub_self,zero_sub,
      div_neg,sub_neg_eq_add,← add_div]
    apply (div_le_iff₀ hh).mpr
    convert hl using 1 <;> ring
  exact abs_le.mpr ⟨by linarith [(hx hu hu').1,(hx hv hv').2],
    by linarith [(hx hu hu').2,(hx hv hv').1]⟩

end Correlation
end PlacementProofs.SmoothVessel
end
