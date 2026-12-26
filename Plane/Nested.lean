import Plane.NestedWinding
import Plane.ReturnHilbert

/-! # First-return cycles ordered by strict containment -/
noncomputable section
namespace Plane.Return
open Evolution Set Filter Topology Slit

variable {f : Evolution ℂ} {F : ℂ → ℂ} {P : ℝ → ℝ} {a r s : ℝ}

private theorem preconnected_orbit {x : ℂ} (hx : f.Returns x) :
    IsPreconnected (orbit f x) := by
  obtain ⟨T,ht,hl,he⟩ := hx
  have ho : orbit f x = f.run x '' Icc 0 T := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t,hn,_,rfl⟩
      exact Cycle.repeat_inside (U := f.run x '' Icc 0 T) ht he
        (fun t h => ⟨live_mono hl h,mem_image_of_mem _ h⟩) t hn
    rintro _ ⟨t,hn,rfl⟩
    exact ⟨t,hn.1,live_mono hl hn,rfl⟩
  rw [ho]
  exact isPreconnected_Icc.image _ (continuous_run hl)

private theorem inside_extend {A B : Set ℂ} {x : ℂ} (hp : IsPreconnected A)
    (hd : Disjoint A B) (hx : x ∈ A) (hi : x ∈ inside B) : A ⊆ inside B := by
  unfold inside at hi ⊢
  rw [connectedComponentIn_eq hi]
  exact hp.subset_connectedComponentIn hx (fun _ ha hb => disjoint_left.mp hd ha hb)

namespace Predictor.AnalyticSection
variable (S : AnalyticSection f P a)

theorem fixed_avoids_zero (hr : r ∈ Fixed P a) : 0 ∉ orbit f (S.ray r) := by
  intro h
  have hh : S.ray r ∈ orbit f 0 := by
    rw [(orbit_periodic (S.toSection.periodic_of_fixed hr) h).2]
    exact orbit_self _ _
  obtain ⟨t,ht,_,he⟩ := hh
  have hp : 0 < ‖S.ray r‖ := by rw [S.norm_ray _ hr.1.1]; exact hr.1.1
  exact norm_pos_iff.mp hp (he.symm.trans (f.fixed t ht))

theorem fixed_disjoint (hr : r ∈ Fixed P a) (hs : s ∈ Fixed P a) (h : r ≠ s) :
    Disjoint (orbit f (S.ray r)) (orbit f (S.ray s)) := by
  apply disjoint_left.mpr
  intro z hz hz'
  apply h
  apply S.toSection.cycle_injective S.no_earlier hr hs
  exact (orbit_periodic (S.toSection.periodic_of_fixed hr) hz).2.symm.trans
    (orbit_periodic (S.toSection.periodic_of_fixed hs) hz').2

theorem fixed_bounded (hd : f.Solves F) {v : ℂ} (hv : ‖v‖ = 1) (hray : S.ray = pt v)
    (hr : r ∈ Fixed P a) (ht : Cycle.speed F v (S.ray r) ≠ 0) :
    Bornology.IsBounded (inside (orbit f (S.ray r))) := by
  obtain ⟨hl,he⟩ := S.hit r hr.1
  rw [hr.2] at he
  have ht₀ := S.toSection.time_pos hr.1
  apply inside_bounded_of_not_null (S.fixed_avoids_zero hr) ht₀.le
    (continuous_run hl) ((f.start _).trans he.symm)
    (fun t h => ⟨t,h.1,live_mono hl h,rfl⟩)
  have h₀ := side_deriv (v := v) hd (le_refl 0) (f.initial (S.ray r))
  have hT := side_deriv (v := v) hd ht₀.le hl
  rw [f.start] at h₀
  rw [he] at hT
  apply transverse_not_null ht₀ hr.1.1 hv ((f.start _).trans (congrFun hray r))
    (he.trans (congrFun hray r)) ht h₀ hT
  intro t ht' x hx
  rw [← hray]
  exact S.no_earlier _ hr.1 _ ht' _ hx

/-- The ray segment below the outer fixed point reaches the inner cycle
without hitting the outer cycle. This inclusion does not require any
differentiability of the field. -/
theorem fixed_inside (hr : r ∈ Fixed P a) (hs : s ∈ Fixed P a) (hlt : r < s) :
    orbit f (S.ray r) ⊆ inside (orbit f (S.ray s)) := by
  refine inside_extend (preconnected_orbit (S.toSection.periodic_of_fixed hr))
    (S.fixed_disjoint hr hs hlt.ne) (orbit_self f (S.ray r)) ?_
  have hseg : IsPreconnected (S.ray '' Icc 0 r) :=
    isPreconnected_Icc.image _ (S.ray_cont.mono (fun _ h => h.1))
  have hzero : 0 ∈ S.ray '' Icc 0 r := ⟨0,left_mem_Icc.mpr hr.1.1.le,S.through_zero⟩
  refine hseg.subset_connectedComponentIn hzero ?_
    (mem_image_of_mem S.ray (right_mem_Icc.mpr hr.1.1.le))
  rintro _ ⟨u,hu,rfl⟩ hu'
  rcases hu.1.eq_or_lt with hz | hp
  · rw [← hz,S.through_zero] at hu'
    exact S.fixed_avoids_zero hs hu'
  exact (hu.2.trans_lt hlt).ne (S.toSection.unique_ray S.no_earlier hs hp hu')

theorem fixed_strict (hr : r ∈ Fixed P a) (hs : s ∈ Fixed P a) (hlt : r < s)
    (hb : Bornology.IsBounded (inside (orbit f (S.ray r)))) :
    inside (orbit f (S.ray r)) ⊂ inside (orbit f (S.ray s)) := by
  have hdis : inside (orbit f (S.ray r)) ⊆ (orbit f (S.ray s))ᶜ := by
    intro z hz hz'
    have hsub := inside_extend (preconnected_orbit (S.toSection.periodic_of_fixed hs))
      (S.fixed_disjoint hr hs hlt.ne).symm hz' hz
    have htail : IsPreconnected (S.ray '' Ici s) :=
      isPreconnected_Ici.image _ (S.ray_cont.mono (Ici_subset_Ici.mpr hs.1.1.le))
    have hd : Disjoint (S.ray '' Ici s) (orbit f (S.ray r)) := by
      apply disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ h
      exact (hlt.trans_le hx).ne' (S.toSection.unique_ray S.no_earlier hr
        (hs.1.1.trans_le hx) h)
    have he := inside_extend htail hd (mem_image_of_mem S.ray (show s ∈ Ici s by simp))
      (hsub (orbit_self _ _))
    obtain ⟨R,hR⟩ := hb.subset_closedBall 0
    let u := max s (R+1)
    have hsu : s ≤ u := le_max_left _ _
    have hRu : R < u := (lt_add_one _).trans_le (le_max_right _ _)
    have hu := hR (he (mem_image_of_mem S.ray (show u ∈ Ici s from hsu)))
    rw [Metric.mem_closedBall,dist_zero_right,S.norm_ray u (hs.1.1.trans_le hsu)] at hu
    exact hRu.not_ge hu
  refine ⟨isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (S.fixed_avoids_zero hr)) hdis,?_⟩
  intro h
  exact connectedComponentIn_subset _ _ (h (S.fixed_inside hr hs hlt (orbit_self _ _)))
    (orbit_self _ _)

theorem nested_ray (hd : f.Solves F) {v : ℂ} (hv : ‖v‖ = 1) (hray : S.ray = pt v)
    (ht : ∀ x ∈ Ioo 0 a, Cycle.speed F v (S.ray x) ≠ 0)
    (hr : r ∈ Fixed P a) (hs : s ∈ Fixed P a) (hlt : r < s) :
    Nested (orbit f (S.ray r)) (orbit f (S.ray s)) := by
  have hb := S.fixed_bounded hd hv hray hr (ht _ hr.1)
  exact ⟨S.fixed_disjoint hr hs hlt.ne,S.fixed_avoids_zero hr,S.fixed_avoids_zero hs,
    hb,S.fixed_bounded hd hv hray hs (ht _ hs.1),S.fixed_inside hr hs hlt,
    S.fixed_strict hr hs hlt hb⟩

theorem nested (hd : f.Solves F) (hray : S.ray = Slit.pt 1)
    (ht : ∀ x ∈ Ioo 0 a, (F (S.ray x)).im ≠ 0)
    (hr : r ∈ Fixed P a) (hs : s ∈ Fixed P a) (hlt : r < s) :
    Nested (orbit f (S.ray r)) (orbit f (S.ray s)) :=
  S.nested_ray hd (by simp) hray (fun x hx => by simpa [Cycle.speed] using ht x hx)
    hr hs hlt

end Predictor.AnalyticSection
end Plane.Return
