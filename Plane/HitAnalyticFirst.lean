import Plane.Slit

/-! # A compact time interval before the first transverse return

Nearby starts cannot return on this interval. At time zero we use strict
normal velocity. At each later time the given arc misses the closed ray.
-/

noncomputable section
namespace Plane.Slit
open Filter Topology Set Evolution
open scoped ComplexConjugate

variable {f b : Evolution ℂ} {F : ℂ → ℂ} {v : ℂ} {r t y : ℝ}

def track (f : Evolution ℂ) (v : ℂ) (p : ℝ × ℝ) :=
  f.run (pt v p.1) p.2

theorem track_continuous (hl : f.live (pt v r) t) : ContinuousAt (track f v) (r,t) := by
  have hc : Continuous (fun p : ℝ × ℝ => (pt v p.1,p.2)) := by unfold pt; fun_prop
  exact (f.continuous.continuousAt (f.domain.mem_nhds hl)).comp
    (f := fun p : ℝ × ℝ => (pt v p.1,p.2)) hc.continuousAt

private theorem departure (D : Data f F v r t y) (hd : f.Solves F)
    (hc : ContinuousAt F (pt v r)) :
    ∀ᶠ p in 𝓝 (r,(0:ℝ)), 0 < p.2 → side v (track f v p) ≠ 0 := by
  have hu : ContinuousAt (track f v) (r,0) := track_continuous (f.initial _)
  have hz : track f v (r,0) = pt v r := f.start _
  have hF : ContinuousAt (F ∘ track f v) (r,0) := hc.comp_of_eq hu hz
  have hs : ContinuousAt (fun p => Cycle.speed F v (track f v p)) (r,0) :=
    Complex.continuous_im.continuousAt.comp (hF.mul continuousAt_const)
  have hs₀ : 0 < Cycle.speed F v (track f v (r,0)) := by rw [hz]; exact D.depart
  have hq : Continuous (fun p : ℝ × ℝ => (pt v p.1,p.2)) := by unfold pt; fun_prop
  have hl : ∀ᶠ p in 𝓝 (r,(0:ℝ)), f.live (pt v p.1) p.2 :=
    (f.domain.preimage hq).mem_nhds (f.initial _)
  obtain ⟨ε,he,h⟩ := Metric.eventually_nhds_iff.mp
    (hl.and (hs.tendsto.eventually (lt_mem_nhds hs₀)))
  filter_upwards [Metric.ball_mem_nhds (r,(0:ℝ)) he] with p hp ht
  have hh (u : ℝ) (hu : u ∈ Icc 0 p.2) : dist (p.1,u) (r,(0:ℝ)) < ε := by
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_pos ht,
      max_lt_iff] at hp
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hu.1,max_lt_iff]
    exact ⟨hp.1,hu.2.trans_lt hp.2⟩
  let g (u : ℝ) := side v (f.run (pt v p.1) u)
  have hg (u : ℝ) (hu : u ∈ Icc 0 p.2) := side_deriv (v := v) hd hu.1 (h (hh _ hu)).1
  have hm : StrictMonoOn g (Icc 0 p.2) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun u hu => (hg _ hu).continuousAt.continuousWithinAt)
    intro u hu
    have hv := interior_subset hu
    exact (hg _ hv).deriv.symm ▸ (h (hh u hv)).2
  have he' : g 0 = 0 := by simp only [g,f.start,(coordinates D.unit _).2]
  exact (he'.symm.trans_lt (hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht)).ne'

theorem no_earlier (D : Data f F v r t y) (hr : f.Reverses b) (hd : f.Solves F)
    (hc : ContinuousAt F (pt v r)) {m : ℝ} (hm : m < t) :
    ∀ᶠ u in 𝓝 r, ∀ s ∈ Ioc 0 m, ∀ a > 0, f.run (pt v u) s ≠ pt v a := by
  let U := {p : ℝ × ℝ | 0 < p.2 → side v (track f v p) ≠ 0 ∨ proj v (track f v p) < 0}
  have hs : {r} ×ˢ Icc 0 m ⊆ interior U := by
    rintro ⟨u,s⟩ ⟨hu,hh⟩
    change u = r at hu
    subst u
    change s ∈ Icc 0 m at hh
    apply mem_interior_iff_mem_nhds.mpr
    rcases hh.1.eq_or_lt with h₀|hp
    · subst s
      exact (departure D hd hc).mono fun p h h' => Or.inl (h h')
    have ht := hh.2.trans_lt hm
    have hl := live_mono D.live ⟨hp.le,ht.le⟩
    have hu := track_continuous hl
    by_cases h : side v (track f v (r,s)) = 0
    · have he := recover D.unit h
      have hn : proj v (track f v (r,s)) < 0 := by
        rcases lt_trichotomy (proj v (track f v (r,s))) 0 with h'|h'|h'
        · exact h'
        · rw [h'] at he
          have hx : pt v r ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr D.start.ne')
            (norm_ne_zero_iff.mp (by rw [D.unit]; exact one_ne_zero))
          exact (hr.nonzero hx hp.le hl (by simpa [track,pt] using he)).elim
        exact (D.first _ ⟨hp,ht⟩ _ h' he).elim
      have hv : ContinuousAt (fun p => proj v (track f v p)) (r,s) :=
        Complex.continuous_re.continuousAt.comp (hu.mul continuousAt_const)
      exact (hv.tendsto.eventually (gt_mem_nhds hn)).mono fun p h' _ => Or.inr h'
    have hv : ContinuousAt (fun p => side v (track f v p)) (r,s) :=
      Complex.continuous_im.continuousAt.comp (hu.mul continuousAt_const)
    exact (hv.eventually_ne h).mono fun p h' _ => Or.inl h'
  obtain ⟨V,W,hV,_,h₁,h₂,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    isOpen_interior hs
  filter_upwards [hV.mem_nhds (h₁ (mem_singleton r))] with u hu s hs a ha he
  have he' : track f v (u,s) = pt v a := he
  have hx := (show (u,s) ∈ U from interior_subset (h ⟨hu,h₂ (Ioc_subset_Icc_self hs)⟩)) hs.1
  rw [he',(coordinates D.unit a).1,(coordinates D.unit a).2] at hx
  exact (hx.resolve_left (not_not.mpr rfl)).not_ge ha.le

end Plane.Slit
