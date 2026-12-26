import Plane.MonodromyInterval
import Plane.SlitSeed
import Plane.SlitUpper
import Plane.HitAnalytic

/-!
# An analytic interval from a single transverse first return

The same revolution bounds every smaller passage. The return map is
continuous and injective on this connected interval. Since the return
radii approach zero at the left endpoint, the map is strictly increasing.
-/

namespace Plane.Monodromy
open Evolution Slit Set Filter Topology

variable {f b : Evolution ℂ} {F G : ℂ → ℂ} {v : ℂ} {a R : ℝ}

theorem order {P : ℝ → ℝ} (hp : ∀ r ∈ Ioo 0 a, 0 < P r)
    (hc : ContinuousOn P (Ioo 0 a)) (hi : InjOn P (Ioo 0 a))
    (hs : ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ r ∈ Ioo 0 δ, P r < ε) :
    StrictMonoOn P (Ioo 0 a) := by
  intro r hr s hsr hrs
  by_contra! he
  obtain ⟨δ,hδ,hh⟩ := hs _ (hp _ hsr)
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hr.1 hδ)
  obtain ⟨htr,htδ⟩ := lt_min_iff.mp ht'
  have hsub : Icc t r ⊆ Ioo 0 a := Icc_subset_Ioo ht hr.2
  obtain ⟨w,hw,he'⟩ := intermediate_value_Icc htr.le (hc.mono hsub)
    (show P s ∈ _ from ⟨(hh t ⟨ht,htδ⟩).le,he⟩)
  exact (hw.2.trans_lt hrs).ne (hi (hsub hw) hsr he')

theorem extend (D : Disk f b F v R) (B : Disk b f G v R)
    (hl : LocallyLipschitz F) (hz : F 0 = 0)
    (ha : ∀ z : ℂ, ‖z‖ < R → AnalyticAt ℝ F z)
    (hs : ∀ r ∈ Ioc 0 R, 0 < Cycle.speed F v (pt v r))
    (seed : Seed f F v R a) :
    ∃ P : ℝ → ℝ, ∃ s : Slit.Ray f F v P a,
      AnalyticOnNhd ℝ s.time (Ioo 0 a) ∧ AnalyticOnNhd ℝ P (Ioo 0 a) ∧
      ∀ r ∈ Ioo 0 a, ∀ t ∈ Icc 0 (s.time r), ‖f.run (pt v r) t‖ < R := by
  obtain ⟨T,y,H,hm⟩ := seed
  have hR := (norm_nonneg _).trans_lt (hm _ (right_mem_Icc.mpr H.pos.le))
  choose! τ P hit using (fun r : ℝ => D.inside (r := r) H hm hs)
  have hits := fun r hr => (hit r hr).1
  obtain ⟨hτ,hP⟩ := Slit.analytic ha D.reverse D.solves hit
  have arcs := B.small_turns hR H.start hits
  have small (ε : ℝ) (he : 0 < ε) : ∃ δ > (0:ℝ), ∀ r ∈ Ioo 0 δ, P r < ε := by
    obtain ⟨δ,hδ,h⟩ := arcs ε he
    refine ⟨min a δ,lt_min H.start hδ,?_⟩
    intro r hr
    obtain ⟨hra,hrδ⟩ := lt_min_iff.mp hr.2
    have hh := hits r ⟨hr.1,hra⟩
    have ht := (h r ⟨hr.1,hrδ⟩ _ (right_mem_Icc.mpr hh.pos.le)).2
    rwa [hh.hit,norm_pt D.unit hh.target.le] at ht
  have hp := fun r hr => (hits r hr).target
  obtain ⟨c,hc,lower⟩ := lower_disk (v := v) hl hz D.solves hR
  let sec : Return.Section f P a := {
    germ := ⟨H.start,hp,order hp hP.continuousOn (injective D.reverse hits) small,hP.continuousOn⟩
    ray := pt v
    norm_ray := fun _ h => norm_pt D.unit h.le
    time := τ
    lower := ⟨c,hc,fun r hr => lower _ _ _ (hits r hr) (hit r hr).2⟩
    hit := fun r hr => ⟨(hits r hr).live,(hits r hr).hit⟩
    arcs := arcs
    first := by
      intro ε hε
      obtain ⟨δ,hδ,h⟩ := D.small_starts B hR ε hε
      refine ⟨δ,hδ,fun x hx hx' => ?_⟩
      obtain ⟨u,hu,hh⟩ := h x hx hx'
      obtain ⟨s,hs,he⟩ := hu.onRay
      have hlt := (hh _ (right_mem_Icc.mpr hu.pos.le)).2
      rw [he,norm_pt D.unit hs.le] at hlt
      exact ⟨u,hu.pos.le,hh,s,⟨hs,hlt⟩,he⟩
  }
  exact ⟨P,⟨sec,rfl,hits⟩,hτ,hP,fun r h => (hit _ h).2⟩

end Plane.Monodromy
