import Plane.TurnPolynomial
import Plane.Monodromy

/-! # Local inversion of first returns in opposite time directions

When both sections use the same ray, a return arc traversed backwards
has no earlier hit. The shrinking arc condition eventually puts its
endpoint inside the domain of the other section.
-/

namespace Plane.Return.Section
open Set

variable {E : Type*} [NormedAddCommGroup E] {f b : Evolution E}
  {P Q : ℝ → ℝ} {a c r : ℝ}

theorem inverse_at (S : Section f P a) (T : Section b Q c)
    (hr : f.Reverses b) (hs : S.First) (ht : T.First) (h : S.ray = T.ray)
    (hx : r ∈ Ioo 0 c) (hy : Q r ∈ Ioo 0 a) :
    S.time (Q r) = T.time r ∧ P (Q r) = r := by
  obtain ⟨hl,he⟩ := T.hit r hx
  have hq := T.time_pos hx
  have hp := S.time_pos hy
  have hh := (S.hit _ hy).2
  rw [h] at hh
  have hb (t : ℝ) (h' : t ∈ Icc 0 (T.time r)) :
      f.run (T.ray (Q r)) t = b.run (T.ray r) (T.time r - t) := by
    simpa only [he] using hr.symm.backward_from hl h'
  have endpt : f.run (T.ray (Q r)) (T.time r) = T.ray r := by
    rw [hb _ (right_mem_Icc.mpr hq.le),sub_self,b.start]
  have eq : S.time (Q r) = T.time r := by
    apply le_antisymm
    · by_contra! hlt
      exact hs _ hy _ ⟨hq,hlt⟩ _ hx.1 (by rwa [h])
    by_contra! hlt
    apply ht _ hx (T.time r - S.time (Q r))
      ⟨sub_pos.mpr hlt,sub_lt_self _ hp⟩ _ (S.germ.positive _ hy)
    exact (hb _ ⟨hp.le,hlt.le⟩).symm.trans hh
  rw [eq,endpt] at hh
  exact ⟨eq,by rw [← T.norm_ray _ (S.germ.positive _ hy),← hh,T.norm_ray _ hx.1]⟩

theorem first_inverse (S : Section f P a) (T : Section b Q c)
    (hr : f.Reverses b) (hs : S.First) (ht : T.First) (h : S.ray = T.ray) :
    Near fun r => P (Q r) = r := by
  obtain ⟨δ,hδ,hu⟩ := T.arcs _ S.germ.radius
  refine ⟨min δ c,lt_min hδ T.germ.radius,fun r hx => ?_⟩
  obtain ⟨hxδ,hxc⟩ := lt_min_iff.mp hx.2
  have hx' : r ∈ Ioo 0 c := ⟨hx.1,hxc⟩
  have hp := T.germ.positive _ hx'
  have hy := (hu r ⟨hx.1,hxδ⟩ _ (right_mem_Icc.mpr (T.time_pos hx').le)).2
  rw [(T.hit r hx').2,T.norm_ray _ hp] at hy
  exact (S.inverse_at T hr hs ht h hx' ⟨hp,hy⟩).2

theorem first_dual (S : Section f P a) (T : Section b Q c)
    (hr : f.Reverses b) (hs : S.First) (ht : T.First) (h : S.ray = T.ray) :
    (f.LS ↔ ¬ b.LAS) ∧ (b.LS ↔ ¬ f.LAS) :=
  ⟨S.dual T (S.first_inverse T hr hs ht h),
   T.dual S (T.first_inverse S hr.symm ht hs h.symm)⟩

end Plane.Return.Section

namespace Plane.Monodromy
open ChooseRay Return.Predictor Set Slit

variable {f b : Evolution ℂ} {F G : ℂ → ℂ} {R : ℝ}

/-- Reflection changes the angular orientation and fixes the positive
real ray pointwise. The returned section is for the original flow. -/
theorem section_axis (D : Disk f b F 1 R) (B : Disk b f G 1 R)
    (hR : 0 < R) (hl : LocallyLipschitz F) (hz : F 0 = 0)
    (ha : ∀ z, ‖z‖ < R → AnalyticAt ℝ F z)
    (s : Bool) (hs : ∀ r ∈ Ioc 0 R, 0 < orient s (Cycle.speed F 1 (pt 1 r))) :
    ∃ (a : ℝ) (P : ℝ → ℝ) (S : AnalyticSection f P a), S.ray = pt 1 := by
  have hpos : ∀ r ∈ Ioc 0 R, 0 < Cycle.speed (field s F) 1 (pt 1 r) :=
    fun r hr => by rw [ChooseRay.speed]; exact hs r hr
  obtain ⟨a,hseed⟩ := seed_exists (turn_disk s D) (turn_disk s B) hR hpos
  have hm := (mirror s).isometry.lipschitzWith.locallyLipschitz
  obtain ⟨P,S,_,hP,_⟩ := extend (turn_disk s D) (turn_disk s B)
    (hm.comp (hl.comp hm)) (by simp [field,hz])
    (fun z h => field_analyticAt _ (ha _ (by simpa using h))) hpos hseed
  refine ⟨a,P,(S.analyticSection (turn_solves _ D.solves) hP).unturn,?_⟩
  funext r
  change mirror s (S.ray r) = pt 1 r
  simp [S.shape,pt]

theorem Disk.dual (D : Disk f b F 1 R) (B : Disk b f (-F) 1 R)
    (hR : 0 < R) (hl : LocallyLipschitz F) (hz : F 0 = 0)
    (ha : ∀ z, ‖z‖ < R → AnalyticAt ℝ F z)
    (s : Bool) (hs : ∀ r ∈ Ioc 0 R, 0 < orient s (Cycle.speed F 1 (pt 1 r))) :
    (f.LS ↔ ¬ b.LAS) ∧ (b.LS ↔ ¬ f.LAS) := by
  obtain ⟨a,P,S,hS⟩ := section_axis D B hR hl hz ha s hs
  have ht : ∀ r ∈ Ioc 0 R, 0 < orient (!s) (Cycle.speed (-F) 1 (pt 1 r)) := by
    intro r hr
    cases s <;> simpa [orient,Cycle.speed] using hs r hr
  obtain ⟨c,Q,T,hT⟩ := section_axis B D hR hl.neg (by simp [hz])
    (fun z h => (ha z h).neg) (!s) ht
  exact S.toSection.first_dual T.toSection D.reverse S.no_earlier T.no_earlier (hS.trans hT.symm)

/-- The local duality requires no prior return data and no finiteness
assumption on the set of periodic orbits. -/
theorem dual (hr : f.Reverses b) (hd : f.Solves F) (hb : b.Solves (-F))
    (hl : LocallyLipschitz F) (hz : F 0 = 0) (ha : AnalyticAt ℝ F 0)
    (hR : 0 < R) (hi : ∀ z, z ≠ 0 → ‖z‖ < R → F z ≠ 0)
    (hf : NoDirection f) (hback : NoDirection b) :
    (f.LS ↔ ¬ b.LAS) ∧ (b.LS ↔ ¬ f.LAS) := by
  obtain ⟨s,hs,hsR,h⟩ := transverse_axis hr hd hb hl.continuous ha hR hi hf hback
  obtain ⟨d,hd',ha'⟩ := Metric.eventually_nhds_iff.mp ha.eventually_analyticAt
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (lt_min hs hd')
  obtain ⟨hn',hnd⟩ := lt_min_iff.mp hn
  obtain ⟨t,ht⟩ : ∃ t, ∀ r ∈ Ioc 0 (rad n), 0 < orient t (Cycle.speed F 1 (pt 1 r)) := by
    rcases h with h|h
    · exact ⟨true,fun r hu => h r ⟨hu.1,hu.2.trans hn'.le⟩⟩
    exact ⟨false,fun r hu => neg_pos.mpr (h r ⟨hu.1,hu.2.trans hn'.le⟩)⟩
  have hc := chosen hr hd hb hl.continuous ha hf hback
    (n := n) (fun z hx hy => hi z hx (hy.trans_lt (hn'.trans hsR))) ht
  exact hc.forward.dual hc.backward (rad_pos n) hl hz
    (fun z h => ha' (by rw [dist_zero_right]; exact h.trans hnd)) t ht

end Plane.Monodromy
