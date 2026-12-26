import Plane.MonodromyTrapped

/-! # A uniform bound up to the first hit, by reversing the first exit -/

namespace Plane.Monodromy
open Evolution Slit Set Filter Topology Metric

variable {f b : Evolution ℂ} {F G : ℂ → ℂ} {v x : ℂ} {r R T : ℝ}

theorem Disk.shrink (D : Disk b f G v R) (hr : 0 < r) (hr' : r < R) :
    ∃ δ > (0:ℝ), ∀ x : ℂ, ‖x‖ < δ → ∀ T : ℝ, 0 ≤ T → f.live x T →
      (∀ t ∈ Ioo 0 T, ¬ On v (f.run x t)) → ‖f.run x T‖ < r := by
  let U (B : ℝ) := interior {y | ∃ t ∈ Ioc 0 B, b.live y t ∧
      (r < ‖b.run y t‖ ∨ On v (b.run y t))}
  have hu : sphere (0:ℂ) r ⊆ ⋃ B, U B := by
    intro z hz
    have h := mem_sphere_zero_iff_norm.mp hz
    obtain ⟨B,hB⟩ := D.exit_or_hit hr' (norm_pos_iff.mp (hr.trans_eq h.symm)) h
    exact mem_iUnion.mpr ⟨B,mem_interior_iff_mem_nhds.mpr hB⟩
  obtain ⟨s,hs⟩ := (isCompact_sphere 0 r).elim_finite_subcover U (fun _ => isOpen_interior) hu
  obtain ⟨S,hS⟩ := s.finite_toSet.bddAbove
  obtain ⟨δ,hδ,hshort⟩ := f.small_for_finite_time S hr
  refine ⟨min δ r,lt_min hδ hr,?_⟩
  intro x hx T hT hl ha
  by_contra! hb
  obtain ⟨hxδ,hxr⟩ := lt_min_iff.mp hx
  obtain ⟨u,hu,hu',hprev⟩ := first_exit hxr hT hl hb
  have hsu : S < u := lt_of_not_ge fun hus => (hshort x hxδ u ⟨hu.1,hus⟩).2.ne hu'
  obtain ⟨B,hB,hy⟩ := mem_iUnion₂.mp (hs (mem_sphere_zero_iff_norm.mpr hu'))
  obtain ⟨t,ht,_,h⟩ := interior_subset hy
  have htu := ht.2.trans_lt ((hS hB).trans_lt hsu)
  rw [D.reverse.symm.backward_from (live_mono hl hu) ⟨ht.1.le,htu.le⟩] at h
  exact h.elim (not_lt_of_ge (hprev _ ⟨sub_nonneg.mpr htu.le,sub_le_self _ ht.1.le⟩))
    (ha _ ⟨sub_pos.mpr htu,(sub_lt_self _ ht.1).trans_le hu.2⟩)

/-- A hit exists as soon as avoiding the slit keeps the trajectory
in a smaller closed disk. -/
theorem Disk.exists_hit (D : Disk f b F v R) (hr : r < R) (hx : x ≠ 0)
    (hsmall : ∀ T, 0 ≤ T → f.live x T →
      (∀ t ∈ Ioo 0 T, ¬ On v (f.run x t)) → ‖f.run x T‖ ≤ r) :
    ∃ T, 0 < T ∧ f.live x T ∧ On v (f.run x T) := by
  by_contra! h
  have hb (t : ℝ) (ht : 0 ≤ t) (hl : f.live x t) : ‖f.run x t‖ ≤ r :=
    hsmall t ht hl (fun s hs => h s hs.1 (live_mono hl (Ioo_subset_Icc_self hs)))
  have hall := f.continuation x r hb
  exact D.hit hr hx (fun t ht => ⟨hall t ht,hb t ht (hall t ht)⟩)
    (fun t ht => h t ht (hall t ht.le))

structure First (f : Evolution ℂ) (v x : ℂ) (T : ℝ) : Prop where
  pos : 0 < T
  live : f.live x T
  onRay : On v (f.run x T)
  avoid : ∀ t ∈ Ioo 0 T, ¬ On v (f.run x t)

lemma miss_closed (hv : ‖v‖ = 1) (hx : x ≠ 0) :
    On v x ↔ side v x = 0 ∧ 0 ≤ proj v x := by
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨(coordinates hv _).2,by rw [(coordinates hv _).1];exact hs.le⟩
  · rintro ⟨he,hp⟩
    refine ⟨_,hp.lt_of_ne ?_,recover hv he⟩
    intro h
    exact hx (by simpa [pt,← h] using recover hv he)

lemma closed_slit (v : ℂ) : IsClosed {z | side v z = 0 ∧ 0 ≤ proj v z} :=
  (isClosed_eq (show Continuous (side v) by unfold side;fun_prop) continuous_const).inter
    (isClosed_le continuous_const (show Continuous (proj v) by unfold proj;fun_prop))

theorem Disk.first (D : Disk f b F v R) (hx : x ≠ 0) (hxR : ‖x‖ ≤ R)
    (h : ∃ T, 0 < T ∧ f.live x T ∧ On v (f.run x T)) :
    ∃ T, First f v x T := by
  obtain ⟨B,hB,hl,hb⟩ := h
  have hn (t : ℝ) (ht : t ∈ Icc 0 B) := D.reverse.nonzero hx ht.1 (live_mono hl ht)
  let A := {z | side v z = 0 ∧ 0 ≤ proj v z}
  have h0 : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → ¬ On v (f.run x t) := by
    by_cases ho : On v x
    · obtain ⟨s,hs,he⟩ := ho
      rw [he,norm_pt D.unit hs.le] at hxR
      obtain ⟨c,_,hc⟩ := crossing D.solves D.unit le_rfl (f.initial x)
        ((f.start x).trans he) (D.regular s ⟨hs,hxR⟩)
      filter_upwards [hc] with t ht
      rintro hp ⟨r,_,hr⟩
      have h := ht.2 hp
      rw [hr,(coordinates D.unit _).2,mul_zero] at h
      exact lt_irrefl _ h
    · have hc : ContinuousAt (f.run x) 0 := (D.solves x 0 le_rfl (f.initial x)).continuousAt
      have hp : f.run x 0 ∈ Aᶜ := by
        rw [f.start]; exact mt (miss_closed D.unit hx).mpr ho
      filter_upwards [hc.tendsto.eventually ((closed_slit v).isOpen_compl.eventually_mem hp)]
        with t ht
      rintro _ ⟨r,hr,he⟩
      apply ht
      rw [he]
      exact (miss_closed D.unit (norm_pos_iff.mp (hr.trans_eq (norm_pt D.unit hr.le).symm))).mp
        ⟨_,hr,rfl⟩
  obtain ⟨a,b,hab,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp h0
  have hbB : b ≤ B := le_of_not_gt fun h' =>
    hs (show B ∈ Ioo a b from ⟨hab.1.trans hB,h'⟩) hB hb
  let S := Icc b B ∩ f.run x ⁻¹' A
  have hk : IsCompact S := isCompact_Icc.of_isClosed_subset
    (((continuous_run hl).mono (Icc_subset_Icc_left hab.2.le)).preimage_isClosed_of_isClosed
      isClosed_Icc (closed_slit v)) inter_subset_left
  have hm : B ∈ S := ⟨right_mem_Icc.mpr hbB,
    (miss_closed D.unit (hn _ (right_mem_Icc.mpr hB.le))).mp hb⟩
  obtain ⟨T,hT,hmin⟩ := hk.exists_isMinOn ⟨_,hm⟩ continuousOn_id
  have hpos := hab.2.trans_le hT.1.1
  have ht : T ∈ Icc 0 B := ⟨hpos.le,hT.1.2⟩
  refine ⟨T,hpos,live_mono hl ht,(miss_closed D.unit (hn T ht)).mpr hT.2,?_⟩
  intro t h hh
  have htb := h.2.le.trans ht.2
  rcases lt_or_ge t b with h'|h'
  · exact hs (show t ∈ Ioo a b from ⟨hab.1.trans h.1,h'⟩) h.1 hh
  exact h.2.not_ge (hmin (show t ∈ S from ⟨⟨h',htb⟩,
    (miss_closed D.unit (hn _ ⟨h.1.le,htb⟩)).mp hh⟩))

end Plane.Monodromy
