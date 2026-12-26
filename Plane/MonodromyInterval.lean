import Plane.MonodromyBarrier
import Plane.MonodromyTime

/-!
# The return interval and shrinking arcs

A single turn in the disk supplies the entire interval of smaller
starting radii. Arbitrarily small changes in the disk give the
uniform shrinking assertion for all nearby starts.
-/

namespace Plane.Monodromy
open Evolution Slit Set Filter Topology

variable {f b : Evolution ℂ} {F G : ℂ → ℂ} {v x : ℂ} {R T r a u : ℝ}

theorem Disk.small_starts (D : Disk f b F v R) (B : Disk b f G v R)
    (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ x : ℂ, 0 < ‖x‖ → ‖x‖ < δ →
      ∃ T, First f v x T ∧ ∀ t ∈ Icc 0 T, f.live x t ∧ ‖f.run x t‖ < ε := by
  obtain ⟨w,hw,hw'⟩ := exists_between (lt_min hR hε)
  obtain ⟨hwR,hwε⟩ := lt_min_iff.mp hw'
  obtain ⟨δ,hδ,h⟩ := B.shrink hw hwR
  refine ⟨min R δ,lt_min hR hδ,?_⟩
  intro z hz hz'
  obtain ⟨hzR,hzδ⟩ := lt_min_iff.mp hz'
  have hn := norm_pos_iff.mp hz
  have hit := D.exists_hit hwR hn (fun t ht hl ha => (h z hzδ t ht hl ha).le)
  obtain ⟨T,hT⟩ := D.first hn hzR.le hit
  refine ⟨T,hT,fun t ht => ⟨live_mono hT.live ht,?_⟩⟩
  exact (h z hzδ t ht.1 (live_mono hT.live ht) (fun u hu =>
    hT.avoid _ ⟨hu.1,hu.2.trans_le ht.2⟩)).trans hwε

theorem Disk.small_turns (D : Disk b f G v R) (hR : 0 < R)
    {τ P : ℝ → ℝ} (ha : 0 < a)
    (hits : ∀ r ∈ Ioo 0 a, Data f F v r (τ r) (P r)) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ r ∈ Ioo 0 δ, ∀ t ∈ Icc 0 (τ r),
      f.live (pt v r) t ∧ ‖f.run (pt v r) t‖ < ε := by
  obtain ⟨w,hw,hw'⟩ := exists_between (lt_min hR hε)
  obtain ⟨hwR,hwε⟩ := lt_min_iff.mp hw'
  obtain ⟨δ,hδ,h⟩ := D.shrink hw hwR
  refine ⟨min a δ,lt_min ha hδ,?_⟩
  intro r hr t ht
  obtain ⟨hra,hrδ⟩ := lt_min_iff.mp hr.2
  have A := hits r ⟨hr.1,hra⟩
  have hl := live_mono A.live ht
  exact ⟨hl,(h _ (by rwa [norm_pt D.unit hr.1.le]) t ht.1 hl (fun u hu =>
    no_early A _ ⟨hu.1,hu.2.trans_le ht.2⟩)).trans hwε⟩

theorem Disk.inside (D : Disk f b F v R) (h : Data f F v a T u)
    (hp : ∀ t ∈ Icc 0 T, ‖f.run (pt v a) t‖ < R)
    (hs : ∀ r ∈ Ioc 0 R, 0 < Cycle.speed F v (pt v r))
    (hr : r ∈ Ioo 0 a) : ∃ S y, Data f F v r S y ∧ ∀ t ∈ Icc 0 S, ‖f.run (pt v r) t‖ < R := by
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0,left_mem_Icc.mpr h.pos.le⟩ (continuous_run h.live).norm
  obtain ⟨c,hc,hcR⟩ := exists_between (hp m hm)
  have hlt (s : ℝ) (h : s ∈ Icc 0 T) : ‖f.run (pt v a) s‖ < c :=
    (hmax h).trans_lt hc
  have hac : a < c := by
    simpa [f.start,norm_pt h.unit h.start.le] using hlt 0 (left_mem_Icc.mpr h.pos.le)
  have hrc : ‖pt v r‖ < c := (norm_pt h.unit hr.1.le).trans_lt (hr.2.trans hac)
  have hrR := ((hr.2.trans hac).trans hcR).le
  have hdep := hs r ⟨hr.1,hrR⟩
  have small (S : ℝ) (hS : 0 ≤ S) (hl : f.live (pt v r) S)
      (ha : ∀ t ∈ Ioo 0 S, ¬ On v (f.run (pt v r) t)) : ‖f.run (pt v r) S‖ ≤ c := by
    by_contra! he
    obtain ⟨s,hse,heq,_⟩ := first_exit hrc hS hl he.le
    refine barrier D.reverse D.solves h hr hdep hse.1 (live_mono hl hse)
      (fun t ht => ha _ ⟨ht.1,ht.2.trans_le hse.2⟩) ?_ (fun t ht => (hlt t ht).trans_eq heq.symm)
    rintro ⟨y,hy,hy'⟩
    rw [hy',norm_pt D.unit hy.le] at heq
    rw [hy']
    exact hs y ⟨hy,heq.trans_le hcR.le⟩
  have hn := norm_pos_iff.mp (hr.1.trans_eq (norm_pt h.unit hr.1.le).symm)
  obtain ⟨S,hS⟩ := D.first hn (hrc.trans hcR).le (D.exists_hit hcR hn small)
  have bound (t : ℝ) (ht : t ∈ Icc 0 S) : ‖f.run (pt v r) t‖ < R :=
    (small t ht.1 (live_mono hS.live ht) (fun w hw =>
      hS.avoid _ ⟨hw.1,hw.2.trans_le ht.2⟩)).trans_lt hcR
  obtain ⟨y,hy,hy'⟩ := hS.onRay
  have hyR := bound S (right_mem_Icc.mpr hS.pos.le)
  rw [hy',norm_pt D.unit hy.le] at hyR
  exact ⟨S,y,⟨h.unit,hr.1,hS.pos,hS.live,hy',hy,
    fun t ht w hw he => hS.avoid t ht ⟨w,hw,he⟩,hdep,hs _ ⟨hy,hyR.le⟩⟩,bound⟩

end Plane.Monodromy
