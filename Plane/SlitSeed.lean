import Plane.SlitBracket
import Plane.MonodromyShrink

/-! # A single return strictly inside the disk can be certified by open tests -/
noncomputable section
namespace Plane.Slit
open Evolution Monodromy Set Filter Topology

def Within (f : Evolution ℂ) (x : ℂ) (R u : ℝ) : Prop :=
  ∀ t ∈ Icc 0 u, f.live x t ∧ ‖f.run x t‖ < R

def Seed (f : Evolution ℂ) (F : ℂ → ℂ) (v : ℂ) (R r : ℝ) : Prop :=
  ∃ T y, Data f F v r T y ∧ ∀ t ∈ Icc 0 T, ‖f.run (pt v r) t‖ < R

def Good (f : Evolution ℂ) (v : ℂ) (R r m u : ℝ) : Prop :=
  0 < r ∧ Within f (pt v r) R u ∧ Bracket f v (pt v r) (fun _ => True) m u

variable {f b : Evolution ℂ} {F H : ℂ → ℂ} {v : ℂ} {R r m u : ℝ}

theorem Seed.rational (hd : f.Solves F) (h : Seed f F v R r) :
    ∃ m u : ℚ, Good f v R r m u := by
  obtain ⟨T,y,D,h⟩ := h
  let x := pt v r
  have hc : ContinuousAt (f.run x) T := (hd x T D.pos.le D.live).continuousAt
  have hl : ∀ᶠ t in 𝓝 T, f.live x t :=
    (f.domain.preimage (continuous_const.prodMk continuous_id)).mem_nhds D.live
  have ht : ∀ᶠ t in 𝓝 T, ‖f.run x t‖ < R :=
    hc.norm.tendsto.eventually (gt_mem_nhds (h T (right_mem_Icc.mpr D.pos.le)))
  obtain ⟨a,c,hac,ha⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hl.and ht)
  obtain ⟨m,u,_,_,hu,hb⟩ := arrival_in D hd (G := fun _ => True)
    (Eventually.of_forall fun _ => trivial) (B := fun t => t < c) (gt_mem_nhds hac.2)
  refine ⟨m,u,D.start,?_,hb.self_of_nhds⟩
  intro t h'
  rcases le_or_gt t T with h₀|h₀
  · exact ⟨live_mono D.live ⟨h'.1,h₀⟩,h t ⟨h'.1,h₀⟩⟩
  exact ha (show t ∈ Ioo a c from ⟨hac.1.trans h₀,h'.2.trans_lt hu⟩)

theorem data_of_hit (D : Disk f b F v R) (hs : ∀ s ∈ Ioc 0 R, 0 < Cycle.speed F v (pt v s))
    (hr : 0 < r) {T : ℝ} (hh : First f v (pt v r) T)
    (ha : ∀ t ∈ Icc 0 T, ‖f.run (pt v r) t‖ < R) : Seed f F v R r := by
  have hr' := ha 0 (left_mem_Icc.mpr hh.pos.le)
  rw [f.start,norm_pt D.unit hr.le] at hr'
  obtain ⟨y,hy,he⟩ := hh.onRay
  have hy' := ha T (right_mem_Icc.mpr hh.pos.le)
  rw [he,norm_pt D.unit hy.le] at hy'
  exact ⟨T,y,⟨D.unit,hr,hh.pos,hh.live,he,hy,
    fun t ht s hs he => hh.avoid t ht ⟨s,hs,he⟩,
    hs _ ⟨hr,hr'.le⟩,hs _ ⟨hy,hy'.le⟩⟩,ha⟩

theorem Good.seed (D : Disk f b F v R) (hs : ∀ s ∈ Ioc 0 R, 0 < Cycle.speed F v (pt v s))
    (h : Good f v R r m u) : Seed f F v R r := by
  obtain ⟨hr,ha,h⟩ := h
  obtain ⟨t,ht,y,hy,_,he⟩ := h.root D.unit D.solves
  have ht' := h.2.1.trans_le ht.1
  have hu := ht'.trans_le ht.2
  have h₀ := (ha 0 (left_mem_Icc.mpr hu.le)).2
  rw [f.start] at h₀
  have hx : pt v r ≠ 0 := norm_pos_iff.mp (by rw [norm_pt D.unit hr.le]; exact hr)
  have hl := (ha t ⟨ht'.le,ht.2⟩).1
  obtain ⟨T,hT⟩ := D.first hx h₀.le ⟨t,ht',hl,y,hy,he⟩
  have hTt := le_of_not_gt fun h' => hT.avoid t ⟨ht',h'⟩ ⟨y,hy,he⟩
  exact data_of_hit D hs hr hT fun s h' => (ha _ ⟨h'.1,h'.2.trans (hTt.trans ht.2)⟩).2

theorem seed_exists (D : Disk f b F v R) (B : Disk b f H v R) (hp : 0 < R)
    (hs : ∀ s ∈ Ioc 0 R, 0 < Cycle.speed F v (pt v s)) :
    ∃ r : ℚ, Seed f F v R r := by
  obtain ⟨c,hc,hc'⟩ := exists_between hp
  obtain ⟨δ,hδ,hd⟩ := B.shrink hc hc'
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (lt_min hδ hp)
  have hx := norm_pt D.unit hr.le
  have hn : pt v r ≠ 0 := norm_pos_iff.mp (hr.trans_eq hx.symm)
  have hh := hd (pt v r) (hx.trans_lt (lt_min_iff.mp hr').1)
  obtain ⟨T,hT⟩ := D.first hn (hx.trans_le (lt_min_iff.mp hr').2.le)
    (D.exists_hit hc' hn fun _ ht hl h => (hh _ ht hl h).le)
  refine ⟨r,data_of_hit D hs hr hT ?_⟩
  intro t ht
  exact (hh _ ht.1 (live_mono hT.live ht)
    (fun s hs => hT.avoid s ⟨hs.1,hs.2.trans_le ht.2⟩)).trans hc'

end Plane.Slit
