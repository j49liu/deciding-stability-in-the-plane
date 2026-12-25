import Plane.FlowInversion

/-!
# Exterior entry and local asymptotic stability under inversion

One open ball that every forward orbit visits suffices. No invariance
of the ball is assumed. Compactness gives uniformly bounded excursions
and uniform eventual absorption of every bounded set. In particular,
the sufficiency direction needs no theorem about planar limit sets.
-/

namespace Plane.Evolution
open Filter Set Metric Topology

variable {E : Type*} [NormedAddCommGroup E] {f b g : Evolution E} {R : ℝ}

def Visits (f : Evolution E) (R : ℝ) :=
  ∀ x, ∃ t : ℝ, 0 ≤ t ∧ f.live x t ∧ ‖f.run x t‖ < R

variable [ProperSpace E]

theorem Visits.uniform (h : f.Visits R) (hf : f.ForwardComplete) (A : ℝ) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ x, ‖x‖ ≤ A → ∃ s ∈ Icc 1 N, ‖f.run x s‖ < R := by
  let V (t : ℝ) : Set E := {x | 1 ≤ t ∧ f.live x t ∧ ‖f.run x t‖ < R}
  have ho (t : ℝ) : IsOpen (V t) := by
    by_cases ht : 1 ≤ t
    · have hu : IsOpen {p : E × ℝ | f.live p.1 p.2 ∧ ‖f.run p.1 p.2‖ < R} :=
        f.continuous.isOpen_inter_preimage f.domain (isOpen_lt continuous_norm continuous_const)
      simpa [V,ht,preimage] using hu.preimage
        (continuous_id.prodMk (continuous_const (y := t)) : Continuous (fun x : E => (x,t)))
    · simp [V,ht]
  have hc : closedBall (0:E) A ⊆ ⋃ t, V t := by
    intro x _
    obtain ⟨t,ht,_,h'⟩ := h (f.run x 1)
    have hl := hf x (1+t) (by linarith)
    exact mem_iUnion.mpr ⟨1+t,by linarith,hl,by rw [f.evolve _ _ _ zero_le_one ht hl]; exact h'⟩
  obtain ⟨s,hs⟩ := (isCompact_closedBall _ _).elim_finite_subcover V ho hc
  obtain ⟨N,hN⟩ := s.finite_toSet.bddAbove
  refine ⟨max N 1,le_max_right ..,fun x hx => ?_⟩
  obtain ⟨t,ht,h1,_,he⟩ := mem_iUnion₂.mp (hs (mem_closedBall_zero_iff.mpr hx))
  exact ⟨t,⟨h1,(hN ht).trans (le_max_left ..)⟩,he⟩

private theorem compact_bound (hf : f.ForwardComplete) (A N : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, ‖x‖ ≤ A → ∀ t ∈ Icc 0 N, ‖f.run x t‖ ≤ M := by
  let K := closedBall (0:E) A ×ˢ Icc 0 N
  have hc : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hl : K ⊆ {p : E × ℝ | f.live p.1 p.2} := fun p hp => hf _ _ hp.2.1
  obtain ⟨M,hM⟩ := (hc.image_of_continuousOn (f.continuous.mono hl)).isBounded.exists_norm_le
  exact ⟨max M 1,lt_max_of_lt_right one_pos,fun x hx t ht =>
    (hM _ ⟨(x,t),⟨mem_closedBall_zero_iff.mpr hx,ht⟩,rfl⟩).trans (le_max_left ..)⟩

theorem Visits.excursions (h : f.Visits R) (hf : f.ForwardComplete) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, ‖x‖ ≤ R → ∀ t : ℝ, 0 ≤ t → ‖f.run x t‖ ≤ M := by
  obtain ⟨N,hN,hv⟩ := h.uniform hf R
  obtain ⟨M,hM,hb⟩ := compact_bound hf R N
  have bound (k : ℕ) : ∀ x, ‖x‖ ≤ R → ∀ t ∈ Icc (0:ℝ) k, ‖f.run x t‖ ≤ M := by
    induction k with
    | zero =>
      intro x hx t ht
      rw [Nat.cast_zero] at ht
      exact hb x hx t ⟨ht.1,by linarith [ht.2]⟩
    | succ k ih =>
      intro x hx t ht
      rcases le_total t N with he|he
      · exact hb x hx _ ⟨ht.1,he⟩
      obtain ⟨s,hs,hs'⟩ := hv x hx
      have h0 : 0 ≤ s := zero_le_one.trans hs.1
      have hts : t-s ∈ Icc (0:ℝ) k := by
        rw [Nat.cast_succ] at ht
        exact ⟨sub_nonneg.mpr (hs.2.trans he),by linarith [hs.1,ht.2]⟩
      have heq := f.evolve x s (t-s) h0 hts.1 (hf _ _ (add_nonneg h0 hts.1))
      rw [add_sub_cancel] at heq
      rw [heq]
      exact ih _ hs'.le _ hts
  refine ⟨M,hM,fun x hx t ht => ?_⟩
  obtain ⟨k,hk⟩ := exists_nat_gt t
  exact bound k x hx t ⟨ht,hk.le⟩

theorem Visits.absorption (h : f.Visits R) (hf : f.ForwardComplete) :
    ∃ M : ℝ, 0 < M ∧ ∀ A : ℝ, ∀ᶠ t in atTop, ∀ x, ‖x‖ ≤ A → ‖f.run x t‖ ≤ M := by
  obtain ⟨M,hM,hb⟩ := h.excursions hf
  refine ⟨M,hM,fun A => ?_⟩
  obtain ⟨N,hN,hv⟩ := h.uniform hf A
  filter_upwards [eventually_ge_atTop N] with t ht
  intro x hx
  obtain ⟨s,hs,hs'⟩ := hv x hx
  have h0 : 0 ≤ s := zero_le_one.trans hs.1
  have ht' := sub_nonneg.mpr (hs.2.trans ht)
  have heq := f.evolve x s (t-s) h0 ht' (hf _ _ (add_nonneg h0 ht'))
  rw [add_sub_cancel] at heq
  rw [heq]
  exact hb _ hs'.le _ ht'

theorem Visits.images (h : f.Visits R) (hf : f.ForwardComplete) (A : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, ‖x‖ ≤ A → ∀ t : ℝ, 0 ≤ t → ‖f.run x t‖ ≤ M := by
  obtain ⟨M,hM,hb⟩ := h.absorption hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hb A)
  obtain ⟨L,hL,hl⟩ := compact_bound hf A N
  refine ⟨max M L,lt_max_of_lt_left hM,fun x hx t ht => ?_⟩
  rcases le_total t N with hn|hn
  · exact (hl x hx t ⟨ht,hn⟩).trans (le_max_right ..)
  · exact (hN t hn x hx).trans (le_max_left ..)


variable [InnerProductSpace ℝ E]

theorem Inverted.las_of_visits (h : Inverted f b g) (hv : f.Visits R) : g.LAS := by
  constructor
  · intro ε he
    obtain ⟨M,hM,hbound⟩ := hv.images h.original ε⁻¹
    refine ⟨M⁻¹,inv_pos.mpr hM,fun x hx t ht => ⟨h.inverted _ _ ht,?_⟩⟩
    by_cases hx0 : x = 0
    · simpa [hx0,g.fixed _ ht] using he
    have hlarge : M < ‖invPoint x‖ := by
      rw [invPoint_norm]
      exact (lt_inv_comm₀ (norm_pos_iff.mpr hx0) hM).mp hx
    have hstay : ε⁻¹ < ‖b.run (invPoint x) t‖ := by
      by_contra! hn
      have hsmall := hbound _ hn t ht
      rw [(h.reverse.backward _ _ ht (h.backward _ _ ht)).2] at hsmall
      exact not_le_of_gt hlarge hsmall
    have heq := h.formula (invPoint x) t ht
    rw [invPoint_twice] at heq
    rw [heq,invPoint_norm]
    exact (inv_lt_comm₀ ((inv_pos.mpr he).trans hstay) he).mpr hstay
  · obtain ⟨M,hM,hb⟩ := hv.absorption h.original
    refine ⟨M⁻¹,inv_pos.mpr hM,fun x hx => ?_⟩
    by_cases hx0 : x = 0
    · subst x
      exact ⟨g.origin,tendsto_const_nhds.congr' ((eventually_ge_atTop (0:ℝ)).mono
        fun t ht => (g.fixed _ ht).symm)⟩
    have hlarge : M < ‖invPoint x‖ := by
      rw [invPoint_norm]
      exact (lt_inv_comm₀ (norm_pos_iff.mpr hx0) hM).mp hx
    rw [← invPoint_twice x]
    apply h.attracted
    refine ⟨h.backward _,tendsto_atTop.mpr fun A => ?_⟩
    filter_upwards [hb A,eventually_ge_atTop (0:ℝ)] with t hbt ht
    by_contra! hn
    have hu := hbt _ hn.le
    rw [(h.reverse.backward _ _ ht (h.backward _ _ ht)).2] at hu
    exact hlarge.not_ge hu

theorem Inverted.visits_of_las (h : Inverted f b g) (hl : g.LAS) :
    ∃ R, 0 < R ∧ f.Visits R := by
  obtain ⟨δ,hd,hδ⟩ := hl.2
  let r := δ/2
  have hr := half_pos hd
  refine ⟨r⁻¹,inv_pos.mpr hr,fun x => ?_⟩
  by_cases hx : x = 0
  · subst x
    exact ⟨0,le_rfl,f.initial _,by rw [f.start,norm_zero]; exact inv_pos.mpr hr⟩
  have hp : 0 < ‖invPoint x‖ := norm_pos_iff.mpr (mt invPoint_zero_iff.mp hx)
  obtain ⟨N,hN⟩ := g.uniform_on_compact (isCompact_closedBall (0:E) r) hl.1
    (fun y hy => hδ _ ((mem_closedBall_zero_iff.mp hy).trans_lt (half_lt_self hd))) hp
  have hn : (0:ℝ) ≤ N := by positivity
  refine ⟨N,hn,h.original _ _ hn,?_⟩
  by_contra! hbad
  have hsmall : invPoint (f.run x N) ∈ closedBall (0:E) r := by
    rw [mem_closedBall_zero_iff,invPoint_norm]
    exact (inv_le_comm₀ ((inv_pos.mpr hr).trans_le hbad) hr).mpr hbad
  have hh := (hN N le_rfl _ hsmall).2
  rw [h.formula _ _ hn,(h.reverse.forward _ _ hn (h.original _ _ hn)).2] at hh
  exact (lt_irrefl _ hh)

theorem Inverted.las_iff_visits (h : Inverted f b g) :
    g.LAS ↔ ∃ R, 0 < R ∧ f.Visits R :=
  ⟨h.visits_of_las,fun ⟨_,_,hv⟩ => h.las_of_visits hv⟩

end Plane.Evolution
