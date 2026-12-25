import Plane.FlowInversion

/-!
# Limit sets in the punctured plane

The two ends of the punctured plane are zero and infinity. A third
possibility would give an accumulation point in a compact annulus.
A long visit to one end followed by a return to the annulus yields a
point in the same limit set whose negative orbit stays on that side
of a separating level. The extraction works on any compact level.
-/

open Set Filter Metric Topology

namespace Plane.Evolution

variable {E : Type*} [NormedAddCommGroup E] {f b : Evolution E}

theorem continuous_at_time {x : E} {t : ℝ} (hl : f.live x t) :
    ContinuousAt (fun z => f.run z t) x := by
  have hc := f.continuous.continuousAt (f.domain.mem_nhds
    (show (x,t) ∈ {p : E × ℝ | f.live p.1 p.2} from hl))
  exact hc.tendsto.comp (show Tendsto (fun w : E => (w,t)) (𝓝 x) (𝓝 (x,t)) from
    continuousAt_id.prodMk_nhds continuousAt_const)

theorem ForwardComplete.pole_or_cluster [ProperSpace E] (hf : f.ForwardComplete)
    (x : E) : (f.Attracted x ∨ f.Escapes x) ∨
      ∃ y, y ≠ 0 ∧ MapClusterPt y atTop (f.run x) := by
  by_cases ha : Tendsto (f.run x) atTop (𝓝 0)
  · exact .inl (.inl ⟨hf _,ha⟩)
  by_cases he : Tendsto (fun t => ‖f.run x t‖) atTop atTop
  · exact .inl (.inr ⟨hf _,he⟩)
  rw [Metric.tendsto_atTop] at ha
  rw [Filter.tendsto_atTop] at he
  push Not at ha he
  obtain ⟨ε,hε,ha⟩ := ha
  obtain ⟨R,hR⟩ := he
  let K := closedBall (0 : E) (max ε R) ∩ {y : E | ε ≤ ‖y‖}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hhit : ∃ᶠ t in atTop, f.run x t ∈ K := by
    rw [frequently_atTop]
    intro T
    obtain ⟨u,hu,hu'⟩ := frequently_atTop.mp hR (max T 0)
    obtain ⟨huT,hu0⟩ := max_le_iff.mp hu
    rcases le_total ε ‖f.run x u‖ with hle | hle
    · exact ⟨u, huT, mem_closedBall_zero_iff.mpr (hu'.le.trans (le_max_right _ _)), hle⟩
    obtain ⟨v,hv,hv'⟩ := ha u
    rw [dist_zero_right] at hv'
    have hc := (continuous_run (hf x v (hu0.trans hv))).norm.mono
      (Icc_subset_Icc hu0 (le_refl v))
    obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hv hc (show ε ∈ _ from ⟨hle,hv'⟩)
    exact ⟨t, huT.trans ht.1, mem_closedBall_zero_iff.mpr
      (ht'.le.trans (le_max_left _ _)),ht'.ge⟩
  obtain ⟨y,hy,hy'⟩ := hK.exists_mapClusterPt_of_frequently hhit
  exact .inr ⟨y,norm_pos_iff.mp (hε.trans_le hy.2),hy'⟩

/-- First zero of a continuous function starting below zero. -/
private theorem first_level {a T : ℝ} {p : ℝ → ℝ} (ha : a ≤ T)
    (hc : ContinuousOn p (Icc a T)) (hneg : p a < 0) (hpos : 0 < p T) :
    ∃ s ∈ Icc a T, p s = 0 ∧ ∀ t ∈ Icc a s, p t ≤ 0 := by
  let K := Icc a T ∩ p ⁻¹' {0}
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc ha hc (show (0:ℝ) ∈ _ from ⟨hneg.le,hpos.le⟩)
  obtain ⟨s,hs,hmin⟩ := hK.exists_isLeast ⟨u,hu,hu'⟩
  refine ⟨s,hs.1,hs.2,?_⟩
  intro t ht
  by_contra! hgt
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc ht.1
    (hc.mono (Icc_subset_Icc_right (ht.2.trans hs.1.2))) (show (0:ℝ) ∈ _ from ⟨hneg.le,hgt.le⟩)
  have hsv := hmin (show v ∈ K from ⟨⟨hv.1,(hv.2.trans ht.2).trans hs.1.2⟩,hv'⟩)
  have hst : s = t := le_antisymm (hsv.trans hv.2) ht.2
  exact hgt.ne (hst ▸ (show p s = 0 from hs.2).symm)


private theorem ForwardComplete.late_exit (hf : f.ForwardComplete)
    {x y : E} (h : MapClusterPt y atTop (f.run x))
    {p : E → ℝ} (hp : Continuous p)
    (hy : 0 < p y) (hneg : ∀ᶠ t in atTop, p (f.run y t) < 0)
    (n : ℝ) (hn : 0 ≤ n) :
    ∃ T : ℝ, n ≤ T ∧ p (f.run x T) = 0 ∧ ∀ t ∈ Icc (0:ℝ) n, p (f.run x (T-t)) ≤ 0 := by
  obtain ⟨a,hap⟩ := eventually_atTop.mp (hneg.and (eventually_ge_atTop 0))
  have ha := (hap a le_rfl).2
  let V := {z : E × ℝ | f.live z.1 z.2 ∧ p (f.run z.1 z.2) < 0}
  have ho : IsOpen V :=
    f.continuous.isOpen_inter_preimage f.domain (isOpen_lt hp continuous_const)
  have hsub : ({y} : Set E) ×ˢ Icc a (a+n) ⊆ V := by
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    change z = y at hz
    subst z
    exact ⟨hf _ _ (ha.trans ht.1), (hap _ ht.1).1⟩
  obtain ⟨u,v,hu,_,huy,hv,huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc ho hsub
  have hvisit : ∃ᶠ s in atTop, f.run x s ∈ u :=
    h.frequently (hu.mem_nhds (huy (mem_singleton y)))
  obtain ⟨s,hs,hs'⟩ := frequently_atTop.mp hvisit 0
  have hsegment (t : ℝ) (ht : t ∈ Icc (s+a) (s+a+n)) : p (f.run x t) < 0 := by
    have hts : t-s ∈ Icc a (a+n) := by constructor <;> linarith [ht.1,ht.2]
    have ht' := (huv (show (f.run x s,t-s) ∈ u ×ˢ v from ⟨hs',hv hts⟩)).2
    have heq := f.evolve x s (t-s) hs (ha.trans hts.1) (hf _ _ (add_nonneg hs (ha.trans hts.1)))
    rw [add_sub_cancel] at heq
    rw [heq]
    exact ht'
  have hreturn : ∃ᶠ t in atTop, 0 < p (f.run x t) :=
    h.frequently ((isOpen_lt continuous_const hp).mem_nhds hy)
  obtain ⟨S,hS,hS'⟩ := frequently_atTop.mp hreturn (s+a+n)
  have hst := (le_add_of_nonneg_right hn : s+a ≤ s+a+n)
  have hsa := add_nonneg hs ha
  have hc := hp.comp_continuousOn ((continuous_run (hf x S (hsa.trans (hst.trans hS)))).mono
    (Icc_subset_Icc hsa (le_refl S)))
  obtain ⟨T,hT,heq,hstay⟩ := first_level (hst.trans hS) hc (hsegment _ (left_mem_Icc.mpr hst)) hS'
  have hbig : s+a+n ≤ T := le_of_not_gt fun hlt => (hsegment T ⟨hT.1,hlt.le⟩).ne heq
  refine ⟨T, by linarith, heq, ?_⟩
  intro t ht
  exact hstay _ ⟨by linarith [ht.2], sub_le_self T ht.1⟩


/-- If an orbit accumulates at a point that moves permanently into the
negative side of a compact level, then that orbit also accumulates on
the level at a point that stays on the nonpositive side in reverse time. -/
theorem Reverses.limit_boundary (hr : Reverses f b)
    (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    {x y : E} (h : MapClusterPt y atTop (f.run x))
    {p : E → ℝ} (hp : Continuous p) (hK : IsCompact {z | p z = 0})
    (hy : 0 < p y) (hneg : ∀ᶠ t in atTop, p (f.run y t) < 0) :
    ∃ z, p z = 0 ∧ MapClusterPt z atTop (f.run x) ∧
      ∀ t : ℝ, 0 ≤ t → p (b.run z t) ≤ 0 := by
  choose T ht heq hstay using fun n : ℕ =>
    hf.late_exit h hp hy hneg (n:ℝ) (Nat.cast_nonneg n)
  have hT : Tendsto T atTop atTop := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  have hfreq : ∃ᶠ n in atTop, (f.run x ∘ T) n ∈ {z | p z = 0} :=
    (Eventually.of_forall heq).frequently
  obtain ⟨z,hz,hz'⟩ := hK.exists_mapClusterPt_of_frequently hfreq
  refine ⟨z,hz,MapClusterPt.of_comp hT hz',?_⟩
  intro t ht0
  by_contra! hpos
  have hc : ContinuousAt (fun w => p (b.run w t)) z := hp.continuousAt.comp
    (continuous_at_time (hb z t ht0))
  have hver : ∃ᶠ n in atTop, 0 < p (b.run (f.run x (T n)) t) :=
    hz'.frequently (hc.eventually (lt_mem_nhds hpos))
  obtain ⟨n,hn,hn'⟩ := (hver.and_eventually
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t))).exists
  have htn := hn'.trans (ht n)
  rw [hr.backward_from (hf _ _ (ht0.trans htn)) ⟨ht0,htn⟩] at hn
  exact not_le_of_gt hn (hstay n t ⟨ht0,hn'⟩)

end Plane.Evolution
