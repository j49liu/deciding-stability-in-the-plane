import Plane.FlowSection
import Plane.FlowDerivative
import Plane.ScoreFamily

/-! # Backward escape by successive monotone quantities
If the first squared coordinate monitored along an orbit can stop
increasing, its zero set leaves a second strictly increasing coordinate.
-/
namespace Plane.Evolution
open Set Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] {b : Evolution E}

theorem cluster_constant {x y : E} (h : MapClusterPt y atTop (b.run x))
    {V : E → ℝ} (hv : Continuous V)
    (hm : MonotoneOn (fun t => V (b.run x t)) (Ici 0)) :
    (∀ s, 0 ≤ s → V (b.run x s) ≤ V y) ∧
      ∀ t, 0 ≤ t → b.ForwardComplete → V (b.run y t) = V y := by
  have le (s : ℝ) (hs : 0 ≤ s) : V (b.run x s) ≤ V y := by
    by_contra! hc
    obtain ⟨r,hr,hr'⟩ := frequently_atTop.mp (h.frequently
      ((hv.tendsto y).eventually (gt_mem_nhds hc))) s
    exact (not_lt.mpr (hm hs (hs.trans hr) hr)) hr'
  refine ⟨le,fun t ht hb => le_antisymm ?_ ?_⟩
  · by_contra! hc
    obtain ⟨s,hs,he⟩ := frequently_atTop.mp ((hb.cluster_forward h ht).frequently
      ((hv.tendsto _).eventually (lt_mem_nhds hc))) 0
    exact (not_lt.mpr (le s hs)) he
  · by_contra! hc
    obtain ⟨r,hr,hr'⟩ := frequently_atTop.mp (h.frequently
      ((hv.tendsto y).eventually (lt_mem_nhds hc))) 0
    have hlate := (hv.continuousAt.comp (continuous_at_time (hb y t ht))).tendsto
    obtain ⟨u,hu,hu'⟩ := frequently_atTop.mp (h.frequently
      (hlate.eventually (gt_mem_nhds hr'))) r
    have hp := hr.trans hu
    exact (not_lt.mpr (hm hr (hp.trans (le_add_of_nonneg_right ht))
      (hu.trans (le_add_of_nonneg_right ht)))) (by
        dsimp only
        rw [b.evolve x u t hp ht (hb _ _ (add_nonneg hp ht))]
        exact hu')

theorem zero_rate {x y : E} (hb : b.ForwardComplete)
    (h : MapClusterPt y atTop (b.run x)) {V W : E → ℝ}
    (hv : Continuous V) (hd : ∀ z t, 0 ≤ t → HasDerivAt (fun s => V (b.run z s))
      (W (b.run z t)) t)
    (hm : MonotoneOn (fun t => V (b.run x t)) (Ici 0)) :
    W y = 0 := by
  have he := (cluster_constant h hv hm).2
  have hd' := (hd y 0 le_rfl).hasDerivWithinAt (s := Ici 0)
  have hs : (fun s => V (b.run y s)) =ᶠ[𝓝[≥] (0:ℝ)] (fun _ => V y) :=
    by filter_upwards [self_mem_nhdsWithin] with s hs using he s hs hb
  have hc := (hasDerivAt_const (0:ℝ) (V y)).hasDerivWithinAt.congr_of_eventuallyEq
    hs (by simp [b.start])
  have heq := (hd'.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    (hc.derivWithin (uniqueDiffWithinAt_Ici _))
  rwa [b.start] at heq



theorem successive [ProperSpace E] (hb : b.ForwardComplete)
    {V W P Q : E → ℝ} (hv : Continuous V) (hw : Continuous W)
    (dv : ∀ z t, 0 ≤ t → HasDerivAt (fun s => V (b.run z s)) (P (b.run z t)) t)
    (dw : ∀ z t, 0 ≤ t → HasDerivAt (fun s => W (b.run z s)) (Q (b.run z t)) t)
    (hp : ∀ z, 0 ≤ P z ∧ (P z = 0 → V z = 0))
    (hq : ∀ z, V z = 0 → 0 ≤ Q z ∧ (Q z = 0 → W z = 0))
    (hn : ∀ z, 0 ≤ V z ∧ 0 ≤ W z ∧ (V z = 0 → W z = 0 → z = 0))
    (x : E) (hx : x ≠ 0) : b.Escapes x := by
  have hnc (y : E) (h : MapClusterPt y atTop (b.run x)) : False := by
    have hm : MonotoneOn (fun t => V (b.run x t)) (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun t ht => (dv _ _ ht).continuousAt.continuousWithinAt)
        (fun t ht => (dv _ _ (interior_subset ht)).hasDerivWithinAt)
        (fun _ _ => (hp _).1)
    have hy := (hp y).2 (zero_rate hb h hv dv hm)
    have hzero (t : ℝ) (ht : 0 ≤ t) : V (b.run x t) = 0 :=
      le_antisymm (((cluster_constant h hv hm).1 t ht).trans hy.le) (hn _).1
    have hm' : MonotoneOn (fun t => W (b.run x t)) (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun t ht => (dw _ _ ht).continuousAt.continuousWithinAt)
        (fun t ht => (dw _ _ (interior_subset ht)).hasDerivWithinAt)
        (fun t ht => (hq _ (hzero _ (interior_subset ht))).1)
    have hy' := (hq y hy).2 (zero_rate hb h hw dw hm')
    have hx' := (cluster_constant h hw hm').1 0 le_rfl
    rw [b.start,hy'] at hx'
    exact hx ((hn x).2.2 (by simpa [b.start] using hzero 0 le_rfl)
      (le_antisymm hx' (hn x).2.1))
  rcases hb.pole_or_cluster x with (ha | he) | ⟨y,_,hy⟩
  · exact (hnc _ ha.2.mapClusterPt).elim
  · exact he
  · exact (hnc _ hy).elim

end Plane.Evolution
