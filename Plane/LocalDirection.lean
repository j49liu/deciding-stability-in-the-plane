import Plane.CycleLimit
import Plane.OscMaximal

/-! # Homoclinic obstruction without global existence or global isolation -/
namespace Plane.Transverse
open Plane.Evolution Filter Set Topology Metric
variable {f b : Evolution ℂ} {G : ℂ → ℂ} {x : ℂ} {R : ℝ}

theorem live_splice (hr : Reverses f b) (hf : f.Attracted x) (hb : b.Attracted x)
    (t u : ℝ) (hu : 0 ≤ u) : b.live (splice f b x t) u := by
  rw [splice]
  split
  · rename_i ht
    exact ((b.existence x _ _ ht hu).mp (hb.1 _ (add_nonneg ht hu))).2
  rename_i ht
  have h : 0 ≤ -t := by linarith
  obtain ⟨hl,he⟩ := hr.forward _ _ h (hf.1 _ h)
  rcases le_total u (-t) with hu'|hu'
  · exact live_mono hl ⟨hu,hu'⟩
  have hp := sub_nonneg.mpr hu'
  simpa using (b.existence _ _ _ h hp).mpr ⟨hl,by rw [he]; exact hb.1 _ hp⟩

theorem direction (hr : Reverses f b) (hg : b.Solves G) (ha : AnalyticAt ℝ G 0)
    (hx : x ≠ 0) (hf : f.Attracted x) (hb : b.Attracted x) : b.HasDirection x := by
  have hl := live_splice hr hf hb
  have hs := analytic_ray crossing_order ha (injective_on hr hl hx hf hb) (splice_ne hr hx hf hb)
    (splice_top f hb) (splice_bot b hf) (deriv_on hr hl hf hg)
  have ht : RayTest (b.Directions x) := by
    intro w hw
    have h := hs w ((hw.and_eventually (eventually_ge_atTop (0:ℝ))).mono fun t h => by
      simpa only [splice,ite_eq_left h.2,Directions] using h.1)
    filter_upwards [h,eventually_ge_atTop (0:ℝ)] with t h h'
    simpa only [splice,ite_eq_left h',Directions] using h
  have hn (t : ℝ) (h : 0 ≤ t) : ‖b.run x t‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (hr.symm.nonzero hx h (hb.1 _ h))
  have hc : ContinuousOn (b.run x) (Ici 0) :=
    fun t h => (hg x t h (hb.1 _ h)).continuousAt.continuousWithinAt
  apply ht.converges ((hc.norm.inv₀ hn).smul hc)
  intro t h
  rw [Directions,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (hn _ h)]

theorem cluster_ne (h : f.Trapped x R) (hn : ¬ f.Attracted x) :
    ∃ y, y ≠ 0 ∧ MapClusterPt y atTop (f.run x) := by
  have hv : ¬ Tendsto (f.run x) atTop (𝓝 0) := fun hv => hn ⟨fun _ ht => (h _ ht).1,hv⟩
  rw [Metric.tendsto_atTop] at hv
  push Not at hv
  obtain ⟨ε,hε,hh⟩ := hv
  let K := closedBall (0:ℂ) R ∩ {z | ε ≤ dist z 0}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hv : ∃ᶠ t in atTop, f.run x t ∈ K := by
    refine frequently_atTop.mpr fun T => ?_
    obtain ⟨t,ht,ht'⟩ := hh (max T 0)
    exact ⟨t,(max_le_iff.mp ht).1,
      mem_closedBall_zero_iff.mpr (h t (max_le_iff.mp ht).2).2,ht'⟩
  obtain ⟨y,hy,hy'⟩ := hk.exists_mapClusterPt_of_frequently hv
  exact ⟨y,dist_pos.mp (hε.trans_le hy.2),hy'⟩

theorem connection (hc : Continuous G) (hd : b.Solves G) (hr : f.Reverses b)
    (hx : x ≠ 0) (h : b.Trapped x R)
    (hz : ∀ z, z ≠ 0 → ‖z‖ ≤ R → G z ≠ 0)
    (ha : ∀ z, z ≠ 0 → b.Trapped z R → ¬ b.Returns z) :
    ∃ y, y ≠ 0 ∧ b.Trapped y R ∧ b.Attracted y := by
  by_cases hn : b.Attracted x
  · exact ⟨x,hx,h,hn⟩
  obtain ⟨y,hy,hc'⟩ := cluster_ne h hn
  have hy' := Cycle.trap_cluster h hc'
  refine ⟨y,hy,hy',?_⟩
  by_contra hn'
  obtain ⟨z,hz',h⟩ := cluster_ne hy' hn'
  exact Cycle.no_chain hc hd hr.symm ‹b.Trapped x R› hx hz ha hc' hy h hz'

end Plane.Transverse
