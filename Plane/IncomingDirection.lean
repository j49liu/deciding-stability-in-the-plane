import Plane.IncomingSpokes
import Plane.IncomingSigns

/-! # Simultaneous incoming and outgoing tails have limiting directions -/

noncomputable section
namespace Plane.Transverse.Incoming
open Plane.Evolution Filter Set Topology

variable {f b : Evolution ℂ} {F : ℂ → ℂ} {x y : ℂ}

/-- A meeting makes the outgoing orbit homoclinic. -/
theorem meeting (hr : f.Reverses b) (hf : f.Attracted x) (hb : b.Attracted y)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (he : f.run x s = b.run y t) :
    f.Attracted y := by
  have ha : f.run x (s+t) = y := by
    rw [f.evolve _ _ _ hs ht (hf.1 _ (add_nonneg hs ht)),he,(hr.backward _ _ ht (hb.1 _ ht)).2]
  have h := add_nonneg hs ht
  refine ⟨fun u hu => ?_,(hf.2.comp (tendsto_atTop_add_const_left _ (s+t)
    (tendsto_id : Tendsto id atTop atTop))).congr' ?_⟩
  · rw [← ha]
    exact ((f.existence _ _ _ h hu).mp (hf.1 _ (add_nonneg h hu))).2
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  change f.run x (s+t+u) = f.run y u
  rw [f.evolve _ _ _ h hu (hf.1 _ (add_nonneg h hu)),ha]

/-- Either the two trajectories meet or their final arcs may be continued
separately to infinity. In the latter construction the outgoing arc follows
the reversed field and the incoming arc is traversed in reverse time. -/
theorem outgoing (hr : f.Reverses b) (hd : f.Solves F) (hg : b.Solves (-F))
    (ha : AnalyticAt ℝ F 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hf : f.Attracted x) (hb : b.Attracted y) : b.HasDirection y := by
  by_cases hm : ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ f.run x s = b.run y t
  · obtain ⟨s,t,hs,ht,h⟩ := hm
    exact direction hr hg ha.neg hy (meeting hr hf hb hs ht h) hb
  let R := min ‖x‖ ‖y‖
  have hR : 0 < R := lt_min (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
  obtain ⟨T,hT⟩ := cut hr hx hf hR (min_le_left ..)
  obtain ⟨U,hU⟩ := cut hr.symm hy hb hR (min_le_right ..)
  let α (s : ℝ) := extend (f.run x) T (-s)
  let β := extend (b.run y) U
  have hab (s t : ℝ) : α s ≠ β t := by
    intro he
    exact hm ⟨_,_,hT.start.trans (le_max_left ..),hU.start.trans (le_max_left ..),
      hT.equal hU he⟩
  have hdα (s : ℝ) (hs : ‖α s‖ < R) : HasDerivAt α ((-F) (α s)) s := by
    have h := hT.solve (F := F) (fun t ht => hd x t ht (hf.1 _ ht)) (-s) hs
    simpa [α,Function.comp_def] using h.scomp s (hasDerivAt_id' s).neg
  have ht := analytic_pair (α := α) (β := β) hR (hT.cont.comp continuous_neg) hU.cont ha.neg
    (hT.simple.comp neg_injective) hU.simple hab (fun s => hT.zero (-s)) hU.zero
    (hT.large.comp tendsto_neg_atTop_atBot) hU.large (hT.small.comp tendsto_neg_atBot_atTop)
    hU.small hdα (hU.solve (fun t ht => hg y t ht (hb.1 _ ht)))
  have hn (t : ℝ) (h : 0 ≤ t) : ‖β t‖ ≠ 0 := norm_ne_zero_iff.mpr (hU.zero t)
  obtain ⟨w,hw,ht'⟩ := ht.converges
    ((hU.cont.continuousOn.norm.inv₀ hn).smul hU.cont.continuousOn) (fun t h => by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (hn _ h)])
  refine ⟨w,hw,ht'.congr' ?_⟩
  filter_upwards [eventually_ge_atTop U] with t h
  simp only [Directions,β,past h]

end Plane.Transverse.Incoming
