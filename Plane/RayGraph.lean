import Plane.RayHeight

/-!
# Order of trajectories at equal heights

The height on a compact arc of the right trajectory is a homeomorphism
onto its image. Comparing with this graph avoids any global assumption
on the scalar equation obtained by dividing by the vertical velocity.
-/

namespace Plane.Ray
open Evolution Set Filter Topology

variable {F : ℂ → ℂ} {f : Evolution ℂ} {z w : ℂ} {T S : ℝ}

namespace Data
variable (h : Data F) (hf : f.Solves F)
include h hf

private theorem left_at_height (hx : 0 < z.re) (hy : 0 < z.im)
    (hx' : z.re ≤ w.re) (hy' : z.im = w.im)
    (ha : f.Attracted w) (hn : ¬ f.Attracted z)
    (hT : 0 ≤ T) (hS : 0 ≤ S) (hl : f.live z S)
    (hgt : (f.run w T).im ≤ (f.run z S).im) :
    ∃ t ∈ Icc (0:ℝ) T, (f.run w t).im = (f.run z S).im ∧
      (f.run z S).re ≤ (f.run w t).re := by
  let y (t : ℝ) := (f.run w t).im
  have hc : ContinuousOn y (Icc 0 T) :=
    Complex.continuous_im.comp_continuousOn (continuous_run (ha.1 _ hT))
  have hm : StrictAntiOn y (Icc 0 T) :=
    h.descending hf (ha.1 _ hT) (hx.trans_le hx') (hy.trans_eq hy')
  have he := hc.domRestrict.isClosedEmbedding (injOn_iff_injective.mp hm.injOn)
  have hex (s : ℝ) (hs : s ∈ Icc 0 S) :
      ∃ t : Icc (0:ℝ) T, y t = (f.run z s).im := by
    have hh := h.heights hf hl hx hy hgt hs
    have hy₀ : (f.run z s).im ≤ y 0 := by
      unfold y; rw [f.start,← hy']; exact hh.2
    obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc' hT hc
      (show (f.run z s).im ∈ _ from ⟨hh.1,hy₀⟩)
    exact ⟨⟨t,ht⟩,ht'⟩
  let : Nonempty (Icc (0:ℝ) T) := ⟨⟨0,left_mem_Icc.mpr hT⟩⟩
  choose! τ hτ using hex
  have hτc : ContinuousOn τ (Icc 0 S) := by
    rw [he.isEmbedding.continuousOn_iff]
    exact (Complex.continuous_im.comp_continuousOn (continuous_run hl)).congr
      (fun s hs => hτ s hs)
  have hτ₀ : (τ 0:ℝ) = 0 := by
    apply hm.injOn (τ 0).2 (left_mem_Icc.mpr hT)
    rw [hτ 0 (left_mem_Icc.mpr hS),f.start,hy']
    simp [y,f.start]
  let d (s : ℝ) := (f.run z s).re - (f.run w (τ s)).re
  have hd : ContinuousOn d (Icc 0 S) :=
    (Complex.continuous_re.comp_continuousOn (continuous_run hl)).sub
      (Complex.continuous_re.comp_continuousOn ((continuous_run (ha.1 _ hT)).comp
        (continuous_subtype_val.comp_continuousOn hτc) (fun s _ => (τ s).2)))
  have hd₀ : d 0 ≤ 0 := by
    unfold d
    rw [hτ₀,f.start,f.start]
    exact sub_nonpos.mpr hx'
  refine ⟨τ S,(τ S).2,hτ S (right_mem_Icc.mpr hS),?_⟩
  by_contra! hbad
  obtain ⟨s,hs,heq⟩ := intermediate_value_Icc hS hd
    (show (0:ℝ) ∈ _ from ⟨hd₀,(sub_pos.mpr hbad).le⟩)
  have he' : f.run z s = f.run w (τ s) :=
    Complex.ext (sub_eq_zero.mp heq) (hτ s hs).symm
  apply hn
  apply f.attracted_of_entry hs.1 (live_mono hl hs)
  rw [he']
  exact attracted_after ha (τ s).2.1

/-- Every point to the left of a basin point on a positive horizontal
ray belongs to the basin. A neighborhood of attraction is enough. -/
theorem left (hs : ∃ r : ℝ, 0 < r ∧ ∀ p, ‖p‖ < r → f.Attracted p)
    (hx : 0 < z.re) (hy : 0 < z.im) (hx' : z.re ≤ w.re) (hy' : z.im = w.im)
    (ha : f.Attracted w) : f.Attracted z := by
  by_contra hn
  obtain ⟨r,hr,hsmall⟩ := hs
  obtain ⟨T,hT,ht⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (ha.2.eventually (Metric.ball_mem_nhds _ hr))).exists
  rw [dist_zero_right] at ht
  have hl := ha.1 _ hT
  have hpos := h.y_pos hf hl (hy.trans_eq hy') hT
  have hu : (f.run w T).im ≤ z.im := by
    rw [hy']
    exact (h.heights hf hl (hx.trans_le hx') (hy.trans_eq hy') le_rfl (right_mem_Icc.mpr hT)).2
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuous_run hl)
  have hd {S : ℝ} := h.left_at_height (S := S) hf hx hy hx' hy' ha hn hT
  have hb (s : ℝ) (hs : 0 ≤ s) (hl' : f.live z s)
      (hgt : (f.run w T).im ≤ (f.run z s).im) : (f.run z s).re ≤ M := by
    obtain ⟨t,ht,_,he⟩ := hd hs hl' hgt
    exact he.trans ((Complex.re_le_norm _).trans (hM _ ht))
  obtain ⟨S,hS,hls,he⟩ := h.bounded_crosses hf hx hpos hu hb
  obtain ⟨t,htt,hv,hle⟩ := hd hS hls he.ge
  have heq := (h.descending hf hl (hx.trans_le hx') (hy.trans_eq hy')).injOn
    htt (right_mem_Icc.mpr hT) (hv.trans he)
  subst t
  apply hn
  apply f.attracted_of_entry hS hls
  apply hsmall
  have hle' : ‖f.run z S‖^2 ≤ ‖f.run w T‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,he]
    exact add_le_add_left (mul_self_le_mul_self (h.x_pos hf hls hx hS).le hle) _
  exact (le_of_sq_le_sq hle' (norm_nonneg _)).trans_lt ht

end Data
end Plane.Ray
