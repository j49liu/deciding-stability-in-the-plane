import Plane.RayBarrier

/-! # Crossing a lower height before a solution can cease to exist -/

namespace Plane.Ray
open Evolution Set Filter Topology Metric

variable {F : ℂ → ℂ} {f : Evolution ℂ} {z : ℂ} {T a c : ℝ}

theorem attracted_after (ha : f.Attracted z) (hT : 0 ≤ T) :
    f.Attracted (f.run z T) := by
  have h (t : ℝ) (ht : 0 ≤ t) := ha.1 _ (add_nonneg hT ht)
  refine ⟨fun t ht => ((f.existence z T t hT ht).mp (h t ht)).2,?_⟩
  exact (ha.2.comp (tendsto_atTop_add_const_left _ T tendsto_id)).congr'
    ((eventually_ge_atTop (0:ℝ)).mono fun t ht => f.evolve z T t hT ht (h t ht))

theorem crosses (hl : f.live z T) (hT : 0 ≤ T) (hc : c ≤ z.im)
    (he : (f.run z T).im ≤ c) : ∃ t : ℝ, 0 ≤ t ∧ f.live z t ∧ (f.run z t).im = c := by
  have hy : ContinuousOn (fun t => (f.run z t).im) (Icc (0:ℝ) T) :=
    Complex.continuous_im.comp_continuousOn (continuous_run hl)
  have h0 : c ≤ (f.run z 0).im := by rwa [f.start]
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc' hT hy (show c ∈ _ from ⟨he,h0⟩)
  exact ⟨t,ht.1,live_mono hl ht,ht'⟩

theorem attracted_crosses (ha : f.Attracted z) (hc : 0 < c) (hy : c ≤ z.im) :
    ∃ t : ℝ, 0 ≤ t ∧ f.live z t ∧ (f.run z t).im = c := by
  obtain ⟨T,hT,h⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (ha.2.eventually (ball_mem_nhds _ hc))).exists
  exact crosses (ha.1 _ hT) hT hy ((Complex.im_le_norm _).trans (mem_ball_zero_iff.mp h).le)

namespace Data
variable (h : Data F) (hf : f.Solves F)
include h hf

theorem heights (hl : f.live z T) (hx : 0 < z.re) (hy : 0 < z.im)
    (hT : c ≤ (f.run z T).im) {s : ℝ} (hs : s ∈ Icc 0 T) :
    (f.run z s).im ∈ Icc c z.im := by
  have ha := (h.descending hf hl hx hy).antitoneOn
  have ht := hs.1.trans hs.2
  exact ⟨hT.trans (ha hs (right_mem_Icc.mpr ht) hs.2),
    by simpa only [f.start] using ha (left_mem_Icc.mpr ht) hs hs.1⟩

/-- A horizontal bound above the target height suffices for reaching it.
No global flow or global bound on the field is needed. -/
theorem bounded_crosses (hx : 0 < z.re) (hc : 0 < c) (hy : c ≤ z.im)
    (hb : ∀ t : ℝ, 0 ≤ t → f.live z t → c ≤ (f.run z t).im → (f.run z t).re ≤ a) :
    ∃ t : ℝ, 0 ≤ t ∧ f.live z t ∧ (f.run z t).im = c := by
  by_contra hn
  have ht (t : ℝ) (ht : 0 ≤ t) (hl : f.live z t) : c < (f.run z t).im :=
    lt_of_not_ge fun he => hn (crosses hl ht hy he)
  let S := closedBall (0:ℂ) (a+z.im) ∩ {w : ℂ | 0 ≤ w.re ∧ c ≤ w.im}
  have hs : IsCompact S := (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le continuous_const Complex.continuous_im))
  have hm (t : ℝ) (ht' : 0 ≤ t) (hl : f.live z t) : f.run z t ∈ S := by
    have hu := h.x_pos hf hl hx ht'
    have hv := ht t ht' hl
    have hv' := (h.heights hf hl hx (hc.trans_le hy) hv.le (right_mem_Icc.mpr ht')).2
    refine ⟨mem_closedBall_zero_iff.mpr ((Complex.norm_le_abs_re_add_abs_im _).trans ?_),
      hu.le,hv.le⟩
    rw [abs_of_pos hu,abs_of_pos (hc.trans hv)]
    exact add_le_add (hb _ ht' hl hv.le) hv'
  have hall := f.continuation z (a+z.im) fun t ht' hl =>
    mem_closedBall_zero_iff.mp (hm _ ht' hl).1
  obtain ⟨w,hw,hmax⟩ := hs.exists_isMaxOn ⟨_,hm _ le_rfl (f.initial _)⟩
    (Complex.continuous_im.comp h.lip.continuous).continuousOn
  have hd := h.down w hw.2.1 (hc.trans_le hw.2.2)
  obtain ⟨u,hu⟩ := exists_gt (z.im / (-(F w).im))
  have hp := (div_pos (hc.trans_le hy) (neg_pos.mpr hd)).trans hu
  have hl := hall u hp.le
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope (fun t => (f.run z t).im)
    (fun t => (F (f.run z t)).im) hp
    (Complex.continuous_im.comp_continuousOn (continuous_run hl))
    (fun _ ht' => dy hf hl (Ioo_subset_Icc_self ht'))
  rw [f.start,sub_zero] at he
  have hle : (F (f.run z v)).im ≤ (F w).im := hmax (hm _ hv.1.le (hall _ hv.1.le))
  rw [he] at hle
  linarith [(div_le_iff₀ hp).mp hle,(div_lt_iff₀ (neg_pos.mpr hd)).mp hu,ht u hp.le hl]

end Data
end Plane.Ray
