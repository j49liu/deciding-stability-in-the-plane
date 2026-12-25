import Plane.ChordTriple
import Plane.TransverseOrder
import Plane.LoopRaysAnalytic

/-! # The order of crossings of a simple plane curve

If the middle crossing were a strict maximum, follow the angle W along
each of the two arcs toward the endpoints. Continuity would force W at
the same triple of crossings to be both nonnegative and at most −π.
-/
namespace Plane.Transverse
open Set Real Filter Topology

theorem angle_no_peak : NoPeak := by
  intro γ a b x y z _ hc hi hd hx hy hz hxy hyz hl hr hA hC
  obtain ⟨l,h₁,h₂⟩ := normalized hc hi (hx.1.trans_lt hxy) hy.2.1 (hd y hy)
  have h₃ := l.leftRatio hx.1 hy hz hyz hl hC
  have h₄ := l.rightRatio hx hy hxy hr hA
  have H₁ : ContinuousOn (fun s => l.L (s,z)) (Icc x y) :=
    l.cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hs =>
      ⟨hx.1.trans hs.1,hs.2.trans_lt hyz⟩
  have H₂ : ContinuousOn (fun t => l.L (x,t)) (Icc y z) :=
    l.cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ht =>
      ⟨hx.1,hxy.trans_le ht.1⟩
  have H₃ : ContinuousOn (fun s => l.L (s,y)) (Ico x y) :=
    l.cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hs =>
      ⟨hx.1.trans hs.1,hs.2⟩
  have H₄ : ContinuousOn (fun t => l.L (y,t)) (Ioc y z) :=
    l.cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ht => ⟨hy.1,ht.1⟩
  have H : 0 ≤ (l.W x y z).im := by
    refine left_bound (q := fun s => l.W s y z) hxy hC ((H₃.add continuousOn_const).sub (H₁.mono Ico_subset_Icc_self)) h₃ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hxy,(hd x hx).filter_mono nhdsWithin_le_nhds]
        with u hu h using h.2 hu.1
    have hu : Tendsto (fun s => (l.L (s,z)).im) (𝓝[<] y) (𝓝 (l.L (y,z)).im) :=
      ((Complex.continuous_im.comp_continuousOn H₁) y (right_mem_Icc.mpr hxy.le)).mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hxy) Ioo_subset_Icc_self))
    filter_upwards [Ioo_mem_nhdsLT hxy,h₁,(hd y hy).filter_mono nhdsWithin_le_nhds,
      hu.eventually (Ioo_mem_nhds (sub_lt_self _ pi_pos) (lt_add_of_pos_right _ pi_pos))]
      with u hu hv hw he
    refine principal_of_small_error hv ?_ ((h₃ u hu).signs.2.mpr (hw.1 hu.2))
    simp only [Lift.W,Complex.sub_im,Complex.add_im]
    constructor <;> linarith [he.1,he.2]
  have K : (l.W x y z).im ≤ -π := by
    refine right_bound (γ := fun t => -γ t) hyz (neg_lt_neg hA)
      ((continuousOn_const.add H₄).sub (H₂.mono Ioc_subset_Icc_self)) h₄ ?_ ?_
    · have hu : Tendsto (fun t => (l.L (x,t)).im) (𝓝[>] y) (𝓝 (l.L (x,y)).im) :=
        ((Complex.continuous_im.comp_continuousOn H₂) y (left_mem_Icc.mpr hyz.le)).mono_left
          (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hyz) Ioo_subset_Icc_self))
      filter_upwards [Ioo_mem_nhdsGT hyz,h₂,(hd y hy).filter_mono nhdsWithin_le_nhds,
        hu.eventually (Ioo_mem_nhds (sub_lt_self _ pi_pos) (lt_add_of_pos_right _ pi_pos))]
        with t ht hv hw he
      refine principal_of_small_error hv ?_ ((h₄ t ht).signs.2.mpr (neg_neg_of_pos (hw.2 ht.1)))
      simp only [Lift.W,Complex.sub_im,Complex.add_im]
      constructor <;> linarith [he.1,he.2]
    · filter_upwards [Ioo_mem_nhdsLT hyz,(hd z hz).filter_mono nhdsWithin_le_nhds]
        with t ht h using neg_pos.mpr (h.1 ht.2)
  linarith [pi_pos]

theorem crossing_order : OrderLaw := order_of_noPeak angle_no_peak

open Evolution

theorem ordered_sections {G : ℂ → ℂ} {f b : Evolution ℂ}
    (hc : Continuous G) (hz : ∀ z, z ≠ 0 → G z ≠ 0)
    (hf : f.ForwardComplete) (hb : b.ForwardComplete) (hr : Reverses f b)
    (hg : f.Solves G) : f.OrderedSections b :=
  ordered crossing_order hc hz hf hb hr hg

theorem analytic_stability {G : ℂ → ℂ} {f b : Evolution ℂ}
    (ha : AnalyticAt ℝ G 0) (hc : Continuous G) (hz : ∀ z, z ≠ 0 → G z ≠ 0)
    (hr : Reverses f b) (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    (hg : b.Solves G) (ht : ∃ δ : ℝ, 0 < δ ∧ ∀ x, ‖x‖ < δ → f.Attracted x) :
    f.LS ↔ ∀ x, x ≠ 0 → b.Attracted x → ¬ b.HasDirection x :=
  ls_iff_no_outgoing crossing_order ha hc hz hr hf hb hg ht

end Plane.Transverse
