import Plane.WindingTangent
import Plane.FlowLocal
import Plane.FlowDerivative

namespace Plane.Winding
open Set Complex Filter Topology Evolution

theorem turning {γ V : ℝ → ℂ} {T : ℝ} (ht : 0 < T)
    (hc : ContinuousOn V (Ici 0)) (hd : ∀ t, 0 ≤ t → HasDerivAt γ (V t) t)
    (hn : ∀ t, 0 ≤ t → V t ≠ 0)
    (hp : ∀ t, 0 ≤ t → γ (T+t) = γ t) (hv : ∀ t, 0 ≤ t → V (T+t) = V t)
    (hi : ∀ t, 0 ≤ t → ∀ u ∈ Ioo 0 T, γ (t+u) ≠ γ t) : ¬ Null T V := by
  intro h
  have hm := half_pos ht
  have ha : Null T (fun t => avg V (t,0)) := by
    obtain ⟨L,hL,hg,hE⟩ := h
    exact ⟨L,hL,hg,fun t hs => (hE t hs).trans (avg_zero hs.1).symm⟩
  have hs {a d : ℝ} (ha : 0 ≤ a) (hd' : 0 ≤ d) := avg_secant hc hd ha hd'
  have hb := transport ht.le hm.le (avg_cont hc).continuousOn (by
    intro t ht' u hu
    rcases hu.1.eq_or_lt with he|hlt
    · rw [← he,avg_zero ht'.1]; exact hn t ht'.1
    intro he
    have hh := hs ht'.1 hu.1
    rw [he,smul_zero,eq_comm,sub_eq_zero] at hh
    exact hi t ht'.1 u ⟨hlt,hu.2.trans_lt (half_lt_self ht)⟩ hh) (by
    intro u hu
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    have hp' := mul_nonneg hr.1 hu.1
    simp only [zero_add,max_eq_left hp',max_eq_left (add_nonneg ht.le hp'),hv _ hp']) ha
  refine antipodal ht ?_ hb
  intro t h
  apply (smul_right_injective ℂ hm.ne')
  change (T/2) • avg V (t+T/2,T/2) = (T/2) • -avg V (t,T/2)
  rw [smul_neg,hs (add_nonneg h.1 hm.le) hm.le, hs h.1 hm.le,add_assoc,add_halves,
    add_comm t T,hp _ h.1,neg_sub]

variable {f b : Evolution ℂ} {F : ℂ → ℂ} {x : ℂ}

theorem least_period (hr : f.Reverses b) (hc : ∀ t, 0 ≤ t → f.live x t)
    (hg : f.Solves F) (hn : F x ≠ 0) (hp : f.Returns x) :
    ∃ T, 0 < T ∧ f.run x T = x ∧
      ∀ t, 0 ≤ t → ∀ u ∈ Ioo 0 T, f.run x (t+u) ≠ f.run x t := by
  obtain ⟨U,hU,hl,he⟩ := hp
  have h := hg x 0 le_rfl (f.initial x)
  rw [f.start] at h
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), f.run x t ≠ x :=
    (h.eventually_ne hn).filter_mono (nhdsWithin_mono _ (by
      intro t ht; exact (show 0 < t from ht).ne'))
  obtain ⟨a,ha,ha'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  have hmin (s : ℝ) (h0 : 0 < s) (hh : f.run x s = x) : a ≤ s :=
    le_of_not_gt (fun h' => ha' ⟨h0,h'⟩ hh)
  let K := Icc a U ∩ f.run x ⁻¹' {x}
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset
    (((continuous_run hl).mono (Icc_subset_Icc_left ha.le)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨T,hT,hleast⟩ := hk.exists_isLeast ⟨U,⟨hmin U hU he,le_rfl⟩,he⟩
  refine ⟨T,ha.trans_le hT.1.1,hT.2,fun t ht u hu hbad => ?_⟩
  have hh := hr.backward_from (hc _ (add_nonneg ht hu.1.le))
    (show t ∈ Icc (0:ℝ) (t+u) from ⟨ht,le_add_of_nonneg_right hu.1.le⟩)
  rw [hbad,(hr.forward _ _ ht (hc t ht)).2,add_sub_cancel_left] at hh
  exact hu.2.not_ge (hleast (show u ∈ K from ⟨⟨hmin _ hu.1 hh.symm,
    hu.2.le.trans hT.1.2⟩,hh.symm⟩))

end Plane.Winding
