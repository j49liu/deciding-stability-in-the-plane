import Plane.MonodromyShrink

/-! # A positive lower bound for a transverse turn -/

namespace Plane.Monodromy
open Evolution Slit Set Filter Topology Metric
open scoped ComplexConjugate

variable {f b : Evolution ℂ} {F : ℂ → ℂ} {v x : ℂ} {r y R T : ℝ}

/-- A full turn must reach the opposite half of the line. -/
theorem opposite (hd : f.Solves F) (D : Data f F v r T y) :
    ∃ t ∈ Ioo 0 T, side v (f.run (pt v r) t) = 0 ∧ proj v (f.run (pt v r) t) ≤ 0 := by
  let z := pt v r
  have h₁ := side_change (v := v) hd le_rfl (f.initial z)
    (by rw [f.start];exact (coordinates D.unit _).2)
    (by rw [f.start];exact D.depart)
  have h₂ := side_change (v := v) hd D.pos.le D.live
    (by rw [D.hit];exact (coordinates D.unit _).2)
    (by rw [D.hit];exact D.arrive)
  obtain ⟨a,ha,ha',ha''⟩ := (Eventually.and
    (show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin)
    ((h₁.and (gt_mem_nhds D.pos)).filter_mono nhdsWithin_le_nhds)).exists
  have hat : a < T := ha''
  obtain ⟨b,hb,hb',hb''⟩ := (Eventually.and
    (show ∀ᶠ b in 𝓝[<] T, b < T from self_mem_nhdsWithin)
    ((h₂.and (lt_mem_nhds hat)).filter_mono nhdsWithin_le_nhds)).exists
  have hab : a < b := hb''
  have hc : ContinuousOn (fun t => side v (f.run z t)) (Icc a b) :=
    (show Continuous (side v) by unfold side;fun_prop).comp_continuousOn
      ((continuous_run D.live).mono (Icc_subset_Icc ha.le hb.le))
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hab.le hc
    (show (0:ℝ) ∈ _ from ⟨(hb'.1 hb).le,(ha'.2 ha).le⟩)
  have ht' : t ∈ Ioo 0 T := ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  exact ⟨t,ht',he,le_of_not_gt fun hp => D.first _ ht' _ hp (recover D.unit he)⟩

theorem moved (hd : f.Solves F) (D : Data f F v r T y) :
    ∃ t ∈ Icc 0 T, r ≤ ‖f.run (pt v r) t - pt v r‖ := by
  obtain ⟨t,ht,_,hh⟩ := opposite hd D
  let z := f.run (pt v r) t
  have hb := Complex.re_le_norm ((pt v r-z)*conj v)
  rw [norm_mul,Complex.norm_conj,D.unit,mul_one,sub_mul,Complex.sub_re,norm_sub_rev] at hb
  change proj v (pt v r) - proj v z ≤ _ at hb
  rw [(coordinates D.unit _).1] at hb
  exact ⟨t,Ioo_subset_Icc_self ht,(show r ≤ r - proj v z by change proj v z ≤ 0 at hh;linarith).trans hb⟩

theorem lower (hd : f.Solves F) (D : Data f F v r T y)
    {K : ℝ} (hK : 0 < K) (hg : ∀ t ∈ Icc 0 T, ‖F (f.run (pt v r) t)‖ ≤ K * ‖f.run (pt v r) t‖) :
    1/(2*K) ≤ T := by
  let γ := f.run (pt v r)
  have hc := continuous_run D.live
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0,left_mem_Icc.mpr D.pos.le⟩ hc.norm
  have h₀ : γ 0 = pt v r := f.start _
  have hr : ‖γ 0‖ = r := by rw [h₀,norm_pt D.unit D.start.le]
  have hm : 0 < ‖γ s‖ :=
    (D.start.trans_eq hr.symm).trans_le (hmax (left_mem_Icc.mpr D.pos.le))
  have bound (t : ℝ) (ht : t ∈ Icc 0 T) : ‖γ t - pt v r‖ ≤ K * ‖γ s‖ * T := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := γ)
      (f' := fun t => F (γ t)) (a := 0) (b := T) (C := K * ‖γ s‖)
      (fun u hu => (hd _ _ hu.1 (live_mono D.live hu)).hasDerivWithinAt)
      (fun u hu => (hg u (Ico_subset_Icc_self hu)).trans
        (mul_le_mul_of_nonneg_left (hmax (Ico_subset_Icc_self hu)) hK.le)) t ht
    rw [h₀,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  obtain ⟨t,ht,hmoved⟩ := moved hd D
  have ha := hmoved.trans (bound t ht)
  have hb : ‖γ s‖ ≤ ‖γ s - pt v r‖ + r := by
    simpa only [norm_pt D.unit D.start.le] using norm_le_norm_sub_add (γ s) (pt v r)
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hm
  linarith [bound s hs]

theorem lower_disk (hl : LocallyLipschitz F) (hz : F 0 = 0) (hd : f.Solves F) (hR : 0 < R) :
    ∃ c > (0:ℝ), ∀ r T y, Data f F v r T y →
      (∀ t ∈ Icc 0 T, ‖f.run (pt v r) t‖ < R) → c ≤ T := by
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0:ℂ) R) hl.locallyLipschitzOn
  refine ⟨1/(2*((K:ℝ)+1)),by positivity,fun r T y D h => lower hd D (by positivity) ?_⟩
  intro t ht
  have hh := lipschitzOnWith_iff_norm_sub_le.mp hK
    (mem_closedBall_zero_iff.mpr (h t ht).le) (mem_closedBall_self hR.le)
  rw [hz,sub_zero,sub_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end Plane.Monodromy
