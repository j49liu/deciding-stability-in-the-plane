import Plane.Winding

/-! # Transport in the punctured disk and along a disjoint path -/

namespace Plane.Winding
open Set Complex
variable {T U R : ℝ} {γ δ : ℝ → ℂ} {F : ℂ → ℂ}

theorem constant (T : ℝ) {z : ℂ} (hz : z ≠ 0) : Null T (fun _ => z) :=
  ⟨fun _ => log z,continuousOn_const,rfl,fun _ _ => exp_log hz⟩

theorem Null.comp_disk (h : Null T γ) (ht : 0 ≤ T)
    (hr : ∀ t ∈ Icc 0 T, ‖γ t‖ < R) (hc : Continuous F)
    (hn : ∀ z, z ≠ 0 → ‖z‖ < R → F z ≠ 0) : Null T (F ∘ γ) := by
  obtain ⟨L,hcL,he,hE⟩ := h
  let V (p : ℝ × ℝ) := exp ((p.2 : ℂ) * (L p.1 - L 0) + L 0)
  have hv : ContinuousOn V (Icc 0 T ×ˢ Icc 0 1) :=
    continuous_exp.comp_continuousOn
      (((continuous_ofReal.comp continuous_snd).continuousOn.mul
        ((hcL.comp continuous_fst.continuousOn (fun _ hp => hp.1)).sub continuousOn_const)).add
          continuousOn_const)
  have hb (t) (h : t ∈ Icc 0 T) (u) (hu : u ∈ Icc (0:ℝ) 1) :
      F (V (t,u)) ≠ 0 := by
    apply hn _ (exp_ne_zero _)
    have ha := hr t h
    have hd := hr 0 (left_mem_Icc.mpr ht)
    rw [← hE _ h, norm_exp] at ha
    rw [← hE _ (left_mem_Icc.mpr ht), norm_exp] at hd
    simp only [norm_exp,add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,sub_re]
    rcases le_total (L t).re (L 0).re with hx|hx
    · exact lt_of_le_of_lt (Real.exp_le_exp.mpr
        (by nlinarith [hu.1] : u * ((L t).re - (L 0).re) + (L 0).re ≤ (L 0).re)) hd
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr
      (by nlinarith [hu.2] : u * ((L t).re - (L 0).re) + (L 0).re ≤ (L t).re)) ha
  have h0 := hb 0 (left_mem_Icc.mpr ht) 0 (left_mem_Icc.mpr zero_le_one)
  have hg := transport ht zero_le_one (H := F ∘ V) (hc.comp_continuousOn hv) hb
    (by intro u _; simp [V,he]) (by simpa [V] using constant T h0)
  obtain ⟨g,hc',he',hg'⟩ := hg
  refine ⟨g,hc',he',fun t h => ?_⟩
  simpa [V,hE _ h] using hg' t h

theorem outside (ht : 0 ≤ T) (hc : ContinuousOn γ (Icc 0 T))
    (he : γ 0 = γ T) {z : ℂ} (hz : ∀ t ∈ Icc 0 T, ‖γ t‖ < ‖z‖) :
    Null T (fun t => γ t - z) := by
  let H (p : ℝ × ℝ) := p.2 • γ p.1 - z
  have hn : z ≠ 0 := norm_pos_iff.mp
    ((norm_nonneg _).trans_lt (hz 0 (left_mem_Icc.mpr ht)))
  have h := transport ht zero_le_one (H := H)
    ((continuous_snd.continuousOn.smul
      (hc.comp continuous_fst.continuousOn (fun _ hp => hp.1))).sub continuousOn_const)
    (by
      intro t h u hu
      apply sub_ne_zero.mpr
      intro hh
      have h' := hz t h
      rw [← hh,norm_smul,Real.norm_eq_abs,abs_of_nonneg hu.1] at h'
      exact h'.not_ge (mul_le_of_le_one_left (norm_nonneg _) hu.2))
    (by intro u _; simp [H,he]) (by simpa [H] using constant T (neg_ne_zero.mpr hn))
  simpa [H] using h

theorem path (ht : 0 ≤ T) (hu : 0 ≤ U)
    (hc : ContinuousOn γ (Icc 0 T)) (hd : ContinuousOn δ (Icc 0 U))
    (he : γ 0 = γ T) (hn : ∀ t ∈ Icc 0 T, ∀ u ∈ Icc 0 U, γ t ≠ δ u)
    (hz : Null T (fun t => γ t - δ U)) : Null T (fun t => γ t - δ 0) := by
  have hm (u) (h : u ∈ Icc 0 U) : U-u ∈ Icc 0 U :=
    ⟨sub_nonneg.mpr h.2,sub_le_self U h.1⟩
  have h := transport ht hu (H := fun p => γ p.1 - δ (U - p.2))
    ((hc.comp continuous_fst.continuousOn (fun _ hp => hp.1)).sub
      (hd.comp (continuous_const.sub continuous_snd).continuousOn (fun _ hp => hm _ hp.2)))
    (fun t h u h' => sub_ne_zero.mpr (hn _ h _ (hm _ h')))
    (by intro u _; rw [he]) (by simpa)
  simpa using h

end Plane.Winding
