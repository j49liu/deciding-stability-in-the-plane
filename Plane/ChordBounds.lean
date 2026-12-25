import Plane.ChordRatio

/-! # Propagation of a branch along the two open arcs -/
namespace Plane.Transverse
open Set Real Filter Topology

variable {x y A B : ℝ} {q : ℝ → ℂ} {γ : ℝ → ℂ}

theorem principal_of_small_error {a b : ℝ} (h : a ∈ Ioo (-π) 0)
    (hd : b - a ∈ Ioo (-π) π) (hs : sin b < 0) : b ∈ Ioo (-π) 0 := by
  constructor
  · by_contra! he
    have hp := sin_nonneg_of_nonneg_of_le_pi (x := b + 2 * π)
      (by linarith [h.1,hd.1]) (by linarith)
    rw [sin_add_two_pi] at hp
    exact hs.not_ge hp
  · exact lt_of_not_ge fun he => hs.not_ge
      (sin_nonneg_of_nonneg_of_le_pi he (by linarith [hd.2,h.2]))

theorem left_bound (hxy : x < y) (hab : A < B)
    (hc : ContinuousOn q (Ico x y)) (hr : ∀ t ∈ Ioo x y, Ratio (q t) (γ t) A B)
    (h₁ : ∀ᶠ s in 𝓝[>] x, 0 < (γ s).im)
    (h₂ : ∀ᶠ s in 𝓝[<] y, (q s).im ∈ Ioo (-π) 0) : 0 ≤ (q x).im := by
  have H := Complex.continuous_im.comp_continuousOn hc
  have hn (t : ℝ) (ht : t ∈ Ioo x y) : (q t).im ≠ -π ∧ (q t).im ≠ π := by
    constructor <;> intro he <;>
      have hm := (hr t ht).real_sign (by simp [he]) <;> simp [he] at hm <;> linarith
  obtain ⟨t,ht,hh⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hxy)).and h₂).exists
  have hb := interval_trap (D := fun u => (q u).im) isPreconnected_Ioo
    (H.mono Ioo_subset_Ico_self) hn ⟨t,ht,hh.1,hh.2.trans pi_pos⟩
  have htend : Tendsto (fun u => (q u).im) (𝓝[>] x) (𝓝 (q x).im) :=
    (H x (left_mem_Ico.mpr hxy)).mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hxy) Ioo_subset_Ico_self))
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT hxy,h₁] with u hu hs
  exact le_of_not_gt fun hu' => ((hr u hu).signs.1.mpr hs).not_ge
    (sin_nonpos_of_nonpos_of_neg_pi_le hu'.le (hb u hu).1.le)

theorem right_bound (hxy : x < y) (hab : B < A)
    (hc : ContinuousOn q (Ioc x y)) (hr : ∀ t ∈ Ioo x y, Ratio (q t) (γ t) A B)
    (h₁ : ∀ᶠ s in 𝓝[>] x, (q s).im ∈ Ioo (-π) 0)
    (h₂ : ∀ᶠ s in 𝓝[<] y, 0 < (γ s).im) : (q y).im ≤ -π := by
  have H := Complex.continuous_im.comp_continuousOn hc
  have hn (t : ℝ) (ht : t ∈ Ioo x y) : (q t).im ≠ -(2 * π) ∧ (q t).im ≠ 0 := by
    constructor <;> intro he <;>
      have hm := (hr t ht).real_sign (by simp [he]) <;> simp [he] at hm <;> linarith
  obtain ⟨t,ht,hh⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hxy)).and h₁).exists
  have hb := interval_trap (D := fun u => (q u).im) isPreconnected_Ioo
    (H.mono Ioo_subset_Ioc_self) hn ⟨t,ht,by linarith [hh.1,pi_pos],hh.2⟩
  have htend : Tendsto (fun u => (q u).im) (𝓝[<] y) (𝓝 (q y).im) :=
    (H y (right_mem_Ioc.mpr hxy)).mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hxy) Ioo_subset_Ioc_self))
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT hxy,h₂] with u hu hs
  exact le_of_not_gt fun hu' => ((hr u hu).signs.1.mpr hs).not_ge
    (sin_nonpos_of_nonpos_of_neg_pi_le (hb u hu).2.le hu'.le)

end Plane.Transverse
