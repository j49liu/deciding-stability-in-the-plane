import Plane.MonodromyAngle

/-! # Limiting direction of an analytic orbit that avoids a ray -/

noncomputable section
namespace Plane.Monodromy
open Plane.Evolution Plane.Slit Filter Topology Set
open scoped ComplexConjugate

variable {f b : Evolution ℂ} {F : ℂ → ℂ} {v w x z : ℂ} {t r : ℝ}

private theorem invariant {γ : ℝ → ℂ} {g : ℂ → ℝ}
    (ha : AnalyticAt ℝ g 0) (ht : Tendsto γ atTop (𝓝 0))
    (hd : ∀ᶠ t in atTop, HasDerivAt (fun s => (γ s).im) (g (γ t)) t ∧
      ContinuousAt γ t ∧ γ t ≠ 0)
    (hz : ∀ᶠ r : ℝ in 𝓝 0, g r = 0)
    (hf : ∃ᶠ t in atTop, (γ t).im = 0 ∧ 0 < (γ t).re) :
    ∀ᶠ t in atTop, (γ t).im = 0 ∧ 0 < (γ t).re := by
  obtain ⟨K,S,hs,hK⟩ := (ha.contDiffAt (n := 1)).exists_lipschitzOnWith
  have hr : Tendsto (fun t => (γ t).re) atTop (𝓝 0) :=
    by simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp ht
  have hr' : Tendsto (fun t => ((γ t).re:ℂ)) atTop (𝓝 0) :=
    by simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have hbound : ∀ᶠ t in atTop, ‖g (γ t)‖ ≤ (K:ℝ) * ‖(γ t).im‖ := by
    filter_upwards [hr.eventually hz,hr'.eventually_mem hs,ht.eventually_mem hs] with t hz' h₁ h₂
    have he : γ t - (γ t).re = ((γ t).im:ℂ)*Complex.I := by
      linear_combination -(Complex.re_add_im (γ t))
    have hh := lipschitzOnWith_iff_norm_sub_le.mp hK h₂ h₁
    rw [hz',sub_zero,he,norm_mul,Complex.norm_real,Complex.norm_I,mul_one] at hh
    exact hh
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hd.and hbound)
  obtain ⟨u,hu,hu₁,hu₂⟩ := frequently_atTop.mp hf T
  have hc (t : ℝ) : ContinuousOn γ (Icc u t) :=
    fun s hs => (hT s (hu.trans hs.1)).1.2.1.continuousWithinAt
  have him (t : ℝ) (ht' : u ≤ t) : (γ t).im = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (Complex.continuous_im.comp_continuousOn (hc t))
      (fun s hs => (hT s (hu.trans hs.1)).1.1.hasDerivWithinAt) hu₁
      (fun s hs => (hT s (hu.trans hs.1)).2) t (right_mem_Icc.mpr ht')
  filter_upwards [eventually_ge_atTop u] with t hut
  refine ⟨him t hut,?_⟩
  by_contra! h
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc' hut
    (Complex.continuous_re.comp_continuousOn (hc t)) (show (0:ℝ) ∈ _ from ⟨h,hu₂.le⟩)
  exact (hT s (hu.trans hs.1)).1.2.2 (Complex.ext hs' (him s hs.1))

private theorem analytic_speed (ha : AnalyticAt ℝ F 0) (w : ℂ) :
    AnalyticAt ℝ (fun z => (F (z*w) * w⁻¹).im) (0:ℂ) := by
  have h₀ : AnalyticAt ℝ (fun z : ℂ => z*w) 0 := analyticAt_id.mul analyticAt_const
  have h₁ : AnalyticAt ℝ F ((0:ℂ)*w) := by simpa using ha
  have h₂ : AnalyticAt ℝ (fun z : ℂ => F (z*w)) 0 := h₁.comp (f := fun z => z*w) h₀
  have h₃ : AnalyticAt ℝ (fun z : ℂ => F (z*w) * w⁻¹) 0 := h₂.mul analyticAt_const
  exact (Complex.imCLM.analyticAt _).comp h₃

private theorem velocity (hz : z ≠ 0) (he : ‖z‖⁻¹ • z = w) :
    (F z / z).im = (F ((‖z‖:ℂ)*w) * w⁻¹).im / ‖z‖ := by
  have hpos := norm_ne_zero_iff.mpr hz
  rw [← he,Complex.real_smul,Complex.ofReal_inv,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hpos),mul_inv_rev,inv_inv,← mul_assoc,
    Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,
    mul_div_cancel_right₀ _ hpos,div_eq_mul_inv]

theorem direction (hr : f.Reverses b) (hd : f.Solves F) (ha : AnalyticAt ℝ F 0)
    (hv : ‖v‖ = 1) (hx : x ≠ 0) (ht : f.Attracted x)
    (hn : ∀ t, 0 < t → ¬ On v (f.run x t)) : f.HasDirection x := by
  have hne (s : ℝ) (hs : 0 ≤ s) := hr.nonzero hx hs (ht.1 _ hs)
  have hnorm (s : ℝ) (hs : 0 ≤ s) := norm_ne_zero_iff.mpr (hne s hs)
  have hc : ContinuousOn (f.run x) (Ici 0) :=
    fun s hs => (hd _ _ hs (ht.1 _ hs)).continuousAt.continuousWithinAt
  have hu (s : ℝ) (hs : 0 ≤ s) : ‖f.Directions x s‖ = 1 := by
    rw [Directions,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (hnorm _ hs)]
  suffices h : RayTest (f.Directions x) from h.converges ((hc.norm.inv₀ hnorm).smul hc) hu
  intro w hw
  obtain ⟨s,hs,he⟩ := frequently_atTop.mp hw 0
  have hunit : ‖w‖ = 1 := he ▸ hu s hs
  let g := fun z : ℂ => (F (z*w) * w⁻¹).im
  have hg : AnalyticAt ℝ g 0 := analytic_speed ha w
  let q := fun t => phase v (f.run x t) - phase v w
  let d := fun t => (F (f.run x t) / f.run x t).im
  have hq (t : ℝ) (h : 0 ≤ t) : q t = 0 ↔ f.Directions x t = w :=
    sub_eq_zero.trans (angle_eq hv hunit (hne _ h))
  have hq' : ∃ᶠ t in atTop, q t = 0 :=
    (hw.and_eventually (eventually_ge_atTop 0)).mono fun t h => (hq _ h.2).mpr h.1
  have hder : ∀ᶠ t in atTop, HasDerivAt q (d t) t :=
    (eventually_gt_atTop (0:ℝ)).mono fun t h =>
      (angle_deriv hv hd h.le (ht.1 _ h.le) (hne t h.le) (hn t h)).sub_const _
  rcases Transverse.sign_cases hg with h|⟨R,hR,h|h⟩
  · let γ := fun t => f.run x t * w⁻¹
    have he' (t : ℝ) (h : 0 ≤ t) :
        f.Directions x t = w ↔ (γ t).im = 0 ∧ 0 < (γ t).re :=
      Transverse.ray (hne t h) hunit
    have hf := (hw.and_eventually (eventually_ge_atTop 0)).mono fun t h => (he' t h.2).mp h.1
    have hlim : Tendsto γ atTop (𝓝 0) := by simpa [γ] using ht.2.mul_const w⁻¹
    have hi : ∀ᶠ t in atTop, HasDerivAt (fun s => (γ s).im) (g (γ t)) t ∧
        ContinuousAt γ t ∧ γ t ≠ 0 := by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t h'
      have h₁ := (hd _ _ h' (ht.1 _ h')).mul_const w⁻¹
      refine ⟨?_,h₁.continuousAt,mul_ne_zero (hne t h') (inv_ne_zero (unit_ne hunit))⟩
      have h₂ : γ t*w = f.run x t := by simp [γ,unit_ne hunit]
      rw [show g (γ t) = (F (f.run x t)*w⁻¹).im by unfold g;rw [h₂]]
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h₁
    filter_upwards [invariant hg hlim hi h hf,eventually_ge_atTop (0:ℝ)] with t h' ht'
    exact (he' _ ht').mpr h'
  · exfalso
    refine single hder ?_ hq'
    filter_upwards [ht.small hR,eventually_ge_atTop (0:ℝ)] with t ht' h₀
    intro he
    have hpos := norm_pos_iff.mpr (hne t h₀)
    rw [show d t = g ‖f.run x t‖ / ‖f.run x t‖ from velocity (hne _ h₀) ((hq _ h₀).mp he)]
    exact div_pos (h _ ⟨hpos,ht'⟩) hpos
  · exfalso
    refine single (u := fun t => -q t) (d := fun t => -d t)
      (hder.mono fun _ h => h.neg) ?_ (hq'.mono fun _ h => neg_eq_zero.mpr h)
    filter_upwards [ht.small hR,eventually_ge_atTop (0:ℝ)] with t ht' h₀
    intro he
    have hpos := norm_pos_iff.mpr (hne t h₀)
    rw [show d t = g ‖f.run x t‖ / ‖f.run x t‖ from velocity (hne _ h₀)
      ((hq _ h₀).mp (neg_eq_zero.mp he))]
    exact neg_pos.mpr (div_neg_of_neg_of_pos (h _ ⟨hpos,ht'⟩) hpos)

end Plane.Monodromy
