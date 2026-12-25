import Plane.LoopRaysSplice

/-!
# The sign alternatives on a ray

An analytic normal speed on the real axis is identically zero near
the origin or has a strict sign on a short positive segment. In the
first case a local Lipschitz estimate off the axis and Gronwall's
inequality trap any sufficiently late hit. In the other cases the
ordering law rules out recurrence.
-/
noncomputable section
namespace Plane.Transverse
open Set Filter Topology Metric Complex
open scoped ComplexConjugate

variable {γ : ℝ → ℂ} {g : ℂ → ℝ}

theorem sign_cases (ha : AnalyticAt ℝ g 0) :
    (∀ᶠ r : ℝ in 𝓝 0, g r = 0) ∨ ∃ b : ℝ, 0 < b ∧
      ((∀ r ∈ Ioo 0 b, 0 < g r) ∨ (∀ r ∈ Ioo 0 b, g r < 0)) := by
  let v (r : ℝ) := g r
  have hv : AnalyticAt ℝ v 0 := by
    have h : AnalyticAt ℝ g (Complex.ofRealCLM 0) := by simpa
    exact h.comp (Complex.ofRealCLM.analyticAt _)
  rcases hv.eventually_eq_zero_or_eventually_ne_zero with h|h
  · exact .inl h
  right
  obtain ⟨b,hb,hb'⟩ := Metric.eventually_nhds_iff.mp
    (hv.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp h))
  have hh (r : ℝ) (hr : r ∈ Ioo 0 b) : ContinuousAt v r ∧ v r ≠ 0 := by
    have h' := hb' (show dist r 0 < b by simpa [Real.dist_eq,abs_of_pos hr.1] using hr.2)
    exact ⟨h'.1.continuousAt,h'.2 hr.1.ne'⟩
  have hc : ContinuousOn v (Ioo 0 b) := fun r hr => (hh r hr).1.continuousWithinAt
  refine ⟨b,hb,?_⟩
  by_cases hp : ∀ r ∈ Ioo 0 b, 0 < v r
  · exact .inl hp
  push Not at hp
  obtain ⟨s,hs,hs'⟩ := hp
  right
  intro r hr
  by_contra! hr'
  obtain ⟨z,hz,hz'⟩ := isPreconnected_Ioo.intermediate_value hs hr hc ⟨hs',hr'⟩
  exact (hh z hz).2 hz'

theorem invariant (ha : AnalyticAt ℝ g 0) (hc : Continuous γ)
    (hn : ∀ t, γ t ≠ 0) (ht : Tendsto γ atTop (𝓝 0))
    (hd : ∀ t, HasDerivAt (fun s => (γ s).im) (g (γ t)) t)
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
    have he : γ t - (γ t).re = ((γ t).im:ℂ)*I := by
      linear_combination -(Complex.re_add_im (γ t))
    have hh := lipschitzOnWith_iff_norm_sub_le.mp hK h₂ h₁
    rw [hz',sub_zero,he,norm_mul,Complex.norm_real,Complex.norm_I,mul_one] at hh
    exact hh
  obtain ⟨T,hT⟩ := eventually_atTop.mp hbound
  obtain ⟨u,hu,hu₁,hu₂⟩ := frequently_atTop.mp hf T
  have him (t : ℝ) (ht' : u ≤ t) : (γ t).im = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (Complex.continuous_im.comp hc).continuousOn
      (fun s _ => (hd s).hasDerivWithinAt) hu₁
      (fun s hs => hT s (hu.trans hs.1)) t (right_mem_Icc.mpr ht')
  filter_upwards [eventually_ge_atTop u] with t hut
  refine ⟨him t hut,?_⟩
  by_contra! h
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc' hut
    (Complex.continuous_re.comp hc).continuousOn (show (0:ℝ) ∈ _ from ⟨h,hu₂.le⟩)
  exact hn s (Complex.ext hs' (him s hs.1))

theorem transverse {y : ℝ → ℝ} {v t : ℝ} (h : HasDerivAt y v t)
    (hy : y t = 0) (hv : 0 < v) :
    ∀ᶠ s in 𝓝 t, (s < t → y s < 0) ∧ (t < s → 0 < y s) := by
  have he := eventually_nhdsWithin_iff.mp (h.tendsto_slope.eventually (lt_mem_nhds hv))
  filter_upwards [he] with s hs
  by_cases hst : s = t
  · subst s; simp
  have hh := hs hst
  rw [slope_def_field,hy,sub_zero] at hh
  constructor
  · intro hlt
    exact (div_pos_iff.mp hh).resolve_left (fun h => (sub_neg.mpr hlt).not_ge h.2.le) |>.1
  · intro hlt
    exact (div_pos_iff.mp hh).resolve_right (fun h => (sub_pos.mpr hlt).not_ge h.2.le) |>.1

theorem axis (ho : OrderLaw) (ha : AnalyticAt ℝ g 0) (hc : Continuous γ)
    (hi : Function.Injective γ) (hn : ∀ t, γ t ≠ 0)
    (ht : Tendsto γ atTop (𝓝 0)) (hb : Tendsto γ atBot (𝓝 0))
    (hd : ∀ t, HasDerivAt (fun s => (γ s).im) (g (γ t)) t)
    (hf : ∃ᶠ t in atTop, (γ t).im = 0 ∧ 0 < (γ t).re) :
    ∀ᶠ t in atTop, (γ t).im = 0 ∧ 0 < (γ t).re := by
  rcases sign_cases ha with h|⟨b,hp,hs⟩
  · exact invariant ha hc hn ht hd h hf
  have hr : Tendsto (fun t => (γ t).re) atTop (𝓝 0) :=
    by simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp ht
  have hf' : ∃ᶠ t in atTop, (γ t).im = 0 ∧ (γ t).re ∈ Ioo 0 b :=
    (hf.and_eventually (hr.eventually_lt_const hp)).mono fun _ h => ⟨h.1.1,h.1.2,h.2⟩
  have he (t : ℝ) (h : (γ t).im = 0) : ((γ t).re : ℂ) = γ t :=
    Complex.ext rfl (by simp [h])
  exfalso
  rcases hs with h|h
  · refine no_recurrence ho hc hi hn ht hb hp ?_ hf'
    intro t him hre
    exact transverse (hd t) him (by simpa only [he _ him] using h _ hre)
  · let δ := fun t => conj (γ t)
    have ht' : Tendsto δ atTop (𝓝 0) :=
      by simpa [δ,Function.comp_def] using (continuous_star.tendsto _).comp ht
    have hb' : Tendsto δ atBot (𝓝 0) :=
      by simpa [δ,Function.comp_def] using (continuous_star.tendsto _).comp hb
    refine no_recurrence ho (γ := δ) (hc.star) (star_injective.comp hi)
      (fun t => by simp [δ,hn t]) ht' hb' hp ?_ (by simpa [δ] using hf')
    intro t him hre
    have h' : (γ t).im = 0 := by simpa [δ] using him
    have hv : g (γ t) < 0 := by simpa only [he _ h'] using h (γ t).re hre
    exact transverse (by simpa [δ] using! (hd t).neg) him (neg_pos.mpr hv)

end Plane.Transverse
