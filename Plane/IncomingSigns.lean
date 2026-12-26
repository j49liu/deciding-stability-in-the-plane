import Plane.PoleRaysAnalytic
import Plane.LocalAttraction

/-!
# The direction test when the ODE is known only on a disk

The curves have arbitrary continuations outside the disk. On a
transverse ray we shorten the test interval to stay inside the disk.
On an invariant ray we apply Gronwall only on the final tail.
-/
noncomputable section
namespace Plane.Transverse.Incoming
open Plane.Evolution Pole Filter Set Topology Complex
open scoped ComplexConjugate

variable {γ : ℝ → ℂ} {g : ℂ → ℝ} {R : ℝ}

private theorem invariant (hR : 0 < R) (ha : AnalyticAt ℝ g 0) (hc : Continuous γ)
    (hn : ∀ t, γ t ≠ 0) (ht : Tendsto γ atTop (𝓝 0))
    (hd : ∀ t, ‖γ t‖ < R → HasDerivAt (fun s => (γ s).im) (g (γ t)) t)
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
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hbound.and (show ∀ᶠ t in atTop, ‖γ t‖ < R by
    simpa using Metric.tendsto_nhds.mp ht R hR))
  obtain ⟨u,hu,hu₁,hu₂⟩ := frequently_atTop.mp hf T
  have him (t : ℝ) (ht' : u ≤ t) : (γ t).im = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (Complex.continuous_im.comp hc).continuousOn
      (fun s hs => (hd s (hT s (hu.trans hs.1)).2).hasDerivWithinAt) hu₁
      (fun s hs => (hT s (hu.trans hs.1)).1) t (right_mem_Icc.mpr ht')
  filter_upwards [eventually_ge_atTop u] with t hut
  refine ⟨him t hut,?_⟩
  by_contra! h
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc' hut
    (Complex.continuous_re.comp hc).continuousOn (show (0:ℝ) ∈ _ from ⟨h,hu₂.le⟩)
  exact hn s (Complex.ext hs' (him s hs.1))

variable {α β : ℝ → ℂ} {b : ℝ}

private theorem orient_pos (hb : b ≤ R) (h : ∀ r ∈ Ioo 0 b, 0 < g r)
    (hd : ∀ t, ‖α t‖ < R → HasDerivAt (fun s => (α s).im) (g (α t)) t) : Oriented α b := by
  intro t him hre
  have he : ((α t).re:ℂ) = α t := Complex.ext rfl (by simp [him])
  have hr : ‖α t‖ < R := by
    rw [← he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hre.1]
    exact hre.2.trans_le hb
  exact transverse (hd t hr) him (by simpa only [he] using h _ hre)

private theorem orient_neg (hb : b ≤ R) (h : ∀ r ∈ Ioo 0 b, g r < 0)
    (hd : ∀ t, ‖α t‖ < R → HasDerivAt (fun s => (α s).im) (g (α t)) t) :
    Oriented (fun t => conj (α t)) b := by
  intro t him hre
  have h' : (α t).im = 0 := by simpa using him
  have he : ((α t).re:ℂ) = α t := Complex.ext rfl (by simp [h'])
  have hv : g (α t) < 0 := by simpa only [he] using h (α t).re hre
  have hre' : (α t).re ∈ Ioo 0 b := hre
  have hr : ‖α t‖ < R := by
    rw [← he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hre'.1]
    exact hre'.2.trans_le hb
  exact transverse (by simpa using! (hd t hr).neg) him (neg_pos.mpr hv)

private theorem axis_pair (hR : 0 < R) (hg : AnalyticAt ℝ g 0)
    (ha : Continuous α) (hb : Continuous β)
    (hai : Function.Injective α) (hbi : Function.Injective β)
    (hab : ∀ s t, α s ≠ β t) (han : ∀ s, α s ≠ 0) (hbn : ∀ t, β t ≠ 0)
    (hat : Tendsto (fun t => ‖α t‖) atTop atTop) (hbb : Tendsto (fun t => ‖β t‖) atBot atTop)
    (hab' : Tendsto α atBot (𝓝 0)) (hbt : Tendsto β atTop (𝓝 0))
    (had : ∀ t, ‖α t‖ < R → HasDerivAt (fun s => (α s).im) (g (α t)) t)
    (hbd : ∀ t, ‖β t‖ < R → HasDerivAt (fun s => (β s).im) (g (β t)) t)
    (hf : ∃ᶠ t in atTop, (β t).im = 0 ∧ 0 < (β t).re) :
    ∀ᶠ t in atTop, (β t).im = 0 ∧ 0 < (β t).re := by
  rcases sign_cases hg with h | ⟨r,hp,h|h⟩
  · exact invariant hR hg hb hbn hbt hbd h hf
  · have hv : ∀ s ∈ Ioo 0 (min r R), 0 < g s := fun s hs => h s ⟨hs.1,hs.2.trans_le (min_le_left ..)⟩
    exact (no_recurrence_connections crossing_order ha hb hai hbi hab han hbn hat hbb
      hab' hbt (lt_min hp hR)
      (orient_pos (min_le_right ..) hv had) (orient_pos (min_le_right ..) hv hbd) hf).elim
  · exfalso
    have hv : ∀ s ∈ Ioo 0 (min r R), g s < 0 := fun s hs => h s ⟨hs.1,hs.2.trans_le (min_le_left ..)⟩
    exact no_recurrence_connections (α := fun t => conj (α t)) (β := fun t => conj (β t))
      crossing_order ha.star hb.star (star_injective.comp hai) (star_injective.comp hbi)
      (fun s t he => hab s t (star_injective he))
      (fun t => by simp [han t]) (fun t => by simp [hbn t])
      (by simpa using hat) (by simpa using hbb)
      (by simpa [Function.comp_def] using (continuous_star.tendsto _).comp hab')
      (by simpa [Function.comp_def] using (continuous_star.tendsto _).comp hbt)
      (lt_min hp hR) (orient_neg (min_le_right ..) hv had) (orient_neg (min_le_right ..) hv hbd)
      (by simpa using hf)

variable {G : ℂ → ℂ}

theorem analytic_pair (hR : 0 < R)
    (ha : Continuous α) (hb : Continuous β) (hg : AnalyticAt ℝ G 0)
    (hai : Function.Injective α) (hbi : Function.Injective β)
    (hab : ∀ s t, α s ≠ β t) (han : ∀ s, α s ≠ 0) (hbn : ∀ t, β t ≠ 0)
    (hat : Tendsto (fun t => ‖α t‖) atTop atTop) (hbb : Tendsto (fun t => ‖β t‖) atBot atTop)
    (hab' : Tendsto α atBot (𝓝 0)) (hbt : Tendsto β atTop (𝓝 0))
    (had : ∀ t, ‖α t‖ < R → HasDerivAt α (G (α t)) t)
    (hbd : ∀ t, ‖β t‖ < R → HasDerivAt β (G (β t)) t) :
    RayTest (fun t => ‖β t‖⁻¹ • β t) := by
  intro w hw
  obtain ⟨t,he⟩ := hw.exists
  have hunit : ‖w‖ = 1 := by
    rw [← he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hbn t))]
  have hw' : w ≠ 0 := norm_ne_zero_iff.mp (hunit.trans_ne one_ne_zero)
  let ρ (z : ℂ) := z * w⁻¹
  let g (z : ℂ) := (G (z*w) * w⁻¹).im
  have hga : AnalyticAt ℝ g 0 := by
    have h₀ : AnalyticAt ℝ (fun z : ℂ => z*w) 0 := analyticAt_id.mul analyticAt_const
    have h₁ : AnalyticAt ℝ G ((0:ℂ)*w) := by simpa using hg
    have h₂ : AnalyticAt ℝ (fun z : ℂ => G (z*w)) 0 := h₁.comp (f := fun z => z*w) h₀
    have h₃ : AnalyticAt ℝ (fun z : ℂ => G (z*w) * w⁻¹) 0 := h₂.mul analyticAt_const
    exact (Complex.imCLM.analyticAt _).comp h₃
  have hi : Function.Injective ρ := fun _ _ h => mul_right_cancel₀ (inv_ne_zero hw') h
  have hn (z : ℂ) (hz : z ≠ 0) : ρ z ≠ 0 := mul_ne_zero hz (inv_ne_zero hw')
  have hr {γ : ℝ → ℂ} (hd : ∀ t, ‖γ t‖ < R → HasDerivAt γ (G (γ t)) t) :
      ∀ t, ‖(ρ ∘ γ) t‖ < R → HasDerivAt (fun s => ((ρ ∘ γ) s).im) (g ((ρ ∘ γ) t)) t := by
    intro s hs
    have h' : (ρ ∘ γ) s*w = γ s := by simp [ρ,hw']
    unfold g
    rw [h']
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
      ((hd s (by simpa [ρ,norm_mul,hunit] using hs)).mul_const _)
  have hf : ∃ᶠ s in atTop, ((ρ ∘ β) s).im = 0 ∧ 0 < ((ρ ∘ β) s).re :=
    hw.mono fun s h => (ray (hbn s) hunit).mp h
  have hh := axis_pair (α := ρ ∘ α) (β := ρ ∘ β) hR hga (ha.mul continuous_const)
    (hb.mul continuous_const) (hi.comp hai) (hi.comp hbi)
    (fun s t h => hab s t (hi h)) (fun t => hn _ (han t)) (fun t => hn _ (hbn t))
    (by simpa [ρ,norm_mul,hunit] using hat) (by simpa [ρ,norm_mul,hunit] using hbb)
    (by simpa [ρ,Function.comp_def] using hab'.mul_const w⁻¹)
    (by simpa [ρ,Function.comp_def] using hbt.mul_const w⁻¹)
    (hr had) (hr hbd) hf
  exact hh.mono fun s h => (ray (hbn s) hunit).mpr h

end Plane.Transverse.Incoming
