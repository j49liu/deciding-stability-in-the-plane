import Plane.PoleRaysSplice
import Plane.PoleRaysChart

/-!
# Analytic directions for opposite connections between the poles

On a fixed ray the normal velocity has a common sign for both
orbits near zero. The two arcs then have consistent orientations
in the chart through infinity. If instead the normal velocity
vanishes, an orbit that hits the ray late enough stays there.
-/
noncomputable section
namespace Plane.Transverse.Pole
open Plane.Evolution Filter Set Topology Complex
open scoped ComplexConjugate

variable {α β : ℝ → ℂ} {g : ℂ → ℝ} {b : ℝ}

private theorem orient_pos (h : ∀ r ∈ Ioo 0 b, 0 < g r)
    (hd : ∀ t, HasDerivAt (fun s => (α s).im) (g (α t)) t) : Oriented α b := by
  intro t him hre
  have he : ((α t).re:ℂ) = α t := Complex.ext rfl (by simp [him])
  exact transverse (hd t) him (by simpa only [he] using h _ hre)

private theorem orient_neg (h : ∀ r ∈ Ioo 0 b, g r < 0)
    (hd : ∀ t, HasDerivAt (fun s => (α s).im) (g (α t)) t) :
    Oriented (fun t => conj (α t)) b := by
  intro t him hre
  have h' : (α t).im = 0 := by simpa using him
  have he : ((α t).re:ℂ) = α t := Complex.ext rfl (by simp [h'])
  have hv : g (α t) < 0 := by simpa only [he] using h (α t).re hre
  exact transverse (by simpa using! (hd t).neg) him (neg_pos.mpr hv)

theorem axis_pair (ho : OrderLaw) (hg : AnalyticAt ℝ g 0)
    (ha : Continuous α) (hb : Continuous β)
    (hai : Function.Injective α) (hbi : Function.Injective β)
    (hab : ∀ s t, α s ≠ β t) (han : ∀ s, α s ≠ 0) (hbn : ∀ t, β t ≠ 0)
    (hat : Tendsto (fun t => ‖α t‖) atTop atTop) (hbb : Tendsto (fun t => ‖β t‖) atBot atTop)
    (hab' : Tendsto α atBot (𝓝 0)) (hbt : Tendsto β atTop (𝓝 0))
    (had : ∀ t, HasDerivAt (fun s => (α s).im) (g (α t)) t)
    (hbd : ∀ t, HasDerivAt (fun s => (β s).im) (g (β t)) t)
    (hf : ∃ᶠ t in atTop, (β t).im = 0 ∧ 0 < (β t).re) :
    ∀ᶠ t in atTop, (β t).im = 0 ∧ 0 < (β t).re := by
  rcases sign_cases hg with h | ⟨r,hp,h|h⟩
  · exact invariant hg hb hbn hbt hbd h hf
  · exact (no_recurrence_connections ho ha hb hai hbi hab han hbn hat hbb hab' hbt hp
      (orient_pos h had) (orient_pos h hbd) hf).elim
  · exfalso
    exact no_recurrence_connections (α := fun t => conj (α t)) (β := fun t => conj (β t))
      ho ha.star hb.star (star_injective.comp hai) (star_injective.comp hbi)
      (fun s t he => hab s t (star_injective he))
      (fun t => by simp [han t]) (fun t => by simp [hbn t])
      (by simpa using hat) (by simpa using hbb)
      (by simpa [Function.comp_def] using (continuous_star.tendsto _).comp hab')
      (by simpa [Function.comp_def] using (continuous_star.tendsto _).comp hbt)
      hp (orient_neg h had) (orient_neg h hbd) (by simpa using hf)

variable {G : ℂ → ℂ}

theorem analytic_pair (ho : OrderLaw) (hg : AnalyticAt ℝ G 0)
    (hai : Function.Injective α) (hbi : Function.Injective β)
    (hab : ∀ s t, α s ≠ β t) (han : ∀ s, α s ≠ 0) (hbn : ∀ t, β t ≠ 0)
    (hat : Tendsto (fun t => ‖α t‖) atTop atTop) (hbb : Tendsto (fun t => ‖β t‖) atBot atTop)
    (hab' : Tendsto α atBot (𝓝 0)) (hbt : Tendsto β atTop (𝓝 0))
    (had : ∀ t, HasDerivAt α (G (α t)) t)
    (hbd : ∀ t, HasDerivAt β (G (β t)) t) :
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
  have hr {γ : ℝ → ℂ} (hd : ∀ t, HasDerivAt γ (G (γ t)) t) :
      Continuous (ρ ∘ γ) ∧ ∀ t, HasDerivAt (fun s => ((ρ ∘ γ) s).im) (g ((ρ ∘ γ) t)) t := by
    refine ⟨continuous_iff_continuousAt.mpr fun s => ((hd s).mul_const _).continuousAt,?_⟩
    intro s
    have h' : (ρ ∘ γ) s*w = γ s := by simp [ρ,hw']
    unfold g
    rw [h']
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt s ((hd s).mul_const _)
  have hf : ∃ᶠ s in atTop, ((ρ ∘ β) s).im = 0 ∧ 0 < ((ρ ∘ β) s).re :=
    hw.mono fun s h => (ray (hbn s) hunit).mp h
  have hh := axis_pair ho hga (hr had).1 (hr hbd).1 (hi.comp hai) (hi.comp hbi)
    (fun s t h => hab s t (hi h)) (fun t => hn _ (han t)) (fun t => hn _ (hbn t))
    (by simpa [ρ,norm_mul,hunit] using hat) (by simpa [ρ,norm_mul,hunit] using hbb)
    (by simpa [ρ,Function.comp_def] using hab'.mul_const w⁻¹)
    (by simpa [ρ,Function.comp_def] using hbt.mul_const w⁻¹)
    (hr had).2 (hr hbd).2 hf
  exact hh.mono fun s h => (ray (hbn s) hunit).mpr h

variable {f b : Evolution ℂ}

theorem opposite_ray (ho : OrderLaw) (ha : AnalyticAt ℝ G 0) (hr : Reverses f b)
    (hf : f.ForwardComplete) (hb : b.ForwardComplete) (hg : b.Solves G)
    (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) (hi : f.Inward b x) (he : b.Inward f y) :
    RayTest (b.Directions y) := by
  have hs := analytic_pair ho ha (injective hr hf hb hx (.inr hi.2))
    (injective hr hf hb hy (.inl he.1)) (disjoint hr hf hb hi.2 he.1)
    (nonzero hr hx hf hb) (nonzero hr hy hf hb) (escape_top f hi.2) (escape_bot b he.2)
    (splice_bot b hi.1) (splice_top f he.1) (velocity hr hb hf hg) (velocity hr hb hf hg)
  intro w hw
  have h := hs w ((hw.and_eventually (eventually_ge_atTop (0:ℝ))).mono fun t ht => by
    simpa only [splice,ite_eq_left ht.2,Directions] using ht.1)
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with t ht ht'
  simpa only [splice,ite_eq_left ht',Directions] using ht

theorem circuit_rays {F : ℂ → ℂ} (ho : OrderLaw) (ha : AnalyticAt ℝ G 0)
    (ha' : AnalyticAt ℝ (invField (-F)) 0) (hr : Reverses f b)
    (hf : f.ForwardComplete) (hb : b.ForwardComplete) (hd : f.Solves F) (hg : b.Solves G) :
    CircuitRays f b where
  zero := homoclinic_ray ho ha hr hb hg
  infinity _ := infinity_ray ho ha' hr hf hb hd
  opposite := opposite_ray ho ha hr hf hb hg

end Plane.Transverse.Pole
