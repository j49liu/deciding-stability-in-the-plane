import Plane.IncomingSigns

/-!
# Limiting rays at a vertex of a directed Jordan curve

Cut at the vertex, put it at zero and use flow time on the two tails.
The continuation between the tails need only be continuous and simple.
In particular it may pass through arbitrarily many other vertices.
The chart through infinity is treated by cutting at a second point.
-/
noncomputable section
namespace Plane.Transverse.Jordan
open Plane.Evolution Filter Set Topology Complex
open scoped ComplexConjugate

variable {γ : ℝ → ℂ} {G : ℂ → ℂ} {R : ℝ}

private theorem axis {g : ℂ → ℝ} (hR : 0 < R) (ha : AnalyticAt ℝ g 0) (hc : Continuous γ)
    (hi : Function.Injective γ) (hn : ∀ t, γ t ≠ 0)
    (ht : Tendsto γ atTop (𝓝 0)) (hb : Tendsto γ atBot (𝓝 0))
    (hd : ∀ t, ‖γ t‖ < R → HasDerivAt (fun s => (γ s).im) (g (γ t)) t)
    (hf : ∃ᶠ t in atTop, (γ t).im = 0 ∧ 0 < (γ t).re) :
    ∀ᶠ t in atTop, (γ t).im = 0 ∧ 0 < (γ t).re := by
  rcases sign_cases ha with h|⟨b,hp,hs⟩
  · exact Incoming.invariant hR ha hc hn ht hd h hf
  have hr : Tendsto (fun t => (γ t).re) atTop (𝓝 0) :=
    by simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp ht
  have hp' := lt_min hp hR
  have hf' : ∃ᶠ t in atTop, (γ t).im = 0 ∧ (γ t).re ∈ Ioo 0 (min b R) :=
    (hf.and_eventually (hr.eventually_lt_const hp')).mono fun _ h => ⟨h.1.1,h.1.2,h.2⟩
  have hsub : Ioo 0 (min b R) ⊆ Ioo 0 b := Ioo_subset_Ioo_right (min_le_left ..)
  exfalso
  rcases hs with h|h
  · exact no_recurrence crossing_order hc hi hn ht hb hp'
      (Incoming.orient_pos (min_le_right ..) (fun _ hs => h _ (hsub hs)) hd) hf'
  exact no_recurrence (γ := fun t => conj (γ t)) crossing_order hc.star (star_injective.comp hi)
    (fun t => by simp [hn t])
    (by simpa [Function.comp_def] using (continuous_star.tendsto _).comp ht)
    (by simpa [Function.comp_def] using (continuous_star.tendsto _).comp hb)
    hp' (Incoming.orient_neg (min_le_right ..) (fun _ hs => h _ (hsub hs)) hd)
    (by simpa using hf')

def Limit (γ : ℝ → ℂ) (l : Filter ℝ) : Prop :=
  ∃ w : ℂ, ‖w‖ = 1 ∧ Tendsto (fun t => ‖γ t‖⁻¹ • γ t) l (𝓝 w)

private theorem limit (hc : Continuous γ) (hn : ∀ t, γ t ≠ 0)
    (h : RayTest (fun t => ‖γ t‖⁻¹ • γ t)) : Limit γ atTop := by
  apply h.converges ((hc.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (hn t))).smul hc).continuousOn
  intro t _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn t))]

private theorem incoming (hR : 0 < R) (ha : AnalyticAt ℝ G 0)
    (hc : Continuous γ) (hiγ : Function.Injective γ) (hn : ∀ t, γ t ≠ 0)
    (ht : Tendsto γ atTop (𝓝 0)) (hb : Tendsto γ atBot (𝓝 0))
    (hd : ∀ t, ‖γ t‖ < R → HasDerivAt γ (G (γ t)) t) : Limit γ atTop := by
  apply limit hc hn
  intro w hw
  obtain ⟨t,he⟩ := hw.exists
  have hunit : ‖w‖ = 1 := by
    rw [← he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn t))]
  have hw' : w ≠ 0 := norm_ne_zero_iff.mp (hunit.trans_ne one_ne_zero)
  let ρ (z : ℂ) := z * w⁻¹
  let g (z : ℂ) := (G (z*w) * w⁻¹).im
  have hga : AnalyticAt ℝ g 0 := by
    have h₀ : AnalyticAt ℝ (fun z : ℂ => z*w) 0 := analyticAt_id.mul analyticAt_const
    have h₁ : AnalyticAt ℝ G ((0:ℂ)*w) := by simpa using ha
    have h₂ : AnalyticAt ℝ (fun z : ℂ => G (z*w)) 0 := h₁.comp (f := fun z => z*w) h₀
    have h₃ : AnalyticAt ℝ (fun z : ℂ => G (z*w) * w⁻¹) 0 := h₂.mul analyticAt_const
    exact (Complex.imCLM.analyticAt _).comp h₃
  have hi : Function.Injective ρ := fun _ _ h => mul_right_cancel₀ (inv_ne_zero hw') h
  have hnρ (z : ℂ) (hz : z ≠ 0) : ρ z ≠ 0 := mul_ne_zero hz (inv_ne_zero hw')
  have hr {γ : ℝ → ℂ} (hd : ∀ t, ‖γ t‖ < R → HasDerivAt γ (G (γ t)) t) :
      ∀ t, ‖(ρ ∘ γ) t‖ < R → HasDerivAt (fun s => ((ρ ∘ γ) s).im) (g ((ρ ∘ γ) t)) t := by
    intro s hs
    have h' : (ρ ∘ γ) s*w = γ s := by simp [ρ,hw']
    unfold g
    rw [h']
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
      ((hd s (by simpa [ρ,norm_mul,hunit] using hs)).mul_const _)
  have hf : ∃ᶠ s in atTop, ((ρ ∘ γ) s).im = 0 ∧ 0 < ((ρ ∘ γ) s).re :=
    hw.mono fun s h => (ray (hn s) hunit).mp h
  have hh := axis (γ := ρ ∘ γ) hR hga (hc.mul continuous_const)
    (hi.comp hiγ) (fun t => hnρ _ (hn t))
    (by simpa [ρ,Function.comp_def] using ht.mul_const w⁻¹)
    (by simpa [ρ,Function.comp_def] using hb.mul_const w⁻¹)
    (hr hd) hf
  exact hh.mono fun s h => (ray (hn s) hunit).mpr h

private theorem reverse (hd : ∀ t, ‖γ t‖ < R → HasDerivAt γ (G (γ t)) t)
    (t : ℝ) (ht : ‖γ (-t)‖ < R) :
    HasDerivAt (fun s => γ (-s)) ((-G) (γ (-t))) t := by
  simpa [Function.comp_def] using! (hd (-t) ht).scomp t (hasDerivAt_id' t).neg

private theorem backward (h : Limit (fun s => γ (-s)) atTop) : Limit γ atBot := by
  obtain ⟨w,hw,h⟩ := h
  exact ⟨w,hw,by simpa [Function.comp_def] using h.comp tendsto_neg_atBot_atTop⟩

/-- Both rays in a chart containing the curve. -/
theorem vertex (hR : 0 < R) (ha : AnalyticAt ℝ G 0)
    (hc : Continuous γ) (hi : Function.Injective γ) (hn : ∀ t, γ t ≠ 0)
    (ht : Tendsto γ atTop (𝓝 0)) (hb : Tendsto γ atBot (𝓝 0))
    (hd : ∀ t, ‖γ t‖ < R → HasDerivAt γ (G (γ t)) t) :
    Limit γ atTop ∧ Limit γ atBot := by
  refine ⟨incoming hR ha hc hi hn ht hb hd,backward ?_⟩
  exact incoming hR ha.neg (hc.comp continuous_neg) (hi.comp neg_injective)
    (fun t => hn (-t)) (hb.comp tendsto_neg_atTop_atBot)
    (ht.comp tendsto_neg_atBot_atTop) (reverse hd)

/-- Both rays in a chart for the sphere with the omitted point on the curve.
The two arcs may contain further vertices outside the disk of radius R. -/
theorem sphere {α β : ℝ → ℂ} (hR : 0 < R)
    (ha : Continuous α) (hb : Continuous β) (hg : AnalyticAt ℝ G 0)
    (hai : Function.Injective α) (hbi : Function.Injective β)
    (hab : ∀ s t, α s ≠ β t) (han : ∀ s, α s ≠ 0) (hbn : ∀ t, β t ≠ 0)
    (hat : Tendsto (fun t => ‖α t‖) atTop atTop) (hbb : Tendsto (fun t => ‖β t‖) atBot atTop)
    (hab' : Tendsto α atBot (𝓝 0)) (hbt : Tendsto β atTop (𝓝 0))
    (had : ∀ t, ‖α t‖ < R → HasDerivAt α (G (α t)) t)
    (hbd : ∀ t, ‖β t‖ < R → HasDerivAt β (G (β t)) t) :
    Limit β atTop ∧ Limit α atBot := by
  refine ⟨limit hb hbn (Incoming.analytic_pair hR ha hb hg hai hbi hab han hbn
    hat hbb hab' hbt had hbd),backward ?_⟩
  apply limit (ha.comp continuous_neg) (fun t => han (-t))
  exact Incoming.analytic_pair hR (hb.comp continuous_neg) (ha.comp continuous_neg)
    hg.neg (hbi.comp neg_injective) (hai.comp neg_injective)
    (fun s t h => hab (-t) (-s) h.symm) (fun s => hbn (-s)) (fun t => han (-t))
    (hbb.comp tendsto_neg_atTop_atBot) (hat.comp tendsto_neg_atBot_atTop)
    (hbt.comp tendsto_neg_atBot_atTop) (hab'.comp tendsto_neg_atTop_atBot)
    (reverse hbd) (reverse had)

end Plane.Transverse.Jordan
