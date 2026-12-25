import Plane.DepartureCorner

/-! # The two-axis criterion for singular departure -/

noncomputable section
namespace Plane.Departure
open Complex Filter Topology

namespace Corner
variable {p q : ℂ → ℝ} {F : ℂ → ℂ}

def swap : ℂ ≃L[ℝ] ℂ :=
  (equivRealProdCLM.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)).trans equivRealProdCLM.symm

@[simp] theorem swap_re (z : ℂ) : (swap z).re = z.im := rfl
@[simp] theorem swap_im (z : ℂ) : (swap z).im = z.re := rfl
@[simp] theorem twice (z : ℂ) : swap (swap z) = z := Complex.ext rfl rfl

def switch (F : ℂ → ℂ) (z : ℂ) := swap (F (swap z))

theorem switched (h : Quadrant F) : Quadrant (switch F) := by
  obtain ⟨γ,hγ,hd⟩ := h
  have hs : Tendsto swap (𝓝 0) (𝓝 0) := by simpa using swap.continuous.tendsto 0
  refine ⟨swap ∘ γ,hs.comp hγ,fun t ht => ⟨?_,(hd _ ht).2.2,(hd _ ht).2.1⟩⟩
  rw [switch,Function.comp_apply,twice]
  exact swap.hasFDerivAt.comp_hasDerivAt t (hd _ ht).1

private theorem transfer {G : ℂ → ℂ} (h : Quadrant F) (he : F =ᶠ[𝓝 0] G) : Quadrant G := by
  obtain ⟨γ,hγ,hd⟩ := h
  obtain ⟨T,hT⟩ := eventually_atBot.mp
    ((hγ.eventually he).and (eventually_le_atBot (0:ℝ)))
  refine ⟨fun t => γ (t+T),hγ.comp (tendsto_atBot_add_const_right _ _ tendsto_id),?_⟩
  intro t ht
  obtain ⟨he',ht'⟩ := hT (t+T) (add_le_of_nonpos_left ht)
  refine ⟨?_,(hd _ ht').2⟩
  rw [← he']
  simpa [Function.comp_def] using (hd _ ht').1.scomp t ((hasDerivAt_id' t).add_const T)

theorem sufficient (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (hp : AnalyticAt ℝ p 0) (hq : AnalyticAt ℝ q 0)
    (hP : ∀ᶠ z in 𝓝 0, (F z).re = z.re * p z)
    (hQ : ∀ᶠ z in 𝓝 0, (F z).im = z.im * q z)
    (hs : Good p) (hβ : 0 < q 0) : Quadrant F := by
  obtain ⟨K,s,hs',hL⟩ := hF.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨G,hG,he⟩ := hL.extend_finite_dimension
  have he' : F =ᶠ[𝓝 0] G := (eventually_mem_set.mpr hs').mono fun _ hx => he hx
  have hz' : G 0 = 0 := he'.self_of_nhds.symm.trans hz
  refine transfer (lifted hG.locallyLipschitz hz' hp hq ?_ ?_ hs hβ) he'.symm
  · filter_upwards [he',hP] with z hh hh' using hh ▸ hh'
  · filter_upwards [he',hQ] with z hh hh' using hh ▸ hh'

theorem necessary (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (hp : AnalyticAt ℝ p 0) (hq : AnalyticAt ℝ q 0)
    (hP : ∀ᶠ z in 𝓝 0, (F z).re = z.re * p z)
    (hQ : ∀ᶠ z in 𝓝 0, (F z).im = z.im * q z)
    (hiso : ∀ᶠ z in 𝓝 0, F z = 0 → z = 0)
    (hne : p 0 ≠ 0 ∨ q 0 ≠ 0) (h : Quadrant F) : Good p := by
  have hb : p 0 = 0 → fderiv ℝ (fun z => (F z).im) 0 I ≠ 0 := by
    intro hp0
    have h' : (fun z => (F z).im) =ᶠ[𝓝 0] (im * q) := hQ
    have hd := (imCLM.hasFDerivAt.mul hq.differentiableAt.hasFDerivAt).fderiv
    rw [h'.fderiv_eq,show fderiv ℝ (im * q) 0 = _ from hd]
    simpa using hne.resolve_left (not_ne_iff.mpr hp0)
  have hgraph : ∀ᶠ x in 𝓝 (0:ℝ), (F (graph (fun _ => 0) x)).im = 0 := by
    have ht : Tendsto (graph (fun _ => 0)) (𝓝 0) (𝓝 0) :=
      show Tendsto ofReal (𝓝 0) (𝓝 0) by simpa using continuous_ofReal.tendsto 0
    filter_upwards [ht.eventually hQ] with x hx
    rw [hx]
    simp [graph]
  have hl : Leaves F := by
    obtain ⟨γ,hγ,hd⟩ := h
    exact ⟨γ,hγ,fun t ht => ⟨(hd t ht).1,(hd t ht).2.1⟩⟩
  rcases (departure_iff hF hp hz hP hiso hb (fun _ =>
    ⟨analyticAt_const,rfl,hgraph⟩)).mp hl with hpos|⟨_,hs⟩
  · have ht : Tendsto ofReal (𝓝 (0:ℝ)) (𝓝 0) := by simpa using continuous_ofReal.tendsto 0
    exact ((hp.continuousAt.tendsto.comp ht).eventually
      (lt_mem_nhds hpos)).filter_mono nhdsWithin_le_nhds
  · exact hs


theorem corner_iff (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (hp : AnalyticAt ℝ p 0) (hq : AnalyticAt ℝ q 0)
    (hP : ∀ᶠ z in 𝓝 0, (F z).re = z.re * p z)
    (hQ : ∀ᶠ z in 𝓝 0, (F z).im = z.im * q z)
    (hiso : ∀ᶠ z in 𝓝 0, F z = 0 → z = 0)
    (hne : p 0 ≠ 0 ∨ q 0 ≠ 0) :
    Quadrant F ↔ (∀ᶠ x : ℝ in 𝓝[>] 0, 0 < p (x:ℂ)) ∧
      (∀ᶠ y : ℝ in 𝓝[>] 0, 0 < q ⟨0,y⟩) := by
  have ht : Tendsto swap (𝓝 0) (𝓝 0) := by simpa using swap.continuous.tendsto 0
  have hp' : AnalyticAt ℝ (q ∘ swap) 0 :=
    (show AnalyticAt ℝ q (swap 0) by simpa).comp (swap.analyticAt _)
  have hq' : AnalyticAt ℝ (p ∘ swap) 0 :=
    (show AnalyticAt ℝ p (swap 0) by simpa).comp (swap.analyticAt _)
  have hf' : AnalyticAt ℝ (switch F) 0 := (swap.analyticAt _).comp
    ((show AnalyticAt ℝ F (swap 0) by simpa).comp (swap.analyticAt _))
  have hz' : switch F 0 = 0 := by simp [switch,hz]
  have hP' : ∀ᶠ z in 𝓝 0, (switch F z).re = z.re * (q ∘ swap) z := ht.eventually hQ
  have hQ' : ∀ᶠ z in 𝓝 0, (switch F z).im = z.im * (p ∘ swap) z := ht.eventually hP
  have hi : ∀ᶠ z in 𝓝 0, switch F z = 0 → z = 0 := by
    filter_upwards [ht.eventually hiso] with z h
    intro he
    exact swap.injective ((h (swap.injective (he.trans (map_zero swap).symm))).trans
      (map_zero swap).symm)
  constructor
  · intro h
    refine ⟨necessary hF hz hp hq hP hQ hiso hne h,?_⟩
    exact necessary hf' hz' hp' hq' hP' hQ' hi (by simpa using hne.symm) (switched h)
  · rintro ⟨hs,hs'⟩
    have hq0 := nonneg hp'.continuousAt hs'
    simp only [Function.comp_apply,map_zero] at hq0
    rcases hq0.eq_or_lt with he|hh
    · have hp0 := (nonneg hp.continuousAt hs).lt_of_ne
        (Ne.symm (hne.resolve_right (not_ne_iff.mpr he.symm)))
      have hu := sufficient hf' hz' hp' hq' hP' hQ' hs' (by simpa using hp0)
      have hsw : switch (switch F) = F := by funext z; simp [switch]
      exact hsw ▸ switched hu
    exact sufficient hF hz hp hq hP hQ hs hh

end Corner
end Plane.Departure
