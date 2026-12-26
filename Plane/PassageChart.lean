import Plane.PassageOrbit

/-!
# Periodicity equals a fixed point of two local passages

Analytic flow dependence supplies a passage near any positive period,
without a choice of the least positive period. Three successive hits
on a periodic orbit include a repeated point. Local injectivity of the
passage then gives a fixed point of its square.
-/
noncomputable section
namespace Plane.Passage
open Plane.Transverse Plane.Evolution Set Filter Topology Complex

variable {f b : Evolution ℂ} {F : ℂ → ℂ} {x : ℂ} {T : ℝ}
  {e : OpenPartialHomeomorph ℂ ℂ}

theorem branch (ha : AnalyticFlow f b) (hr : f.Reverses b) (hf : f.ForwardComplete)
    (hb : b.ForwardComplete) (he : (⇑e) = box f b F x) (ht : (0:ℂ) ∈ e.source)
    (han : AnalyticAt ℝ e.symm x) (hT : 0 < T) (hret : f.run x T = x) :
    ∃ P τ : ℝ → ℝ, AnalyticAt ℝ P 0 ∧ P 0 = 0 ∧ Tendsto τ (𝓝 0) (𝓝 T) ∧
      ∀ᶠ r in 𝓝 0, 0 < τ r ∧ f.run (line F x r) (τ r) = line F x (P r) := by
  let B (r : ℝ) := signed f b (line F x r,T)
  have hB : AnalyticAt ℝ B 0 := by
    have ha' : AnalyticAt ℝ (signed f b) (line F x 0,T) := by simpa using ha x T hT.le
    exact ha'.comp (f := fun r => (line F x r,T)) ((analytic_line F x).prod analyticAt_const)
  have hBr (r : ℝ) : B r = f.run (line F x r) T := by simp [B,signed,splice,hT.le]
  have h₀ : B 0 = x := by rw [hBr,origin,hret]
  have he₀ : e 0 = x := by rw [he,box_zero]
  have h₁ : e.symm (B 0) = 0 := by rw [h₀,← he₀,e.left_inv ht]
  have hk : AnalyticAt ℝ (e.symm ∘ B) 0 :=
    (show AnalyticAt ℝ e.symm (B 0) by rwa [h₀]).comp hB
  let P (r : ℝ) := (e.symm (B r)).re
  let τ (r : ℝ) := T - (e.symm (B r)).im
  have hh : AnalyticAt ℝ τ 0 := analyticAt_const.sub ((imCLM.analyticAt _).comp hk)
  have hτ : Tendsto τ (𝓝 0) (𝓝 T) := by
    simpa only [show τ 0 = T by simp [τ,h₁]] using hh.continuousAt.tendsto
  refine ⟨P,τ,(reCLM.analyticAt _).comp hk,by simp [P,h₁],hτ,?_⟩
  have hm : B 0 ∈ e.target := by rw [h₀,← he₀];exact e.map_source ht
  filter_upwards [hτ.eventually (lt_mem_nhds hT),hB.continuousAt.eventually
    (e.open_target.eventually_mem hm)] with r hr' hm'
  refine ⟨hr',?_⟩
  unfold τ at hr' ⊢
  unfold P
  rw [hBr] at hr' hm' ⊢
  exact hit hr hf hb he hT hm' (sub_pos.mp hr')

theorem fixed (hc : Continuous F) (hz : ∀ z, z ≠ 0 → F z ≠ 0)
    (hr : f.Reverses b) (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    (hd : f.Solves F) (hx : x ≠ 0) (he : (⇑e) = box f b F x) (ht : (0:ℂ) ∈ e.source)
    {P τ : ℝ → ℝ} (hp : Tendsto P (𝓝 0) (𝓝 0)) (ht' : Tendsto τ (𝓝 0) (𝓝 T))
    (hpass : ∀ᶠ r in 𝓝 0, 0 < τ r ∧ f.run (line F x r) (τ r) = line F x (P r)) :
    ∀ᶠ r in 𝓝 0, line F x r ∈ f.Cycles ↔ P (P r) = r := by
  obtain ⟨C,hC⟩ := segment hc (hz _ hx)
  have hl : Tendsto (line F x) (𝓝 0) (𝓝 x) := by
    simpa using (analytic_line F x).continuousAt.tendsto
  have h₁ : Tendsto (fun r : ℝ => (⟨r,τ r-τ (P r)⟩:ℂ)) (𝓝 0) (𝓝 0) := by
    have h := (continuous_ofReal.continuousAt.tendsto (x := 0)).add
      ((continuous_ofReal.continuousAt.tendsto.comp (ht'.sub (ht'.comp hp))).mul_const I)
    refine (show Tendsto (fun r : ℝ => (r:ℂ) + ((τ r-τ (P r):ℝ):ℂ) * I)
      (𝓝 0) (𝓝 0) from by simpa [Function.comp_def] using h).congr' ?_
    exact Eventually.of_forall fun r => Complex.ext (by simp) (by simp)
  have h₂ : Tendsto (fun r => (P r:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using continuous_ofReal.continuousAt.tendsto.comp hp
  filter_upwards [hpass,hp.eventually hpass,hC,hp.eventually hC,hp.eventually (hp.eventually hC),
    hl.eventually (eventually_ne_nhds hx),h₁.eventually (e.open_source.eventually_mem ht),
    h₂.eventually (e.open_source.eventually_mem ht)] with r h h' c c' c'' hn hw hw'
  have hsum := add_pos h.1 h'.1
  have hs : f.run (line F x r) (τ r + τ (P r)) = line F x (P (P r)) := by
    rw [f.evolve _ _ _ h.1.le h'.1.le (hf _ _ hsum.le),h.2,h'.2]
  have inj : Function.Injective (line F x) := by
    intro u v h
    exact smul_left_injective ℝ (inv_ne_zero (div_ne_zero I_ne_zero (hz _ hx)))
      (add_left_cancel h)
  constructor
  · intro hy
    have hh := two_hits C hd hf hr (hz _ hn) hy.2 c h.1.le hsum.le
      (by rwa [h.2]) (by rwa [hs])
    rw [h.2,hs] at hh
    rcases hh with h₀|h₀|h₀
    · have he' := inj h₀
      rw [← he',← he']
    · exact (inj h₀).symm
    · have he' := no_collision hr hf hb he h.1.le h'.1.le hw hw'
        (h.2.trans (h₀.trans h'.2.symm))
      rw [← he',← he']
  · intro hu
    exact ⟨hn,_,hsum,hf _ _ hsum.le,by rwa [hu] at hs⟩


theorem analytic_returns (ha : AnalyticFlow f b)
    (hc : Continuous F) (hz : ∀ z, z ≠ 0 → F z ≠ 0)
    (hr : f.Reverses b) (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    (hd : f.Solves F) : f.AnalyticReturns := by
  intro x hx
  obtain ⟨e,he,ht,han⟩ := inverse ha hr hf hb hd (hz _ hx.1)
  obtain ⟨T,hT,_,hret⟩ := hx.2
  obtain ⟨P,τ,hP,h₀,hτ,hh⟩ := branch ha hr hf hb he ht han hT hret
  have he₀ : e 0 = x := by rw [he,box_zero]
  have hs : x ∈ e.target := he₀ ▸ e.map_source ht
  have hin : e.symm x = 0 := by rw [← he₀,e.left_inv ht]
  let R (z : ℂ) := (e.symm z).re
  have hz₀ : R x = 0 := by simp [R,hin]
  have hc' : ContinuousAt R x := continuous_re.continuousAt.comp han.continuousAt
  have hnear : Tendsto R (𝓝 x) (𝓝 0) := by simpa only [hz₀] using hc'.tendsto
  have ht' : Tendsto P (𝓝 0) (𝓝 0) := by simpa only [h₀] using hP.continuousAt.tendsto
  refine ⟨⟨R,P ∘ P,hc',?_,?_,?_,?_⟩⟩
  · rw [hz₀]
    exact (show AnalyticAt ℝ P (P 0) by rwa [h₀]).comp hP
  · filter_upwards [e.open_target.eventually_mem hs,
      hnear.eventually (fixed hc hz hr hf hb hd hx.1 he ht ht' hτ hh)] with y hy hy'
    exact (cycles_box hr hf hb he hy).trans hy'
  · rw [hz₀]
    exact (e.open_target.eventually_mem hs).mono fun _ hy => thin e hy
  · rw [hz₀]
    exact (e.open_target.eventually_mem hs).mono fun _ hy => fiber hr hx.2 he hy

end Plane.Passage
