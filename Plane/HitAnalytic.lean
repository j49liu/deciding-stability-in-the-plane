import Plane.HitAnalyticImplicit

/-! # Analyticity of first return times and first return radii -/

namespace Plane.Slit
open Set Filter Topology Evolution
open scoped ComplexConjugate

variable {f b : Evolution ℂ} {F : ℂ → ℂ} {v : ℂ} {r R a : ℝ} {T P : ℝ → ℝ}

/-- The implicit root is the first hit. Compact avoidance gives the lower
bound on the first hit time, and the implicit root gives the upper bound. -/
theorem analytic_at (hr : f.Reverses b) (hf : f.Solves F)
    (h : ∀ᶠ u in 𝓝 r, Data f F v u (T u) (P u))
    (ha : ∀ t ∈ Icc 0 (T r), AnalyticAt ℝ F (f.run (pt v r) t)) :
    AnalyticAt ℝ T r ∧ AnalyticAt ℝ P r := by
  have D := h.self_of_nhds
  have ht := track_analytic D hf ha
  have hproj : AnalyticAt ℝ (fun p => proj v (track f v p)) (r,T r) :=
    (Complex.reCLM.analyticAt _).comp (ht.fun_mul analyticAt_const)
  have hp : 0 < proj v (track f v (r,T r)) := by
    unfold track
    rw [D.hit,(coordinates D.unit _).1]
    exact D.target
  obtain ⟨ψ,hψ,h₀,hroot⟩ := crossing_germ D hf ht
  have hu : Tendsto (fun x => (x,ψ x)) (𝓝 r) (𝓝 (r,T r)) := by
    rw [← h₀]
    exact tendsto_id.prodMk_nhds hψ.continuousAt.tendsto
  have hp' : ∀ᶠ u in 𝓝 r, 0 < ψ u :=
    hψ.continuousAt.tendsto.eventually (lt_mem_nhds (h₀.symm ▸ D.pos))
  have hle : ∀ᶠ x in 𝓝 r, T x ≤ ψ x := by
    filter_upwards [h,hp',hu.eventually hroot,
      hu.eventually (hproj.continuousAt.tendsto.eventually (lt_mem_nhds hp))] with x hx hx' hg hv
    exact le_of_not_gt fun he => hx.first _ ⟨hx',he⟩ _ hv (recover hx.unit (hg.mpr rfl))
  have hc : ContinuousAt F (pt v r) := by
    simpa only [f.start] using (ha 0 (left_mem_Icc.mpr D.pos.le)).continuousAt
  have hT : ContinuousAt T r := by
    apply tendsto_order.mpr
    constructor
    · intro m hm
      filter_upwards [h,no_earlier D hr hf hc hm] with x hx hv
      exact lt_of_not_ge fun he => hv _ ⟨hx.pos,he⟩ _ hx.target hx.hit
    · intro m hm
      filter_upwards [hle,hψ.continuousAt.tendsto.eventually (gt_mem_nhds
        (show ψ r < m by rwa [h₀]))] with x hx hx' using hx.trans_lt hx'
  have he := (tendsto_id.prodMk_nhds hT.tendsto).eventually hroot
  have hTa : AnalyticAt ℝ T r := by
    apply hψ.congr
    filter_upwards [h,he] with x hx hv
    apply hv.mp
    change side v (f.run (pt v x) (T x)) = 0
    rw [hx.hit,(coordinates hx.unit _).2]
  refine ⟨hTa,?_⟩
  apply (hproj.comp_of_eq (analyticAt_id.prod hTa) rfl).congr
  filter_upwards [h] with x hx
  change proj v (f.run (pt v x) (T x)) = P x
  rw [hx.hit,(coordinates hx.unit _).1]

theorem analytic (ha : ∀ z : ℂ, ‖z‖ < R → AnalyticAt ℝ F z)
    (hr : f.Reverses b) (hf : f.Solves F)
    (h : ∀ r ∈ Ioo 0 a, Data f F v r (T r) (P r) ∧
      ∀ t ∈ Icc 0 (T r), ‖f.run (pt v r) t‖ < R) :
    AnalyticOnNhd ℝ T (Ioo 0 a) ∧ AnalyticOnNhd ℝ P (Ioo 0 a) := by
  have hh (r : ℝ) (hr' : r ∈ Ioo 0 a) : AnalyticAt ℝ T r ∧ AnalyticAt ℝ P r :=
    analytic_at hr hf ((isOpen_Ioo.eventually_mem hr').mono (fun u hu => (h u hu).1))
      (fun t ht => ha _ ((h _ hr').2 t ht))
  exact ⟨fun r hx => (hh r hx).1,fun r hx => (hh r hx).2⟩

end Plane.Slit
