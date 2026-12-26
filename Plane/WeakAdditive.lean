import Plane.WeakRatio

/-!
# Analytic reduction of the weak corner to the additive slope

The inverse-power coordinate v is singular. The actual coordinate
change X is analytic and invertible at zero. We express the derivative
identity in X without denominators.
-/
noncomputable section
namespace Plane.Weak
open Filter Topology

variable {k : ℕ} {γ : ℝ} {X g a : ℝ → ℝ} {R M f u : P → ℝ}
  {e d : OpenPartialHomeomorph P P}

structure Additive (f : P → ℝ) (k : ℕ) (γ : ℝ) (M : P → ℝ)
    (e : OpenPartialHomeomorph P P) : Prop where
  order : 0 < k
  remainder : AnalyticAt ℝ M 0
  source : (0:P) ∈ e.source
  analytic : AnalyticAt ℝ e 0
  inverse : AnalyticAt ℝ e.symm 0
  first : ∀ y, e (0,y) = (0,y)
  height : ∀ z, (e z).2 = z.2
  positive : ∀ z, 0 < (e z).1 ↔ 0 < z.1
  velocity : ∀ᶠ z in 𝓝 (0:P), 0 < z.1 →
    (k:ℝ) * (fderiv ℝ e z (field f z)).1 * slope k γ M (e z) = (e z).1 ∧
      (fderiv ℝ e z (field f z)).2 = -(e z).2

theorem Additive.origin (h : Additive f k γ M e) : e 0 = 0 := h.first 0

theorem Additive.inverse_origin (h : Additive f k γ M e) : e.symm 0 = 0 := by
  calc
    _ = e.symm (e 0) := congrArg e.symm h.origin.symm
    _ = 0 := e.left_inv h.source

theorem Additive.compose (hd : Additive u k γ M d) (he : Conjugates f u e) :
    Additive f k γ M (e.trans d) := by
  have ht : Tendsto e (𝓝 0) (𝓝 0) := by
    simpa only [he.origin] using he.analytic.continuousAt.tendsto
  refine ⟨hd.order,hd.remainder,
    ⟨he.source,show e 0 ∈ d.source from he.origin.symm ▸ hd.source⟩,
    hd.analytic.comp_of_eq he.analytic he.origin,
    he.inverse.comp_of_eq hd.inverse hd.inverse_origin,?_,?_,?_,?_⟩
  · intro y
    rw [OpenPartialHomeomorph.trans_apply,he.first,hd.first]
  · intro z
    rw [OpenPartialHomeomorph.trans_apply,hd.height,he.height]
  · intro z
    exact (hd.positive _).trans (he.positive z)
  filter_upwards [he.push,ht.eventually hd.velocity,he.analytic.eventually_analyticAt,
    ht.eventually hd.analytic.eventually_analyticAt] with z hp hq hz hw hx
  have hc : (⇑(e.trans d)) = d ∘ e := rfl
  rw [hc,fderiv_comp z hw.differentiableAt hz.differentiableAt,
    ContinuousLinearMap.comp_apply,hp]
  exact hq ((he.positive _).mpr hx)

theorem horizontal_chart (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0) (hp : 0 < deriv X 0) :
    ∃ E : OpenPartialHomeomorph P P, (⇑E) = (fun z => (X z.1,z.2)) ∧
      (0:P) ∈ E.source ∧ AnalyticAt ℝ E.symm 0 := by
  let L : ℝ ≃L[ℝ] ℝ :=
    (LinearEquiv.smulOfUnit (Units.mk0 (deriv X 0) hp.ne')).toContinuousLinearEquiv
  have he : L.toContinuousLinearMap = ContinuousLinearMap.toSpanSingleton ℝ (deriv X 0) := by
    apply ContinuousLinearMap.ext
    intro x
    exact mul_comm _ _
  have ht : HasStrictFDerivAt X L.toContinuousLinearMap 0 :=
    he.symm ▸ ha.hasStrictDerivAt.hasStrictFDerivAt
  let p := ht.toOpenPartialHomeomorph X
  have hs : (0:ℝ) ∈ p.source := ht.mem_toOpenPartialHomeomorph_source
  have hp₀ : p 0 = 0 := hz
  have hi : AnalyticAt ℝ p.symm 0 := by
    have hh := p.analyticAt_symm' hs ha ht.hasFDerivAt.fderiv
    rwa [hp₀] at hh
  refine ⟨p.prod (OpenPartialHomeomorph.refl ℝ),rfl,⟨hs,Set.mem_univ _⟩,?_⟩
  exact (hi.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd

theorem horizontal_velocity (ha : AnalyticAt ℝ X 0) (f : P → ℝ) :
    ∀ᶠ z in 𝓝 (0:P), fderiv ℝ (fun w : P => (X w.1,w.2)) z (field f z) =
      (deriv X z.1 * (z.1 * f z),-z.2) := by
  have ht : Tendsto (fun z : P => z.1) (𝓝 0) (𝓝 0) := continuousAt_fst.tendsto
  filter_upwards [ht.eventually ha.eventually_analyticAt] with z hz
  have hd := hz.differentiableAt.hasDerivAt.comp_hasFDerivAt z
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have he := (hd.prodMk hasFDerivAt_snd).fderiv
  simp only [Function.comp_apply] at he
  rw [he]
  rfl

theorem normal_additive (hk : 0 < k) (ha : AnalyticAt ℝ a 0) (ha₀ : 0 < a 0)
    (hg : ∀ᶠ x in 𝓝 (0:ℝ), g x = x^k * a x) (hr : AnalyticAt ℝ R 0) :
    ∃ γ M e, Additive (normal g k R) k γ M e := by
  obtain ⟨T,c,D,ht,hz,hp,hs,hd,hv⟩ := scale hk ha ha₀ hg hr
  obtain ⟨E,he,hu,hi⟩ := horizontal_chart ht hz hp
  have he₀ : E 0 = 0 := by rw [he]; exact Prod.ext hz rfl
  have hi₀ : E.symm 0 = 0 := by
    calc
      _ = E.symm (E 0) := congrArg E.symm he₀.symm
      _ = 0 := E.left_inv hu
  refine ⟨c,D ∘ E.symm,E,hk,hd.comp_of_eq hi hi₀,hu,?_,hi,?_,?_,?_,?_⟩
  · rw [he]
    exact (ht.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd
  · intro y
    rw [he]
    exact Prod.ext hz rfl
  · intro z
    rw [he]
  · intro z
    rw [he]
    exact hs _
  filter_upwards [hv,horizontal_velocity ht (normal g k R),E.open_source.eventually_mem hu]
    with z hw hvel hmem hx
  rw [slope,Function.comp_apply,E.left_inv hmem,he,hvel]
  refine ⟨?_,rfl⟩
  dsimp
  linear_combination hw hx

theorem additive (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0)
    (hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < f (x,0)) :
    ∃ k γ M e, Additive f k γ M e := by
  obtain ⟨n,A,hn,ha,h₀,hg⟩ := edge_order (edge_analytic hf) hz hp
  obtain ⟨D,Q,hq,_,hd⟩ := normalize hf hz (2*n+1)
  obtain ⟨c,S,E,he⟩ := normal_additive hn ha h₀ hg hq
  exact ⟨n,c,S,_,he.compose hd⟩

end Plane.Weak
