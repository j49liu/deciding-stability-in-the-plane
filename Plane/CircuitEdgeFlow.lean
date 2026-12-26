import Plane.CircuitInduction
import Plane.GerkoGermFlow

/-! # Regular passages with the edge coordinate as clock -/
noncomputable section
namespace Plane.Foliate.Circuit.Edge
open Filter Topology Set Real
abbrev P := ℝ × ℝ

theorem solve {a : ℝ × P → ℝ} (ha : AnalyticAt ℝ a 0) :
    ∃ z : P → ℝ, AnalyticAt ℝ z 0 ∧ (∀ᶠ x in 𝓝 (0:ℝ), z (x,0) = 0) ∧
      ∀ᶠ p in 𝓝 (0:P), HasDerivAt (fun t => z (p.1,t)) (a (p.1,p.2,z p)) p.2 := by
  let F : ℝ × P → P := fun p => (1,a p)
  have hF : AnalyticAt ℝ F 0 := analyticAt_const.prod ha
  obtain ⟨g,U,hU,δ,hδ,hg⟩ := Dulac.GermFlow.analytic_local hF
  have h₀ : (0:ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos hδ,hδ⟩
  have he : ∀ᶠ x in 𝓝 (0:ℝ), (x,(0:P)) ∈ U :=
    (show Tendsto (fun x : ℝ => (x,(0:P))) (𝓝 0) (𝓝 0) from
      tendsto_id.prodMk_nhds tendsto_const_nhds) hU
  have hz := hg (0,0) he.self_of_nhds
  let z : P → ℝ := fun p => (g ((p.1,0),p.2)).2
  have h : AnalyticAt ℝ z 0 :=
    analyticAt_snd.comp ((hz.2 0 h₀).1.comp_of_eq
      ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd) rfl)
  refine ⟨z,h,he.mono fun x hx => congrArg Prod.snd (hg _ hx).1,?_⟩
  have hu : Tendsto (@Prod.fst ℝ ℝ) (𝓝 0) (𝓝 0) := continuousAt_fst
  have hv : Tendsto (@Prod.snd ℝ ℝ) (𝓝 0) (𝓝 0) := continuousAt_snd
  filter_upwards [hu.eventually he,hv.eventually (isOpen_Ioo.eventually_mem h₀)] with p hx ht
  obtain ⟨hs,hd⟩ := hg _ hx
  let c (t : ℝ) := g ((p.1,0),t)
  have hc (t) (h : t ∈ Ioo (-δ) δ) : HasDerivAt (fun u => (c u).1) 1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hd t h).2
  have hy : EqOn (fun u => (c u).1) id (Ioo (-δ) δ) := by
    apply (convex_Ioo (-δ) δ).eqOn_of_fderivWithin_eq
      (fun t h => (hc t h).differentiableAt.differentiableWithinAt)
      differentiableOn_id isOpen_Ioo.uniqueDiffOn _ h₀ (congrArg Prod.fst hs)
    intro t ht'
    exact ((hc t ht').hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (isOpen_Ioo.uniqueDiffOn t ht')).trans
      ((hasDerivAt_id t).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (isOpen_Ioo.uniqueDiffOn t ht')).symm
  have h₁ : HasDerivAt (fun t => z (p.1,t)) (a (p.1,(c p.2).1,z p)) p.2 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ (hd _ ht).2
  rwa [show (c p.2).1 = p.2 from hy ht] at h₁

end Plane.Foliate.Circuit.Edge
