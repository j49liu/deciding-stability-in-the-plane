import Plane.ArmProjectChart

/-! # Analytic parametrizations at the vertices of the resolution -/

noncomputable section
namespace Plane.Resolve.Arm
open Euler.Net AlgebraicSeries BlowupJet Filter Topology

structure Branch (a : Option Bool) (F : GermMap) (γ : ℝ → Pt) : Prop where
  analytic : AnalyticAt ℝ γ 0
  center : γ 0 = 0
  inside : ∀ᶠ t in 𝓝 (0:ℝ), t ≠ 0 → Off a (γ t) ∧ F (γ t) = 0

/-- Arbitrarily short parameter intervals still cover the germ. This
allows one common interval for disjointness and all local identities. -/
structure Family (a : Option Bool) (F : GermMap) (C : Set (ℝ → Pt)) : Prop where
  finite : C.Finite
  branch : ∀ γ ∈ C, Branch a F γ
  separate : ∀ γ ∈ C, ∀ η ∈ C, ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ),
    p.1 ≠ 0 → γ p.1 = η p.2 → γ = η ∧ p.1 = p.2
  covers : ∀ ε > (0:ℝ), ∀ᶠ z in 𝓝 (0:Pt), Off a z → F z = 0 →
    ∃ γ ∈ C, ∃ t : ℝ, t ≠ 0 ∧ |t| < ε ∧ γ t = z

variable {A : Jet} {a : Option Bool} {b s : Bool} {c : ℝ} {F G : GermMap}
  {γ : ℝ → Pt} {m : ℕ}

theorem Branch.near (h : Branch a F γ) : Tendsto γ (𝓝 0) (𝓝 0) :=
  h.center ▸ h.analytic.continuousAt.tendsto

theorem Branch.project (hc : s = true → c = 0)
    (ht : ∀ᶠ z in 𝓝 (0:Pt), F (chart s c z) = z 0 ^ m • G z)
    (h : Branch (some (incident a s c)) G γ) :
    Branch a F (chart s c ∘ γ) := by
  refine ⟨(chart_analytic s c).comp_of_eq h.analytic h.center,?_,?_⟩
  · rw [Function.comp_apply,h.center,chart_zero]
  filter_upwards [h.inside,h.near.eventually (off_chart a hc),h.near.eventually ht]
    with t hi ho he hn
  obtain ⟨hx,hg⟩ := hi hn
  exact ⟨ho.mpr hx,he.trans (by rw [hg,smul_zero])⟩

theorem terminal (hf : Expansion A F) (h : Stop A F b) : ∃ C, Family (some b) F C := by
  rcases h with hu|⟨rfl,m,ψ,hm⟩
  · refine ⟨∅,Set.finite_empty,by simp,by simp,fun ε _ => ?_⟩
    filter_upwards [hf.analytic.continuousAt.eventually_ne hu] with z hz _ h0
    exact (hz h0).elim
  let γ : ℝ → Pt := fun t => ![t,ψ t]
  refine ⟨{γ},Set.finite_singleton _,?_,?_,?_⟩
  · rintro _ rfl
    refine ⟨?_,?_,?_⟩
    · apply AnalyticAt.pi
      intro i
      fin_cases i
      · exact analyticAt_id
      exact hm.analytic
    · funext i
      fin_cases i <;> simp [γ,hm.zero]
    filter_upwards [(graph_near hm.analytic hm.zero).eventually (hm.graph hf)] with t he hn
    exact ⟨⟨hn,by simp⟩,he.mpr rfl⟩
  · rintro _ rfl _ rfl
    exact .of_forall fun _ _ h => ⟨rfl,congrFun h 0⟩
  intro ε hε
  have hx : ∀ᶠ z in 𝓝 (0:Pt), |z 0| < ε :=
    (continuous_apply 0).abs.continuousAt.tendsto.eventually (gt_mem_nhds (by simpa))
  filter_upwards [hx,hm.graph hf] with z hz he ho hu
  refine ⟨γ,rfl,z 0,ho.1,hz,?_⟩
  funext i
  fin_cases i
  · rfl
  exact (he.mp hu).symm

end Plane.Resolve.Arm
