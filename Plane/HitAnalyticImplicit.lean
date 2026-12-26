import Plane.HitAnalyticArc
import Plane.HitAnalyticFirst

/-! # An analytic germ at a transverse hit -/

noncomputable section
namespace Plane.Hit
open Filter Topology
open scoped ContDiff

theorem implicit_root {G : ℝ × ℝ → ℝ} {r t d : ℝ}
    (ha : AnalyticAt ℝ G (r,t)) (hz : G (r,t) = 0)
    (hd : HasDerivAt (fun u => G (r,u)) d t) (hne : d ≠ 0) :
    ∃ ψ : ℝ → ℝ, AnalyticAt ℝ ψ r ∧ ψ r = t ∧
      ∀ᶠ p in 𝓝 (r,t), G p = 0 ↔ ψ p.1 = p.2 := by
  have hc : ContDiffAt ℝ ω G (r,t) := ha.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hv : HasFDerivAt (fun u : ℝ => (r,u)) (.inr ℝ ℝ ℝ) t :=
    (hasFDerivAt_const r t).prodMk (hasFDerivAt_id t)
  have hg := (hc.differentiableAt (by simp)).hasFDerivAt.comp t hv
  have hright : (fderiv ℝ G (r,t) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    let e : ℝ ≃L[ℝ] ℝ := (LinearEquiv.smulOfUnit (Units.mk0 d hne)).toContinuousLinearEquiv
    refine ⟨e,Eq.trans ?_ (hd.hasFDerivAt.unique hg)⟩
    apply ContinuousLinearMap.ext
    intro x
    exact mul_comm d x
  refine ⟨hc.implicitFunction hn hright,(hc.contDiffAt_implicitFunction hn hright).analyticAt,
    hc.implicitFunction_apply_self hn hright,?_⟩
  simpa only [hz] using hc.eventually_apply_eq_iff_implicitFunction hn hright

end Plane.Hit

namespace Plane.Slit
open Filter Set Topology Evolution
open scoped ComplexConjugate

variable {f : Evolution ℂ} {F : ℂ → ℂ} {v : ℂ} {r t y : ℝ}

theorem track_analytic (D : Data f F v r t y) (hd : f.Solves F)
    (ha : ∀ u ∈ Icc 0 t, AnalyticAt ℝ F (f.run (pt v r) u)) :
    AnalyticAt ℝ (track f v) (r,t) := by
  have hz : AnalyticAt ℝ (fun p : ℝ × ℝ => pt v p.1) (r,t) :=
    ((Complex.ofRealCLM.analyticAt _).comp analyticAt_fst).fun_mul analyticAt_const
  exact (Hit.along hd D.pos D.live ha).comp_of_eq (hz.prod analyticAt_snd) rfl

theorem crossing_germ (D : Data f F v r t y) (hd : f.Solves F)
    (ha : AnalyticAt ℝ (track f v) (r,t)) :
    ∃ ψ : ℝ → ℝ, AnalyticAt ℝ ψ r ∧ ψ r = t ∧
      ∀ᶠ p in 𝓝 (r,t), side v (track f v p) = 0 ↔ ψ p.1 = p.2 := by
  have hc : AnalyticAt ℝ (fun p => side v (track f v p)) (r,t) :=
    (Complex.imCLM.analyticAt _).comp (ha.fun_mul analyticAt_const)
  have hz : side v (track f v (r,t)) = 0 := by
    unfold track
    rw [D.hit,(coordinates D.unit y).2]
  exact Hit.implicit_root hc hz (side_deriv hd D.pos.le D.live) (by
    rw [D.hit]
    exact D.arrive.ne')

end Plane.Slit
