import Plane.AlgebraicSeriesTests
import Plane.ProbeUpper

/-!
# Exact algebraic Taylor programs and the forward and reverse flows

The input consists of the two enumerable graphs for exact algebraic
coefficients and absolute tail cutoffs. Uniformly on their promise domain
they give the point and compact bounds, a germ with exact homogeneous
coefficients, and remainder bounds on the unit polydisk.
-/
noncomputable section
namespace Plane.AlgebraicSeries
open Euler.Net Focal.Exact LocalFlow ChooseRay Rates Scalar
open Escape (coords)

variable {P : Program} {F : ℕ → ℂ → ℂ} {D : ℕ → Prop} {e : ℕ} {X : ℂ → ℂ}

theorem Name.zero (h : Name P e (pointField X)) : X 0 = 0 := by
  obtain ⟨A,hA⟩ := h
  apply coords.injective
  simpa [pointField] using hA.zero

theorem Name.lip (h : Name P e (pointField X)) : LocallyLipschitz X := by
  obtain ⟨A,hA⟩ := h
  have hv := coords.symm.toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp
    (hA.compile.locallyLipschitz.comp coords.toContinuousLinearMap.lipschitzWith.locallyLipschitz)
  simpa [Function.comp_def] using hv

theorem Name.analytic (h : Name P e (pointField X)) : AnalyticAt ℝ X 0 := by
  obtain ⟨p,hp,_⟩ := h.data
  have ha : AnalyticAt ℝ (pointField X) (coords 0) := by
    simpa only [map_zero] using hp.expansion.analyticAt
  simpa [Function.comp_def] using
    ((coords.symm.analyticAt _).comp (ha.comp (coords.analyticAt (0:ℂ))))

theorem probe (P : Program) (h : ∀ e, D e → Name P e (pointField (F e))) :
    Nonempty (Probe.Data D F) := by
  obtain ⟨o,ho⟩ := Series.named_oracle (compile P)
  refine ⟨fun e he => (h e he).lip,fun e he => (h e he).zero,o,?_⟩
  intro e he
  obtain ⟨A,hA⟩ := h e he
  exact ho _ _ _ hA.compile

theorem bridge (P : Program) (h : ∀ e, D e → Name P e (pointField (F e))) :
    ∃ (q : Tails) (f b : ℕ → Evolution ℂ), Tails.Enumerable q ∧
      Probe.System (fun e _ => D e) f F ∧
      ∀ e, D e → (f e).Reverses (b e) ∧ (b e).Solves (- F e) ∧ AnalyticAt ℝ (F e) 0 ∧
        ∃ p, Isolates.Program algebraicNames.val P.coeff e (pointField (F e)) p ∧
          Tails.Bounds q e (pointField (F e)) p := by
  obtain ⟨s⟩ := probe P h
  refine ⟨tails P.coeff (disk P),s.flow,s.reverse,tails_re P.coeff_re (disk_re P),
    s.system,fun e he => ⟨s.reverses e he,?_,(h e he).analytic,(h e he).data⟩⟩
  rw [Probe.Data.reverse,dite_eq_left he]
  exact evolution_solves_lip (s.lip e he).neg _

theorem upper {G : ℕ → Pt → Pt} (h : ∀ e, D e → Name P e (G e)) :
    Upper PiThree D (fun e => ODE.LS (G e)) ∧ Upper SigmaThree D (fun e => ODE.LAS (G e)) ∧
      Upper PiTwo D (fun e => ODE.GAS (G e)) := by
  apply Series.upper (p := compile P)
  · intro e he
    obtain ⟨A,hA⟩ := h e he
    exact ⟨_,hA.compile⟩
  · intro e he
    obtain ⟨A,hA⟩ := h e he
    exact hA.zero

end Plane.AlgebraicSeries
