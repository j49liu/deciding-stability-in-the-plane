import Plane.ChainIdentity
import Plane.ShearLeaf
import Plane.ShearSearch
import Plane.ShearStability

/-! # Characteristic decisions with no isolation promise -/
noncomputable section
namespace Plane.Chain
open Euler.Net Search AlgebraicSeries Foliate Filter Topology

theorem incoming_decision : IncomingDecision := by
  intro D V h
  apply by_decision (zero_germ (F := fun e => pointField (V e)) (fun e he => (h e he).1))
  · apply negative
    intro e he hc
    have hs := h e he.1
    have hz := Arm.point_zero.mp he.2
    have ha : AnalyticAt ℝ (-V e) 0 := hs.analytic.neg
    have h₀ : (-V e) 0 = 0 := by simp [hs.2]
    exact Sector.outgoing_original ha h₀ (by simpa using hc)
      (Sector.stable_zero ha h₀ (by simpa using hz.neg))
  have test (z : Bool) : ∃ P : ℕ → Prop, REPred P ∧ ∀ e, D e →
      ¬ pointField (V e) =ᶠ[𝓝 0] 0 → (P e ↔ answer z (Characteristic (V e))) := by
    obtain ⟨Y,hy,hs⟩ := Signed.search z
    obtain ⟨P,hP,hc⟩ := Route.search z _ (Route.leaf_re z hy) (Route.leaf_correct hs)
    refine ⟨P,hP,fun e he hn => ?_⟩
    simpa only [complexify_point] using hc (h e he).1 (by simp [pointField,(h e he).2]) hn
  obtain ⟨Y,hy,ht⟩ := test true
  obtain ⟨N,hn,hf⟩ := test false
  exact race hy hn fun e he => ⟨ht e he.1 he.2,hf e he.1 he.2⟩

variable {D : ℕ → Prop} {V : ℕ → ℂ → ℂ}

theorem all_characteristics (h : ∀ e, D e → Input e (V e)) :
    DecidesOn D (fun e => Characteristic (-V e)) ∧
      DecidesOn D (fun e => Characteristic (V e)) :=
  incoming_decision.both h

theorem nonisolated_ls (h : ∀ e, D e → Input e (V e))
    (hi : ∀ e, D e → ¬ Cycle.Isolated (V e)) : DecidesOn D (fun e => ODE.LS (V e)) :=
  incoming_decision.nonisolated h hi

theorem stability_off_monodromy (h : ∀ e, D e → Input e (V e))
    (hm : ∀ e, D e → ¬ Monodromic (V e)) :
    DecidesOn D (fun e => ODE.LS (V e)) ∧ DecidesOn D (fun e => ODE.LAS (V e)) :=
  incoming_decision.off_monodromy h hm

theorem ls_iff_monodromic (h : ∀ e, D e → Input e (V e)) :
    DecidesOn D (fun e => ODE.LS (V e)) ↔
      DecidesOn (fun e => D e ∧ Monodromic (V e)) (fun e => ODE.LS (V e)) :=
  incoming_decision.ls_iff h

theorem predictions (h : ∀ e, D e → Input e (V e))
    (hn : Nonaccumulation) : Guess.Predictions D V :=
  incoming_decision.predictions h hn

theorem polynomial_predictions (h : ∀ e, D e → Input e (V e))
    (hp : ∀ e, D e → Guess.PolynomialAtZero (V e)) (u : Hilbert16.ODE.Uniform) :
    Guess.Predictions D V :=
  incoming_decision.polynomial_predictions h hp u

end Plane.Chain
