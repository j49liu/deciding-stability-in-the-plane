import Plane.SlitResult
import Plane.ChooseRayTurn

/-! # Polynomial predictions after orienting the transverse ray

A reflection transports the ray and its projection neighborhood back to
the original flow. Neither the scalar return map nor the samples change,
so the degree bound applies directly to the original coefficients.
-/

noncomputable section
namespace Plane.Return.Predictor
open ChooseRay Set Filter Topology

variable {s : Bool} {f : Evolution ℂ} {P : ℝ → ℝ} {a : ℝ}

def AnalyticSection.unturn (S : AnalyticSection (turn s f) P a) :
    AnalyticSection f P a where
  germ := S.germ
  ray r := mirror s (S.ray r)
  norm_ray r hr := by simpa using S.norm_ray r hr
  time := S.time
  lower := S.lower
  hit r hr := ⟨(S.hit r hr).1,by
    simpa [turn] using congrArg (mirror s) (S.hit r hr).2⟩
  arcs := by
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := S.arcs ε hε
    exact ⟨δ,hδ,fun r hr t ht => by simpa [turn] using h r hr t ht⟩
  first := by
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := S.first ε hε
    refine ⟨δ,hδ,fun x hx hu => ?_⟩
    obtain ⟨t,ht,hb,r,hr,hh⟩ := h (mirror s x) (by simpa using hx) (by simpa using hu)
    exact ⟨t,ht,fun u h' => by simpa [turn] using hb u h',r,hr,
      by simpa [turn] using congrArg (mirror s) hh⟩
  analytic := S.analytic
  no_earlier := by
    intro r hr t ht w hw he
    apply S.no_earlier r hr t ht w hw
    change f.run (mirror s (S.ray r)) t = mirror s (S.ray w) at he
    simpa [turn] using congrArg (mirror s) he
  projection := by
    intro r hr U hU
    have hm : Tendsto (mirror s) (𝓝 (mirror s (S.ray r))) (𝓝 (S.ray r)) := by
      simpa using (mirror s).continuous.continuousAt.tendsto (x := mirror s (S.ray r))
    apply mem_of_superset (hm.eventually_mem (S.projection r hr U hU))
    rintro y ⟨w,hw,t,ht,hl,he⟩
    exact ⟨w,hw,t,ht,by simpa [turn] using hl,
      by simpa [turn] using congrArg (mirror s) he⟩
  through_zero := by simp [S.through_zero]
  ray_cont := (mirror s).continuous.comp_continuousOn S.ray_cont

end Plane.Return.Predictor

namespace Plane.Slit
open ChooseRay Set Filter Return.Predictor Evolution.PolynomialChart LocalFlow

variable {D : ℕ → Prop} {v : ℕ → ℂ} {a : ℕ → ℝ} {P : ℕ → ℝ → ℝ}

theorem Input.turned_polynomial_predictions {d B : ℕ} {s : ℕ → Bool} {C : ℕ → ℕ → ℕ → ℂ}
    (h : Input D (fun e => turn (s e) (original d (C e)))
      (fun e => ChooseRay.field (s e) (raw d (C e))) v a P)
    (hp : DegreePrediction d B) :
    ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ e, D e →
      (∀ᶠ n in atTop, Correct (original d (C e)).LS (original d (C e)).LAS (G e n)) ∧
      (Changes (G e)).Finite ∧ (Changes (G e)).ncard ≤ 1 + B := by
  have ha : RegularArcs h := by
    intro i _ r _ t _
    apply field_analyticAt
    exact Finset.analyticAt_fun_sum (f := forms (C i)) (Finset.Icc 1 d)
      (fun j _ => forms_analytic (C i) j _)
  have hr := h.analytic_returns (b := fun e => turn (s e) (negative d (C e))) ha
    (fun e _ => turn_reverse _ (reverses (raw_regular _ _) (raw_zero _ _)))
  obtain ⟨L,hL,hl⟩ := h.signs false
  obtain ⟨R,hR,hu⟩ := h.signs true
  exact hp C D P a (fun e he => ((h.rays e he).analyticSection
    (h.field.solves e he) (hr e he)).unturn) L R hL hR hl hu

end Plane.Slit
