import Plane.SlitMonodromic
import Plane.SlitCompute
import Plane.TurnPolynomial

/-! # Return computation and bounded revisions without a supplied section -/

namespace Plane.ChooseRay.Names
open Set Filter Euler.Net Probe Return.Predictor Evolution.PolynomialChart

theorem compute {D : ℕ → Prop} {f b : ℕ → Evolution ℂ} {F : ℕ → ℂ → ℂ}
    (h : Names D f b F) :
    ∃ (s : ℕ → Bool) (a : ℕ → ℝ) (P : ℕ → ℝ → ℝ)
      (S : Slit.Input D (fun i => turn (s i) (f i)) (fun i => field (s i) (F i))
        (fun _ => 1) a P),
      (∀ i, D i → AnalyticOnNhd ℝ (P i) (Ioo 0 (a i))) ∧
      (let d := fun i (x : Pt) => D i ∧ x 0 ∈ Ioo 0 (a i)
       Known d (fun i x => S.time i (x 0)) ∧ Known d (fun i x => P i (x 0))) := by
  obtain ⟨s,a,P,S,_,_,ha⟩ := h.interval
  exact ⟨s,a,P,S,ha,S.known⟩

theorem polynomial {D : ℕ → Prop} {b : ℕ → Evolution ℂ} {d B : ℕ}
    {C : ℕ → ℕ → ℕ → ℂ}
    (h : Names D (fun i => original d (C i)) b (fun i => raw d (C i)))
    (hp : DegreePrediction d B) :
    ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ e, D e →
      (∀ᶠ n in atTop, Correct (original d (C e)).LS (original d (C e)).LAS (G e n)) ∧
      (Changes (G e)).Finite ∧ (Changes (G e)).ncard ≤ 1 + B := by
  obtain ⟨s,a,P,S,_,_⟩ := h.interval
  exact S.turned_polynomial_predictions hp

theorem polynomial_uniform (u : Hilbert16.ODE.Uniform) (d : ℕ) :
    ∃ B : ℕ, ∀ (D : ℕ → Prop) (C : ℕ → ℕ → ℕ → ℂ) (b : ℕ → Evolution ℂ),
      Names D (fun i => original d (C i)) b (fun i => raw d (C i)) →
      ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ e, D e →
        (∀ᶠ n in atTop, Correct (original d (C e)).LS (original d (C e)).LAS (G e n)) ∧
        (Changes (G e)).Finite ∧ (Changes (G e)).ncard ≤ 1 + B := by
  obtain ⟨B,hB⟩ := polynomial_predictions u d
  exact ⟨B,fun _ _ _ h => h.polynomial hB⟩

end Plane.ChooseRay.Names
