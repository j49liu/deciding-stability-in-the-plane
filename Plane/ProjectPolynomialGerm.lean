import Plane.FoliateCharacteristic
import Plane.PolynomialGerm

/-! # Polynomial germs with an isolated equilibrium and no input degree -/
noncomputable section
namespace Plane.AlgebraicSeries.Guess
open Euler.Net Filter Return.Predictor
variable {g : Isolates.Graph} {D : ℕ → Prop} {V : ℕ → ℂ → ℂ}

theorem polynomial_isolated (u : Hilbert16.ODE.Uniform)
    (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (V e)))
    (hi : ∀ e, D e → Cycle.Isolated (V e))
    (hp : ∀ e, D e → PolynomialAtZero (V e)) : Predictions D V := by
  obtain ⟨ho,T,hT,ht⟩ := characteristic_tests hg h hi
  apply split ho
  · refine ⟨fun _ _ => (false,false),.const _,fun i h' => ?_⟩
    obtain ⟨A,hA⟩ := h i h'.1
    have hu := hA.cases.2.1 h'.2
    exact Eventually.of_forall fun _ => by
      simp [Correct,hu,show ¬ ODE.LAS (V i) from fun he => hu he.1]
  apply split (A := fun i => Characteristic (V i)) ⟨T,hT,fun i hi => ht i hi.1⟩
  · refine ⟨fun _ _ => (true,true),.const _,fun i h' => ?_⟩
    obtain ⟨A,hA⟩ := h i h'.1.1
    have hu := hA.cases.2.2 (hi i h'.1.1) h'.2 h'.1.2
    exact Eventually.of_forall fun _ => by simp [Correct,hu,hu.1]
  exact polynomial_predictions u hg (fun i h' => h i h'.1.1)
    (fun i h' => ⟨hi i h'.1.1,h'.2,h'.1.2⟩) (fun i h' => hp i h'.1.1)

end Plane.AlgebraicSeries.Guess
