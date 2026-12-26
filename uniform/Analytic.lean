import Laws
import Plane.CircuitReturn
import Plane.CircuitCorner
import Plane.WeakLaw
import Plane.TaylorStability
import Plane.ShearDecision

/-! # Nonaccumulation and prediction for arbitrary analytic germs -/
namespace Plane.Uniform
open Foliate.Circuit AlgebraicSeries Euler.Net

theorem Coded.passages : PassageLaw Coded.labels := by
  intro P
  have ha := Coded.admissible P
  have hc : CornerLaw (Coded.labels P) :=
    DampedLaw.corner (Coded.dampedLaw P) ha (AdditiveLaw.weak (Coded.additiveLaw P) ha)
  refine ⟨ha,hc,Coded.Linked.refl P,?_⟩
  intro f a s ht h
  change Coded.Linked P id at h
  exact (h.word s ht).noSmall

/-- Appendix A. The section does not require a computable choice.
There is no polynomial bound or finiteness hypothesis. -/
theorem nonaccumulation : Nonaccumulation :=
  Coded.passages.nonaccumulation

/-- Both stability answers stabilize for every valid pair of convergent
Taylor programs with algebraic coefficients. No tails are required. -/
theorem analytic {D : ℕ → Prop} {V : ℕ → ℂ → ℂ} {g : Isolates.Graph}
    (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Guess.Untailed g e A (pointField (V e))) :
    Guess.Predictions D V :=
  Guess.all_predictions hg h nonaccumulation

theorem chains {D : ℕ → Prop} {V : ℕ → ℂ → ℂ} (h : ∀ e, D e → Chain.Input e (V e)) :
    Guess.Predictions D V :=
  Chain.predictions h nonaccumulation

end Plane.Uniform

#print axioms Plane.Uniform.Coded.passages
#print axioms Plane.Uniform.nonaccumulation
#print axioms Plane.Uniform.analytic
#print axioms Plane.Uniform.chains
