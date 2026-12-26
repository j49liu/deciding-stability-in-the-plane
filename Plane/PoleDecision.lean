import Plane.PoleProjectDecision
import Plane.PoleProjectTableRE
import Plane.PoleDecideAll

/-!
# The rational polynomial classification in arbitrary degree

The degree and coefficient table form the entire input. All class
tests are decided before the compact entry search is invoked.
-/
noncomputable section
namespace Plane.Evolution.PolynomialChart.Rational
open Isolates.Level.Project Search

theorem unique_decision : ComputablePred (fun e => Unique (degree e) (coeff e)) :=
  ComputablePred.computable_iff_re_compl_re'.mpr
    ⟨unique_re_of_projection nonzero_re,not_unique_re_of_projection zero_re⟩

theorem admissible_decision : ComputablePred admissible :=
  admissible_of_unique unique_decision

/-- Theorem 10.1 for the rational table presentation. -/
theorem two_pole :
    DecidesOn (fun e => ¬ periodic e) gas ∧
    Relative gas restricted ∧ Relative restricted gas ∧
    ∃ P, REPred P ∧ ∀ i, ¬ gas i ↔ P i ∨ periodic i :=
  classification admissible_decision

end Plane.Evolution.PolynomialChart.Rational
