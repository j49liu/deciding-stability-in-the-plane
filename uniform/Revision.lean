import Applications
import Plane.RevisionTables
import Plane.Nested

/-! # Revision bounds from nested cycles with sign-changing return -/
namespace Plane.Uniform
open Return.Predictor Evolution.PolynomialChart LocalFlow

theorem ordered (d : ℕ) : OrderedCycles d := by
  intro C P a S h r s hr hs hrs
  have hd : (original d C).Solves (raw d C) :=
    evolution_solves (raw_regular _ _) (raw_zero _ _)
  exact S.nested hd h.1 h.2 hr hs hrs

theorem nested_max (d : ℕ) : IsGreatest (sizes d) (nestedNumber d) :=
  nested_maximum Hilbert16.ODE.degree_uniform d

theorem nested_all (d : ℕ) : AlgebraicSeries.AllTables d (nestedNumber d) :=
  AlgebraicSeries.all_tables_nested Hilbert16.ODE.degree_uniform (ordered d)

theorem nested_bound {d N : ℕ}
    (hN : ∀ C A, ChainOfCycles d C A → A.ncard ≤ N) : AlgebraicSeries.AllTables d N :=
  with_nested_bound Hilbert16.ODE.degree_uniform (ordered d) hN

end Plane.Uniform

#print axioms Plane.Uniform.ordered
#print axioms Plane.Uniform.nested_max
#print axioms Plane.Uniform.nested_all
#print axioms Plane.Uniform.nested_bound
