import Plane.Chain

/-! # Finite disjunctions of polynomial tests on a chain -/

namespace Plane.Chain

/-- The outer list is disjunctive. Within a clause, true requests a
strictly positive value and false requests a zero. -/
abbrev Query := List (List (Poly × Bool))

def Holds (v : ℕ → ℝ) (Q : Query) : Prop :=
  ∃ C ∈ Q, ∀ p ∈ C, if p.2 then 0 < value v p.1 else value v p.1 = 0

end Plane.Chain
