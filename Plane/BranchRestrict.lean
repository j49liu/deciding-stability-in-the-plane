import Plane.BranchRelation
import Plane.BranchSeries
import Plane.ChainLocal

/-! # Restriction of chain polynomials to a graph -/
noncomputable section
namespace Plane.Branch
open Chain Euler.Net

def restrict (v : ℕ → Pt → ℝ) (ψ : ℝ → ℝ) (p : Poly) (t : ℝ) :=
  Chain.eval v p ![t, ψ t]

def coeffPoly (C : List Poly) (m i : ℕ) : Poly :=
  if i = m then [[]] else C.getD i []

end Plane.Branch
