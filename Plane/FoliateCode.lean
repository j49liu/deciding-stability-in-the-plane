import Plane.FoliateDefs

/-! # Coefficients on an implicit graph truncated to finite order -/
noncomputable section
namespace Plane.Foliate
open Finset Polynomial Resolve

def curvePoly (A : Jet) (s : ℝ) (q : Polynomial ℝ) (k : Fin 2) (n : ℕ) : Polynomial ℝ :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), C (s^i * A (i,j) k) * X^i * q^j

def curveCoeff (A : Jet) (s : ℝ) (q : Polynomial ℝ) (k : Fin 2) (n : ℕ) :=
  (curvePoly A s q k n).coeff n

def CurveTest (A : Jet) (s t : ℝ) (n : ℕ) (q : Polynomial ℝ) :=
  q.coeff 0 = 0 ∧ (∀ i ≤ n, curveCoeff A s q 1 i = 0) ∧
    (∀ i < n, curveCoeff A s q 0 i = 0) ∧ 0 < t * curveCoeff A s q 0 n

end Plane.Foliate
