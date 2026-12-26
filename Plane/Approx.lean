import Plane.NetSineValues

/-! # Effective presentations of all partial derivatives on boxes -/
noncomputable section
namespace Plane.Approx
open Euler.Net Scalar.Numeric
open scoped ContDiff

def axis (b : Bool) : Pt := if b then ![0,1] else ![1,0]

def mixed : List Bool → (Pt → ℝ) → Pt → ℝ
  | [], f => f
  | b :: l, f => fun z => fderiv ℝ (mixed l f) z (axis b)

def Bounds (f : ℕ → Pt → ℝ) :=
  (∀ e, ContDiff ℝ ∞ (f e)) ∧
  ∃ B : ℕ × ℕ × ℕ → ℕ, Primrec B ∧ ∀ (e R n : ℕ) (x : Pt), ‖x‖ ≤ (R:ℝ) →
    ‖iteratedFDeriv ℝ n (f e) x‖ ≤ B (e,R,n)

abbrev Query := ℕ × ℕ × ℕ × List Bool × ℕ

/-- Input e, integer radius R, grid point i, word w, and precision d.
The value at the grid point has absolute error at most 1/d. -/
def Name (f : ℕ → Pt → ℝ) :=
  ∃ A : Query → QCode, Computable A ∧
    ∀ (e R i : ℕ) (w : List Bool) (d : ℕ), 0 < d → ‖pt i‖ ≤ (R:ℝ) →
      |val (A (e,R,i,w,d)) - mixed w (f e) (pt i)| ≤ (1:ℝ)/d

end Plane.Approx
