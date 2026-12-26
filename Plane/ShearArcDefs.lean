import Plane.FoliateLiftRegion

/-! # Straightening the graph at a marked point -/

noncomputable section
namespace Plane.Foliate
open Euler.Net

def shear (ψ : ℝ → ℝ) (z : Pt) : Pt := ![z 0,z 1 + ψ (z 0)]

def sheared (F : Pt → Pt) (ψ : ℝ → ℝ) (z : Pt) : Pt :=
  ![F (shear ψ z) 0, F (shear ψ z) 1 - deriv ψ (z 0) * F (shear ψ z) 0]

end Plane.Foliate
