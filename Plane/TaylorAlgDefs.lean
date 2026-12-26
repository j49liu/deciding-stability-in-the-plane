import Plane.TaylorShear

/-! # Scalar analytic germs named by a Taylor program -/
noncomputable section
namespace Plane.Foliate.TaylorAlg
open Euler.Net Filter Topology AlgebraicSeries
open BlowupJet (machine)

def Named (e : ℕ) (f : Pt → ℝ) :=
  ∃ (A : Resolve.Jet) (F : Pt → Pt), Coefficients machine e A ∧ Resolve.Expansion A F ∧
    ∀ᶠ z in 𝓝 (0:Pt), F z 0 = f z

end Plane.Foliate.TaylorAlg
