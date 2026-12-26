import Plane.CircuitSections

/-! # Positive analytic changes of the section parameter -/
noncomputable section
namespace Plane.Foliate.Circuit
open Filter Topology

variable {α : Type*}

structure Admissible (C : Labels α) : Prop where
  congr {f g : ℝ → ℝ} : f =ᶠ[𝓝[>] 0] g → C.tag f = C.tag g
  analytic (g : ℝ → ℝ) {p : ℝ → ℝ} : AnalyticAt ℝ p 0 → p 0 = 0 →
    0 < deriv p 0 → C.tag (g ∘ p) = C.tag g

end Plane.Foliate.Circuit
