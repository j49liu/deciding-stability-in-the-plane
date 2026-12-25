import Plane.TransverseDefs

namespace Plane.Transverse
open Filter Set Topology

/-- Three successive positive crossings cannot turn back to the left. -/
def NoPeak : Prop :=
  ∀ (γ : ℝ → ℂ) (a b x y z : ℝ), a < b → ContinuousOn γ (Ici 0) → InjOn γ (Ici 0) →
    (∀ t ∈ crossings γ a b, ∀ᶠ s in 𝓝 t,
      (s < t → (γ s).im < 0) ∧ (t < s → 0 < (γ s).im)) →
    x ∈ crossings γ a b → y ∈ crossings γ a b → z ∈ crossings γ a b →
    x < y → y < z →
    (∀ t ∈ Ioo x y, t ∉ crossings γ a b) → (∀ t ∈ Ioo y z, t ∉ crossings γ a b) →
    (γ x).re < (γ y).re → (γ z).re < (γ y).re → False

end Plane.Transverse
