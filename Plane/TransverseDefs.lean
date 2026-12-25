import Mathlib

/-! # Ordering of crossings on a straight transverse segment -/

namespace Plane.Transverse
open Filter Set Topology

def crossings (γ : ℝ → ℂ) (a b : ℝ) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ (γ t).im = 0 ∧ (γ t).re ∈ Ioo a b}

def OrderLaw : Prop :=
  ∀ (γ : ℝ → ℂ) (a b : ℝ), a < b → ContinuousOn γ (Ici 0) → InjOn γ (Ici 0) →
    (∀ t ∈ crossings γ a b, ∀ᶠ s in 𝓝 t,
      (s < t → (γ s).im < 0) ∧ (t < s → 0 < (γ s).im)) →
    MonotoneOn (fun t => (γ t).re) (crossings γ a b) ∨
    AntitoneOn (fun t => (γ t).re) (crossings γ a b)

end Plane.Transverse
