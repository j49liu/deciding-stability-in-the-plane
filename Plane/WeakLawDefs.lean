import Plane.WeakProfile
import Plane.CircuitCornerDefs

/-! # Endpoint input for a decreasing additive traversal -/
noncomputable section
namespace Plane.Weak
open Set Filter Topology

def Reaches (M : P → ℝ) (k : ℕ) (q γ b : ℝ) (E : ℝ → ℝ) :=
  ∀ L : ℝ, 0 < L → ∃ z : ℝ → ℝ, z 0 = b ∧ z 1 = E L ∧
    ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt z (actionVelocity M k q γ L t (z t)) t

end Plane.Weak

namespace Plane.Foliate.Circuit
open Set Filter Topology
open Weak (Reaches length root)

def AdditiveLaw {α : Type*} (C : Labels α) :=
  ∀ {M : ℝ × ℝ → ℝ}, AnalyticAt ℝ M 0 → ∀ k : ℕ, 0 < k → ∀ γ : ℝ,
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ q in atTop, 0 < q ∧ ∀ b ∈ Ioo 0 ε,
      ∃ E, Reaches M k q γ b E ∧
        (StrictMonoOn (E ∘ length k q) (Ioo 0 (root k q)) →
          Tendsto (E ∘ length k q) (𝓝[>] 0) (𝓝[>] 0) →
          ∀ g : ℝ → ℝ, C.tag (g ∘ (E ∘ length k q)) = C.tag g)

end Plane.Foliate.Circuit
