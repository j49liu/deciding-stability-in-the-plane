import Plane.ShearSync
import Plane.ShearArc

/-! # The common order of a divided field on a marked graph -/
noncomputable section
namespace Plane.Foliate.Route
open Euler.Net Filter Topology
open Resolve (GermMap)

def Vanishing (F : GermMap) (ψ : ℝ → ℝ) (m : ℕ) :=
  ∀ i j, j < m → ∀ᶠ x in 𝓝 (0:ℝ), Resolve.along F i j ψ x = 0

def Exact (F : GermMap) (ψ : ℝ → ℝ) (m : ℕ) :=
  0 < m ∧ Vanishing F ψ m ∧ ¬ Vanishing F ψ (m+1)

def Graph (F : GermMap) (ψ : ℝ → ℝ) :=
  ∀ᶠ z in 𝓝 (0:Pt), z ≠ 0 → (F z = 0 ↔ z 1 = ψ (z 0))

end Plane.Foliate.Route
