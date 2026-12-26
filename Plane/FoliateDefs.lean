import Plane.ResolveTree
import Plane.BlowupAnalyticAxis
import Plane.BlowupAnalytic

/-! # Orders of contact with exceptional axes -/
noncomputable section
namespace Plane.Foliate
open Euler.Net AlgebraicSeries BlowupJet Resolve Filter Topology

/-- false denotes x = 0 and true denotes y = 0. -/
def idx (s : Bool) (i : ℕ) : Index := if s then (i,0) else (0,i)

def Inv (A : Jet) (s : Bool) := ∀ i, A (idx s i) (first s) = 0

/-- On an invariant axis count zeros of the tangential component.
Otherwise count zeros of the normal component. -/
structure Contact (A : Jet) (s inv : Bool) (a : ℕ) : Prop where
  flag : inv = true ↔ Inv A s
  low : ∀ i < a, A (idx s i) (if inv then second s else first s) = 0
  high : A (idx s a) (if inv then second s else first s) ≠ 0

def child (A : Jet) (s : Bool) (c : ℝ) (m : ℕ) := divide m (numerator s c A)

structure Step (A : Jet) (F : Pt → Pt) (s : Bool) (c : ℝ) (m : ℕ) (G : Pt → Pt) : Prop where
  leading : Leading m (numerator s c A)
  expansion : Expansion (child A s c m) G
  factor : ∀ᶠ z in 𝓝 (0:Pt), adj s c z (F (chart s c z)) = z 0 ^ m • G z

def Alone (F : Pt → Pt) := ∀ᶠ z in 𝓝 (0:Pt), F z = 0 → z = 0

end Plane.Foliate
