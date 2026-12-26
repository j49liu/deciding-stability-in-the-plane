import Plane.PoleProjectFiber
import Plane.ProbeEither

/-! # A finite certificate of nonvanishing on all nonzero fibers -/
noncomputable section
namespace Plane.Isolates.Level.Project
open BlowupJet.Axis (Labels)

def Power (p q d : Code) (n : ℕ) :=
  ∀ t u, run q t u ^ n = run p t u * run d t u

def Certificate (p : Code) :=
  ∃ (q d : Code) (n : ℕ) (A B r : Code) (L : Labels) (w : List ℕ),
    Power p q d n ∧ CheckRegular q A B r 0 ∧ Roots (weight r) (fun t => run r t 0) L ∧
    Foliate.Grid.Full L w ∧ ∀ i ∈ w, read i = 0 ∨ ∀ u ∈ unit, run q (read i) u ≠ 0

end Plane.Isolates.Level.Project
