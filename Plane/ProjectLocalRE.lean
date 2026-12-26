import Plane.PoleProjectEnumRE
import Plane.PoleProjectWitness

/-! # Certificates on a punctured interval next to the origin -/
noncomputable section
namespace Plane.Isolates.Level.Project
open BlowupJet.Axis (Labels)

def Section (p : Code) :=
  ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t < r → ∀ u ∈ unit, run p t u ≠ 0

def Small (L : Labels) (i : ℕ) :=
  0 < read i ∧ ∀ v ∈ L, read v.1 ≤ 0 ∨ read i < read v.1

def LocalCheck (p : Code) (b : Bool) :=
  ∃ (q d E : Code) (n : ℕ) (A B r : Code) (L : Labels) (i : ℕ),
    Power p q d n ∧ Power q p E 1 ∧ CheckRegular q A B r 0 ∧
    Roots (weight r) (fun t => run r t 0) L ∧ Small L i ∧
    (if b then ∀ u ∈ unit, run q (read i) u ≠ 0
     else ∃ j, read j ∈ unit ∧ run q (read i) (read j) = 0)

def Edge (p : Code) := (∀ t, run p t 0 = 0) ∨ (∀ t, run p t 1 = 0)

end Plane.Isolates.Level.Project
