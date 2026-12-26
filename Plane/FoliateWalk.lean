import Plane.FoliateMove
import Plane.FoliateGridRE

/-! # A finite search for an arc and for its absence -/
noncomputable section
namespace Plane.Foliate
open BlowupJet Euler

def answer (z : Bool) (P : Prop) := if z then P else ¬ P

def gather (z : Bool) (e : ℕ) (P : Bool → ℕ → Bool → Prop) :=
  ∃ m L w, (Axis.Cover false e m true L ∨ Axis.Cover false e m false L) ∧ Grid.Full L w ∧
    if z then (∃ k ∈ w, ∃ u, P false k u) ∨ (∃ u, P true origin u)
    else (∀ k ∈ w, ∀ u, P false k u) ∧ (∀ u, P true origin u)

def walk (z : Bool) (Y : State → Prop) (p : State) :=
  gather z p.1.2.2.2 fun s k u =>
    if z then allowed p s k u ∧ visit Y p s k u
    else ¬ allowed p s k u ∨ visit Y p s k u

def start (z : Bool) (Y : State → Prop) (e : ℕ) :=
  gather z e (visitRoot Y e)

def extendWalk (z : Bool) (yes no : Eigen.Input → Prop) (Z Y : State → Prop) (p : State) :=
  (yes p.1 ∧ Z p) ∨ (no p.1 ∧ walk z Y p)

end Plane.Foliate
