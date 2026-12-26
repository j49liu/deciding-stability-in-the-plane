import Plane.ArmTest
import Plane.MarkRouteRE
import Plane.FoliateScan
import Plane.FoliateCheck

/-! # Searching for a common depth for all stationary branches -/
noncomputable section
namespace Plane.Resolve.Arm
open AlgebraicSeries BlowupJet Euler.Net

/-- The three entries code the divided Taylor pair, the undivided
finite chain and the exceptional components through the center. -/
abbrev Node := ℕ × ℕ × Option Bool

def leaf (p : Node) :=
  Clear p.1 ∨ p.2.2 = some false ∧ ∃ m : ℕ, 0 < m ∧
    query machine Nonzero p.1 0 m ∧ Chain.Marked p.2.1 m

def descend (p : Node) (s : Bool) (r : ℕ) (b : Bool) : Node :=
  (BlowupJet.next p.1 (false,s,r),Chain.pull p.2.1 s r,Route.change (s,b,r) p.2.2)

def visit (Y : Node → Prop) (p : Node) (s : Bool) (r : ℕ) :=
  ∃ b : Bool, Route.Good (s,b,r) ∧ Y (descend p s r b)

def sides (Y : Node → Prop) (p : Node) (m t : ℕ) :=
  visit Y p true Foliate.origin ∧ ∃ w : Candidates, Cover m t false w ∧
    ∀ i < w.length, visit Y p false (w.getD i (0,0)).1

def extendTree (Y : Node → Prop) (p : Node) :=
  leaf p ∨ query machine Zero p.1 0 0 ∧ ∃ m, OrderAt p.1 (false,false,0) m ∧
    ∃ t, Isolates.Valid machine p.1 m t ∧ sides Y p m t

def start (e : ℕ) : Node := (BlowupJet.compile Chain.graph_re e,e,none)
def search (n : ℕ) := extendTree^[n] leaf
def depth (e n : ℕ) := search n (start e)

end Plane.Resolve.Arm
