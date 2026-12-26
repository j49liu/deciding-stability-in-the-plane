import Plane.MarkPull
import Plane.BlowupJetUniversal
import Plane.FoliateDefs
import Plane.MarkTrace

/-!
# Carrying the adjugate numerators along a route

Each chart has two representations of the lifted field. The Taylor
program removes exceptional powers at every step. The polynomial pair
keeps the full numerator in the chain of the pulled-back generators.
-/

noncomputable section
namespace Plane.Foliate.Route
open Euler.Net Chain
open Focal.Exact (algebraicNames)

abbrev Pair := Chain.Poly × Chain.Poly
abbrev Data := ℕ × ℕ × Pair

def pair (p : Pair) (v : ℕ → Pt → ℝ) (z : Pt) : Pt :=
  ![Chain.eval v p.1 z, Chain.eval v p.2 z]

def literal (e c : ℕ) : Poly := [[c + (get e).1.length]]

def minusName : ℕ := (algebraicNames.rat (-1)).choose

def transport (e c : ℕ) (s : Bool) (p : Pair) : Pair :=
  let x := upTwo (bif s then p.2 else p.1)
  let y := upTwo (bif s then p.1 else p.2)
  let n := upTwo (literal e minusName)
  let d := bif s then n else [[]]
  (times d (times [[0]] x), times d
    (y ++ times n (times (upTwo (literal e c) ++ [[1]]) x)))

def next (q : Data) (s : Bool) (c : ℕ) : Data :=
  (BlowupJet.next q.1 (false,s,c),Chain.pull q.2.1 s c,transport q.2.1 c s q.2.2)

end Plane.Foliate.Route
