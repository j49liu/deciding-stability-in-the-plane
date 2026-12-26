import Plane.ShearRawStep
import Plane.ShearSync
import Plane.ShearWalkExtra
import Plane.ShearWalkSplit

/-! # The two jets at each chart of the signed search -/

noncomputable section
namespace Plane.Foliate.Route
open Euler.Net AlgebraicSeries BlowupJet

def node (d : Data) (a : Option Bool) : Resolve.Arm.Node := (d.1,d.2.1,a)

structure Synced (d : Data) (a : Option Bool) (v : ℕ → Pt → ℝ)
    (B : Resolve.Jet) (H : Pt → Pt) (A : Resolve.Jet) (F : Pt → Pt) : Prop where
  base : Resolve.Arm.Ask.State (node d a) B H v
  exp : Resolve.Expansion A F
  raw : Resolve.Exceptional a (pair d.2.2 v) F
  linked : Linked a H F
  axis : ∃ j, A (0,j) ≠ 0

def Correct (z : Bool) (L : Data × State → Prop) :=
  ∀ {d b v B H A F}, Synced d (some b) v B H A F → ∀ {e}, Coefficients machine e A →
    ∀ x y r i j : Bool, (x = true ↔ Inv A false) → (b = true → (y = true ↔ Inv A true)) →
      (L (d,(b,x,y,e),r,i,j) ↔ Resolve.Stop B H b ∧
        answer z (Incoming F (sign r) (region b i j)))

end Plane.Foliate.Route
