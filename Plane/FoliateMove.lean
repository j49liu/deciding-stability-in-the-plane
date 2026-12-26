import Plane.FoliateGrid
import Plane.FoliateLiftTerminal
import Plane.FoliateEffective

/-! # States for the signed search -/
noncomputable section
namespace Plane.Foliate
open BlowupJet
open Eigen (Input ChildInput)
open Focal.Exact (algebraicNames)

abbrev State := Input × Bool × Bool × Bool
/-- The last three bits are time, horizontal side and vertical side. -/
def turn (r s u : Bool) (m : ℕ) :=
  xor (xor r s) (if (m+1)%2 = 0 then false else u)

def queryChild (Y : State → Prop) (p : ChildInput) (s u r v : Bool) :=
  ∃ m, OrderAt p.2.2.1 (Eigen.step s p) m ∧
    Eigen.check s (fun a => Y (a,turn r s u m,u,v)) p

def visit (Y : State → Prop) (p : State) (s : Bool) (k : ℕ) (u : Bool) :=
  queryChild Y (request s (p.1,k)) s u p.2.1 (retained p.2.2.1 p.2.2.2 s u)

def allowed (p : State) (s : Bool) (k : ℕ) (u : Bool) :=
  compatible p.1.1 p.2.2.1 p.2.2.2 s (algebraicNames.val k) u

def visitRoot (Y : State → Prop) (e : ℕ) (s : Bool) (k : ℕ) (u : Bool) :=
  queryChild Y (false,false,e,k) s u false false

end Plane.Foliate
