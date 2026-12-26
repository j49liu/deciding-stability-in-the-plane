import Plane.TaylorAlg
import Plane.TaylorArmSlope
import Plane.TaylorSignDefs

/-! # Polynomial tests on the directional derivatives of a Taylor field -/
noncomputable section
namespace Plane.Foliate.TaylorArm
open Euler.Net Filter Topology AlgebraicSeries
open Escape (coords)
open TaylorAlg
open TaylorSign (Query Represents)

def step (s h : ℕ) := add (dx h) (mul (dy h) (num s))
def jet (e s n : ℕ) (i : Fin 2) := (step s)^[n] (TaylorShear.deriv e i 0)
def matrix (e s n : ℕ) (i : Fin 2) :=
  add (mul (dx (jet e s n i)) (jet e s (n+1) 0)) (mul (dy (jet e s n i)) (jet e s (n+1) 1))
def zero (c : Fin 2 → ℕ) : Query := [(c 0,false),(c 1,false)]
def mag (c : Fin 2 → ℕ) := add (mul (c 0) (c 0)) (mul (c 1) (c 1))
def radial (c : Fin 2 → ℕ) :=
  add (mul (named_coord 0).choose (c 0)) (mul (named_coord 1).choose (c 1))
def clause (e s n : ℕ) : Query :=
  (List.range (n+1)).flatMap (fun j => zero (jet e s j)) ++
    zero (matrix e s n) ++ [(mag (jet e s (n+1)),true)] ++
    (if (n+1)%2 = 1 then [] else [(radial (jet e s (n+1)),true)])

end Plane.Foliate.TaylorArm
