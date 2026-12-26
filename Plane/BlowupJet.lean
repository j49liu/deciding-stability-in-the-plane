import Plane.AlgebraicSeriesDisk

/-!
# Centered charts of the real point blow-up

The distinguished coordinate is always u. In the second chart the two
output coordinates of the first chart are exchanged. Its determinant
therefore has the opposite sign.
-/
noncomputable section
namespace Plane.BlowupJet
open Euler.Net AlgebraicSeries Finset

def chart (s : Bool) (c : ℝ) (z : Pt) : Pt :=
  if s then ![z 0*(z 1+c),z 0] else ![z 0,z 0*(z 1+c)]

def first (s : Bool) : Fin 2 := if s then 1 else 0
def second (s : Bool) : Fin 2 := if s then 0 else 1
def sign (s : Bool) : ℝ := if s then -1 else 1
def source (s : Bool) (n i : ℕ) : Index := if s then (i,n-i) else (n-i,i)

def pull (s : Bool) (c : ℝ) (A : Index → Pt) (p : Index) : Pt :=
  ∑ i ∈ range (p.1+1), ((i.choose p.2 : ℝ)*c^(i-p.2)) • A (source s p.1 i)

def adj (s : Bool) (c : ℝ) (z y : Pt) : Pt :=
  ![sign s * (z 0 * y (first s)),
    sign s * (y (second s) - c * y (first s) - z 1 * y (first s))]

def numerator (s : Bool) (c : ℝ) (A : Index → Pt) (p : Index) : Pt :=
  ![sign s * (if p.1 = 0 then 0 else pull s c A (p.1-1,p.2) (first s)),
    sign s * (pull s c A p (second s) - c * pull s c A p (first s) -
      (if p.2 = 0 then 0 else pull s c A (p.1,p.2-1) (first s)))]

def divide (m : ℕ) (B : Index → Pt) (p : Index) := B (p.1+m,p.2)

def Divisible (m : ℕ) (B : Index → Pt) := ∀ i j, i < m → B (i,j) = 0

end Plane.BlowupJet
