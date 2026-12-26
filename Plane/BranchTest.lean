import Plane.BranchCode
import Plane.BranchCurve
import Plane.BranchWindow
import Plane.BranchRestrict

/-! # Finite witnesses for vanishing along an implicit branch -/
noncomputable section
namespace Plane.Branch
open Chain
open Isolates.Level (read)

def Hit (e : ℕ) (A B : Poly) (a n b : ℕ) :=
  Coeff graph (encode e A B a) n b

def Lead (e : ℕ) (A : Poly) (a b : ℕ) :=
  ∃ x y, Hit e A (diff (along e 1) A) a a x ∧
    Hit e A (diff (along e 0) A) a a y ∧ read x - read y = read b

def Table (e : ℕ) (A : Poly) (a m : ℕ) (C : List Poly) (T : ℕ) :=
  ∀ i < m+1, ∀ j < m*a+1, Hit e A (coeffPoly C m i) a j (Isolates.atIndex T i j).1

def Accept (e : ℕ) (A B : Poly) (a : ℕ) (d : Poly → Poly) :=
  ∃ m C T b N, Monic e d B m C ∧ Table e A a m C T ∧
    Lead e A a b ∧ Check m a T b N ∧ ∀ j < N, ∃ x, Hit e A B a j x ∧ read x = 0

def Reject (e : ℕ) (A B : Poly) (a : ℕ) :=
  ∃ j x, Hit e A B a j x ∧ read x ≠ 0

end Plane.Branch
