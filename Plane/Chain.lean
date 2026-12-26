import Plane.PoleProjectFiber
import Plane.BlowupLiftTaylor

/-!
# Finite Noetherian chains

The two coordinates may be included among the generators. Indices
beyond the generator table name algebraic constants. A polynomial is
a sum of words. A word denotes the product of its letters, so a
coefficient is just another letter.
-/
noncomputable section
namespace Plane.Chain
open Euler.Net Isolates.Level
abbrev Word := List ℕ
abbrev Poly := List Word
abbrev Row := ℕ × Poly × Poly
abbrev Data := List Row × Poly × Poly

def get (e : ℕ) : Data := (Encodable.decode e).getD ([],[],[])
def row (e i : ℕ) := (get e).1.getD i (i-(get e).1.length,[],[])
def initial (e i : ℕ) := read (row e i).1
def field (e : ℕ) (k : Fin 2) : Poly := if k = 0 then (get e).2.1 else (get e).2.2
def along (e s i : ℕ) : Poly :=
  (row e i).2.1 ++ (List.replicate s (row e i).2.2).flatten

def word (v : ℕ → ℝ) (w : Word) : ℝ := (w.map v).prod
def value (v : ℕ → ℝ) (p : Poly) : ℝ := (p.map (word v)).sum

def termDiff (D : ℕ → Poly) : Word → Poly
  | [] => []
  | i :: w => ((D i).map (fun m => m ++ w)) ++ ((termDiff D w).map (i :: ·))

def diff (D : ℕ → Poly) (p : Poly) := p.flatMap (termDiff D)
def steps (e s : ℕ) (p : Poly) (n : ℕ) := (diff (along e s))^[n] p
def sample (e s : ℕ) (k : Fin 2) (n : ℕ) :=
  value (initial e) (steps e s (field e k) n)

end Plane.Chain
