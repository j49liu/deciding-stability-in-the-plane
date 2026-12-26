import Plane.TaylorAlgDefs

/-! # Finite conjunctions of scalar Taylor tests at a marked point -/

noncomputable section
namespace Plane.Foliate.TaylorSign
open Euler.Net Filter Topology
open BlowupJet (machine machine_re transformed_re sign)
open Isolates.Level (read)

abbrev Query := List (ℕ × Bool)

def Represents (q : Query) (P : Pt → Prop) :=
  ∃ fs : List ((Pt → ℝ) × Bool),
    List.Forall₂ (fun a b => TaylorAlg.Named a.1 b.1 ∧ a.2 = b.2) q fs ∧
    ∀ᶠ z in 𝓝 (0:Pt), (P z ↔ ∀ t ∈ fs, if t.2 then 0 < t.1 z else t.1 z = 0)

/-- The zero-set resolution changes charts, but the sign tests retain
the original values, including their exceptional factors. -/
def direct (e : ℕ) (s : Bool) (k : ℕ) :=
  BlowupJet.compile (transformed_re machine_re) (BlowupJet.code e false s k)

def shift (q : Query) (s : Bool) (k : ℕ) : Query :=
  q.map fun t => (direct t.1 s k,t.2)

def Nonzero (e : ℕ) :=
  ∃ n c, machine e n 0 c ∧ read c.1 ≠ 0

def Signed (e : ℕ) (s t : Bool) :=
  ∃ n, (∀ l < n, ∃ c, machine e l 0 c ∧ read c.1 = 0) ∧
    ∃ c, machine e n 0 c ∧ 0 < sign t * (sign s ^ n * read c.1)

def Atom (e : ℕ) (s b : Bool) := if b then Signed e s false else ¬ Nonzero e

def Side (h : ℕ) (q : Query) (i : Fin 2) (m : ℕ) (s : Bool) :=
  ∀ t ∈ q, Atom (TaylorShear.recode t.1 h i m) s t.2

def Check (z : Bool) (h : ℕ) (q : Query) (i : Fin 2) (m : ℕ) :=
  z = true ↔ Side h q i m false ∨ Side h q i m true

end Plane.Foliate.TaylorSign
