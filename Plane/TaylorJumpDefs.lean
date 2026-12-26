import Plane.MeshRE

/-!
# Finite certificates relative to the halting problem

A certificate carries a finite list of machines claimed never to halt.
The positive check may use any sublist of the supplied claims.
-/

namespace Plane.Jump

def Safe (w : List ℕ) := ∀ n ∈ w, ¬ Scalar.Machine.Predicate n

def Semi {α : Type} [Primcodable α] (P : α → Prop) :=
  ∃ R : List ℕ → α → Prop,
    REPred (fun p : List ℕ × α => R p.1 p.2) ∧
    (∀ w w' : List ℕ, w ⊆ w' → ∀ x, R w x → R w' x) ∧
    ∀ x, P x ↔ ∃ w, Safe w ∧ R w x

end Plane.Jump
