import Plane.ChainGerm
import Plane.ChainGridRE

/-! # Finite witnesses for vanishing of a polynomial in a Noetherian chain -/
noncomputable section
namespace Plane.Chain

def env (e : ℕ) (v : ℕ → ℝ) (i : ℕ) :=
  if i < (get e).1.length then v i else initial e i

def Equal (e : ℕ) (p q : Poly) :=
  ∀ v : ℕ → ℝ, value (env e v) p = value (env e v) q

def times (p q : Poly) : Poly := p.flatMap fun w => q.map (w ++ ·)
def combo (B C : List Poly) : Poly := ((B.zip C).map (fun r => times r.1 r.2)).flatten

def Span (e : ℕ) (B : List Poly) (p : Poly) :=
  ∃ C : List Poly, Equal e p (combo B C)

def Closed (e : ℕ) (B : List Poly) :=
  ∀ p ∈ B, value (initial e) p = 0 ∧
    Span e B (diff (along e 0) p) ∧ Span e B (diff (along e 1) p)

def Witness (e : ℕ) (p : Poly) := ∃ B : List Poly, Closed e B ∧ p ∈ B

end Plane.Chain
