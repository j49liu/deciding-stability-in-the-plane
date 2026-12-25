import Mathlib

/-!
# Equilibrium stability for continuous partial flows

The live predicate records existence through a time. Values of the total
function `run` outside that domain have no specified meaning. The open
domain and continuity include time zero (negative times are allowed).
The semigroup and continuation laws below are needed only in forward time.
-/

open Filter Topology Metric Set

namespace Plane

structure Evolution (E : Type*) [NormedAddCommGroup E] where
  run : E → ℝ → E
  live : E → ℝ → Prop
  initial : ∀ x, live x 0
  start : ∀ x, run x 0 = x
  origin : ∀ t, 0 ≤ t → live 0 t
  fixed : ∀ t, 0 ≤ t → run 0 t = 0
  domain : IsOpen {p : E × ℝ | live p.1 p.2}
  continuous : ContinuousOn (fun p : E × ℝ => run p.1 p.2) {p | live p.1 p.2}
  existence : ∀ x s t, 0 ≤ s → 0 ≤ t →
    (live x (s+t) ↔ live x s ∧ live (run x s) t)
  evolve : ∀ x s t, 0 ≤ s → 0 ≤ t → live x (s+t) →
    run x (s+t) = run (run x s) t
  continuation : ∀ x R, (∀ t, 0 ≤ t → live x t → ‖run x t‖ ≤ R) →
    ∀ t, 0 ≤ t → live x t

namespace Evolution
variable {E : Type*} [NormedAddCommGroup E] (f : Evolution E)

def LS : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x : E, ‖x‖ < δ → ∀ t : ℝ, 0 ≤ t → f.live x t ∧ ‖f.run x t‖ < ε

def Attracted (x : E) : Prop :=
  (∀ t : ℝ, 0 ≤ t → f.live x t) ∧ Tendsto (f.run x) atTop (𝓝 0)

def LAS : Prop := f.LS ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ x : E, ‖x‖ < δ → f.Attracted x

def GAS : Prop := f.LS ∧ ∀ x : E, f.Attracted x

def Enters (a b t : ℝ) : Prop :=
  ∀ x : E, ‖x‖ ≤ a → f.live x t ∧ ‖f.run x t‖ < b

def Violates (a b : ℝ) : Prop :=
  ∃ x : E, ‖x‖ < a ∧ ∃ t : ℝ, 0 ≤ t ∧ f.live x t ∧ b < ‖f.run x t‖

end Evolution
end Plane
